import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080242740) (lf 155653) (lf 155653)) (lf 88255274378863047984037892) (lf 99135754527523827993837576) (lf 17114710206)) (node (node (lf 95117487743109) (lf 2080847) (lf 95117487743109) (lf 95117487743109)) (lf 102266259726498) (lf 999917878962077846) (lf 3522861)) (node (lf 7822230220957885309074) (lf 1396149973036711958) (lf 1013431976714764496) (lf 3539303)) (node (lf 8117414157133615939724) (lf 34638576148511) (lf 1117020815994978472) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 15033876534) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 1486246156383649858) (lf 3416479)) (node (node (lf 1140957193) (lf 2080992) (lf 1140957193) (lf 1140957193)) (lf 3154468903) (lf 123709622509769) (lf 3350935)) (node (lf 118208171548823) (lf 136902151184567) (lf 13134550210374361710628) (lf 3506553)) (node (lf 12819095707) (lf 140200551833759) (lf 59930162339885) (lf 98966515908636))) (node (node (node (lf 319495) (lf 12885450816) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 123709085524113) (lf 3211535)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 1810587) (lf 3244363)) (node (lf 119309428007061) (lf 1531963) (lf 7047274597) (lf 11274616839)) (node (lf 88521223381137) (lf 565315) (lf 13577299093589848621104) (lf 102265856147496))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 12544200349672429617172) (lf 3178785)) (node (lf 29138736029701) (lf 3959873587) (lf 139103322218653) (lf 3211609)) (node (lf 12550660251) (lf 139100906021021) (lf 8121032777) (lf 14228185172)) (node (lf 11476983971) (lf 125357748953220) (lf 1876149) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 119310502125705) (lf 8389599297)) (node (node (lf 94568470126724) (lf 136353669906516) (lf 94568470126724) (lf 94568470126724)) (lf 11068532859376786243596) (lf 66526426882133) (lf 3473717)) (node (lf 1237015) (lf 105015642742935) (lf 1013430876934635680) (lf 3441009)) (node (lf 4228128799) (lf 106115691405471) (lf 8389501035) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 17047142454) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 7315497029) (lf 3514795)) (node (node (lf 5435957257) (lf 17047519332) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 119311441666201) (lf 3195205)) (node (lf 7895918115861830975622) (lf 106115288703145) (lf 13208364209916567371846) (lf 3375485)) (node (lf 1318945) (lf 106115691421881) (lf 1957999) (lf 10469531676))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 57727112224777) (lf 5839151123) (lf 3326223)) (node (lf 10403094675) (lf 97318524526761) (lf 68725718556749) (lf 3244369)) (node (lf 7969822186296669536392) (lf 11585104751532957843482) (lf 8121032807) (lf 12080701492)) (node (lf 123705863938193) (lf 1613893) (lf 811091) (lf 11274936360))) (node (node (node (lf 110511187435657) (lf 117661166649416) (lf 110511187435657) (lf 110511187435657)) (lf 8560118005452542083208) (lf 1761367) (lf 3227941)) (node (lf 46731190509573) (lf 169328347856932) (lf 17114603743) (lf 3318163)) (node (lf 18143888236557) (lf 106115557073053) (lf 128108608659657) (lf 1835143)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 16712016089) (lf 116559775957036)))) (node (node (node (node (lf 89070240841860) (lf 17047126068) (lf 89070240841860) (lf 89070240841860)) (lf 125905424130181) (lf 128107668971721) (lf 3187075)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 130304007577741) (lf 66526426882073) (lf 3408183)) (node (lf 47832447000599) (lf 101167352037526) (lf 7181492323) (lf 3391859)) (node (lf 4228112407) (lf 140200686117047) (lf 8389501029) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 116560715481146) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 663631) (lf 3227913)) (node (node (lf 11879456909) (lf 138555109113976) (lf 11879456909) (lf 11879456909)) (lf 16040452267) (lf 123709622493337) (lf 3227975)) (node (lf 18143619768329) (lf 106115288604825) (lf 131407277777095) (lf 3473789)) (node (lf 10625473221738958618640) (lf 106115691389089) (lf 140203773452463) (lf 15033663516))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331913224) (lf 46734814781461) (lf 3375385)) (node (lf 29138736029715) (lf 97318390276241) (lf 1567303803253391388) (lf 3473749)) (node (lf 32437673631771) (lf 855787295844155546) (lf 66527500754985) (lf 12483354682)) (node (lf 123708011454617) (lf 55530236715013) (lf 2072825) (lf 125355600674856))) (node (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 32438747504683) (lf 12617969311018801217558) (lf 3375401)) (node (lf 99516071190675) (lf 169328347742228) (lf 140202833862815) (lf 3424613)) (node (lf 10478164982626875818004) (lf 139100905906333) (lf 128108608430249) (lf 16644104312)) (node (lf 24741763391493) (lf 117661167575174) (lf 8389615675) (lf 136350985551916)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 3260675)) (node (node (lf 1433735) (lf 15302656100) (lf 1433735) (lf 1433735)) (lf 8707709976289488437388) (lf 66526426767385) (lf 3359035)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 55531981545509) (lf 3375481)) (node (lf 10805829783) (lf 140200551866551) (lf 8389500973) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 126456320278586) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 1712209) (lf 3195149)) (node (lf 14026940553) (lf 1450033) (lf 136904298930329) (lf 3457353)) (node (lf 10330573015638421454856) (lf 9150449853405433594024) (lf 130857454854310) (lf 10200743943)) (node (lf 123705863954589) (lf 869299194305118368) (lf 7449976881) (lf 17046929436))) (node (node (node (lf 79791760533807327459983364) (lf 14362001475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824393) (lf 12544200349672429731908) (lf 3522841)) (node (lf 46732801122323) (lf 3691421747) (lf 15101304989) (lf 3408215)) (node (lf 10671595675) (lf 106115557187741) (lf 7047258153) (lf 13422878792)) (node (lf 2886000675) (lf 97926681079912863791333380) (lf 2072805) (lf 17047027752))) (node (node (node (lf 42334217805837) (lf 1835087) (lf 42334217805837) (lf 42334217805837)) (lf 102816082665643) (lf 119311441649815) (lf 3522857)) (node (lf 117108525703317) (lf 1499191) (lf 123710025212113) (lf 3359079)) (node (lf 121508719730837) (lf 1564735) (lf 136904835670185) (lf 2080903)) (node (lf 55528088969221) (lf 40136939708425) (lf 1711436586065690716) (lf 102266661453876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 99135754527527676485877768) (lf 17114579134)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 122060220711062) (lf 3375413)) (node (lf 7822230218758660702340) (lf 1396146124410372118) (lf 1013431976714764448) (lf 3211631)) (node (lf 8117414157133615890572) (lf 11732417495893935505438) (lf 7181459499) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 5436448837) (lf 3449251)) (node (node (lf 2214731789) (lf 126459138850916) (lf 2214731789) (lf 2214731789)) (lf 4228243495) (lf 136904298930391) (lf 3440961)) (node (lf 118209782161559) (lf 101717107875993) (lf 13134568224772871192612) (lf 3539321)) (node (lf 12819095703) (lf 7084410014100092207262) (lf 68726792233005) (lf 100066027552796))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 1384489) (lf 14027391120) (lf 3244303)) (node (lf 1204243) (lf 4362477613) (lf 1826971) (lf 3260747)) (node (lf 6789122479188201341064) (lf 11584834533905444192282) (lf 66527500755045) (lf 11275395112)) (node (lf 106113677893785) (lf 581699) (lf 1007715) (lf 105564391079976))) (node (node (node (lf 110511187370117) (lf 2080835) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 121510599237829) (lf 3244321)) (node (lf 46730922074117) (lf 3691405331) (lf 1826911) (lf 3277149)) (node (lf 12550627475) (lf 106115557138605) (lf 8121032745) (lf 14362001415)) (node (lf 93469629776035) (lf 125358554259588) (lf 1745077) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 128107132035269) (lf 1024065)) (node (node (lf 139271) (lf 138552693194836) (lf 139271) (lf 139271)) (lf 97318390292645) (lf 48934106603545) (lf 3506485)) (node (lf 30238247673875) (lf 855785096552431766) (lf 6913040483) (lf 3457393)) (node (lf 6375612447) (lf 140200686117051) (lf 68726792478821) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 105565599039546) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 5167947789) (lf 3547567)) (node (node (lf 3288604689) (lf 136354877866086) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 136903762043033) (lf 3227973)) (node (lf 7896026205551422750854) (lf 106115288703129) (lf 13208364209916567371814) (lf 3391869)) (node (lf 18144022470681) (lf 106115691421873) (lf 7449960551) (lf 109961632350236))) (node (node (node (lf 1630343) (lf 15033958464) (lf 1630343) (lf 1630343)) (lf 10920940892388331929636) (lf 1744981) (lf 3358995)) (node (lf 10403111059) (lf 106114751783085) (lf 51132995575837) (lf 3375445)) (node (lf 7969822190145161576584) (lf 105016045559963) (lf 7047274569) (lf 12214255623)) (node (lf 123708011454621) (lf 55530505183301) (lf 811059) (lf 116559507521576))) (node (node (node (lf 110512261177481) (lf 15034024008) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 48934106488855) (lf 3162407)) (node (lf 46732801187861) (lf 169328347856916) (lf 15101321375) (lf 3514795)) (node (lf 51129237069845) (lf 139101174472877) (lf 128108608659625) (lf 15301640199)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 16712016057) (lf 117659287601196)))) (node (node (node (node (lf 1089541) (lf 102266795671606) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 128107132035209) (lf 3195139)) (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 66526426865737) (lf 3473719)) (node (lf 47832446984211) (lf 855785096552431766) (lf 6913024035) (lf 3473779)) (node (lf 6375596055) (lf 140200686117039) (lf 7315693645) (lf 15033630744))) (node (node (node (lf 11074183301) (lf 117660227125306) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 647239) (lf 3293449)) (node (node (lf 14026940557) (lf 17047683192) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 119311307448473) (lf 3342663)) (node (lf 48930482233353) (lf 136902151184553) (lf 131407277777063) (lf 3506557)) (node (lf 10625612834976808796176) (lf 106115557105825) (lf 16040902830) (lf 125354795368476))) (node (node (node (lf 22541666230281) (lf 17047224384) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824421) (lf 51133264076869) (lf 3408153)) (node (lf 46730922074131) (lf 106114751766673) (lf 1567320846287601692) (lf 3490133)) (node (lf 32437539397651) (lf 104466155389082) (lf 57731273269289) (lf 12885426183)) (node (lf 123708011454609) (lf 55531042086981) (lf 2040037) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 17047289928) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 12617996333166656798742) (lf 3408169)) (node (lf 117108257235091) (lf 101716973625493) (lf 17114587351) (lf 3457381)) (node (lf 10478164982626875768844) (lf 9298023808194401697964) (lf 136904835899593) (lf 16912449543)) (node (lf 55528357437477) (lf 126457260597382) (lf 8255266875) (lf 138550008840236)))) (node (node (node (node (lf 4630585349) (lf 12214460470) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855876) (lf 8560262142083443769480) (lf 3285391)) (node (node (lf 1433759) (lf 15436873830) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 12691900403601361141784) (lf 3391803)) (node (lf 100615582834835) (lf 136901614297269) (lf 59930162274341) (lf 3408249)) (node (lf 12819112095) (lf 140200551866543) (lf 7315497005) (lf 17046896664))) (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 5436448841) (lf 3244301)) (node (lf 11879587985) (lf 3288719401) (lf 136903761928345) (lf 3490121)) (node (lf 10330573015638421438472) (lf 9150449853405433594008) (lf 127558852591782) (lf 10201653272)) (node (lf 106113677910169) (lf 869299194305052832) (lf 909393) (lf 94569274638376))) (node (node (node (lf 79791760605864921497911300) (lf 1835075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402121) (lf 12544200349672429731860) (lf 3277083)) (node (lf 15944596496389) (lf 3959857203) (lf 16980353181) (lf 3473751)) (node (lf 102814874558611) (lf 139101174472891) (lf 66527500738633) (lf 647175)) (node (lf 6644129827) (lf 97926681115943859833552900) (lf 2072789) (lf 98967589650476))) (node (node (node (lf 9887797112474236461060) (lf 15301640271) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102815948431523) (lf 122060287959238) (lf 3309867)) (node (lf 99516071190661) (lf 34638307680295) (lf 123710025179345) (lf 3408231)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 1117020816129425608) (lf 85772107743256)) (node (lf 55528894341157) (lf 48933166948361) (lf 139104060407996) (lf 105565196386356))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 99135754527527676485861384) (lf 140203706269886)) (node (node (lf 95118293049477) (lf 15034122324) (lf 95118293049477) (lf 95118293049477)) (lf 11068532859376786292772) (lf 1777753) (lf 3391797)) (node (lf 7822230220957683957892) (lf 1396149973036613654) (lf 1013431976714698912) (lf 3285391)) (node (lf 1302559) (lf 106115691405495) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 78582687194285503361908741) (lf 136351656640566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540153895) (lf 6241787981) (lf 3482023)) (node (node (lf 2214731785) (lf 136354743648356) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 123709622509721) (lf 3547567)) (node (lf 118209782210711) (lf 136901614297257) (lf 13134568226422339960868) (lf 3187075)) (node (lf 14966579351) (lf 1581121) (lf 16913375460) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 5839167571) (lf 3260687)) (node (lf 82814444134824463330082835) (lf 4362477609) (lf 14899970202) (lf 3293515)) (node (lf 7969714099905612644488) (lf 11585104751532957909034) (lf 57731273498697) (lf 11543085063)) (node (lf 123705863938201) (lf 680003) (lf 1007699) (lf 11274838056))) (node (node (node (lf 110512261111941) (lf 13422420040) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 121510330671253) (lf 3277089)) (node (lf 46732801155093) (lf 3959840803) (lf 192420910841886) (lf 3162463)) (node (lf 837756402579759250) (lf 106115557138589) (lf 7047028777) (lf 14362402902)) (node (lf 1351717) (lf 1630279) (lf 2039929) (lf 109962706092076)))) (node (node (node (node (lf 1335431) (lf 136351522422836) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 114912455598217) (lf 991297)) (node (node (lf 385041) (lf 17047388244) (lf 385041) (lf 385041)) (lf 130304007577771) (lf 66526426882121) (lf 3522869)) (node (lf 47830433718291) (lf 104465954168998) (lf 7181475939) (lf 3482023)) (node (lf 4228112411) (lf 106115691372719) (lf 59930565189677) (lf 10201194520))) (node (node (node (lf 10000375941) (lf 109963645616186) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 7315628109) (lf 3178761)) (node (node (lf 9731940489) (lf 138553901154406) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 123709622493385) (lf 3342661)) (node (lf 1253401) (lf 136902151184565) (lf 13208337187768711561254) (lf 3416479)) (node (lf 18143888220177) (lf 106115691421857) (lf 7449927727) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 51132995625029) (lf 3522835)) (node (lf 1220629) (lf 106114751783081) (lf 68725718556701) (lf 3391829)) (node (lf 7969822190145161560200) (lf 104466222637226) (lf 7047274537) (lf 12214919222)) (node (lf 106113677861009) (lf 55531042054213) (lf 679987) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 125357748158536) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 12617996333166656897094) (lf 3211559)) (node (lf 46732801122309) (lf 1387137825643986964) (lf 140202833862871) (lf 3375461)) (node (lf 51129505521677) (lf 139101174472861) (lf 136904835915977) (lf 15301927012)) (node (lf 55528894275619) (lf 98531217821735768159698950) (lf 136904768684216) (lf 15033794604)))) (node (node (node (node (lf 872488965) (lf 105565330604086) (lf 872488965) (lf 872488965)) (lf 8412526040113757855906) (lf 7969930299079227113608) (lf 3227907)) (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 48933972287513) (lf 3506487)) (node (lf 47832447049751) (lf 104465886920854) (lf 1876069) (lf 3539315)) (node (lf 6375858207) (lf 140200686117023) (lf 7315693613) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 15033909306) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 778319) (lf 3326217)) (node (node (lf 10805715081) (lf 17047715964) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 136904298930377) (lf 3375433)) (node (lf 10330573015638421454868) (lf 136902151184537) (lf 128108608413863) (lf 3539325)) (node (lf 10625612834976808763408) (lf 7121298999747529801888) (lf 17047609518) (lf 136349911810076))) (node (node (node (lf 40134926082057) (lf 647235) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 51133264076821) (lf 3473689)) (node (lf 29139004465171) (lf 106114751733905) (lf 15101305045) (lf 3539285)) (node (lf 1270031589472165906) (lf 106115557187765) (lf 8121032805) (lf 12886007872)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 2040021) (lf 136350717116456))) (node (node (node (lf 24740957921293) (lf 14227767375) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 12617996332616565440534) (lf 3457321)) (node (lf 86321931657349) (lf 103915996881045) (lf 17114587295) (lf 3506533)) (node (lf 88521223397517) (lf 9298023808194401632412) (lf 136904835899561) (lf 16912539772)) (node (lf 29139809902597) (lf 126458200121478) (lf 2072701) (lf 17047060524)))) (node (node (node (node (lf 4630618117) (lf 116560447045686) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 8560262142083443753096) (lf 3326211)) (node (node (lf 95668115996806) (lf 16644833400) (lf 95668115996806) (lf 95668115996806)) (lf 4228259887) (lf 123709622509781) (lf 3440955)) (node (lf 118207768879251) (lf 106115288719529) (lf 13134568226422340206660) (lf 3449251)) (node (lf 14966595743) (lf 140200551866527) (lf 68726792429645) (lf 92369446043676))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 5436416017) (lf 3326221)) (node (lf 14027071633) (lf 35737416605737) (lf 9150562459341049888920) (lf 3162443)) (node (lf 119307280507029) (lf 9150418326558640242840) (lf 130857387475110) (lf 10469212167)) (node (lf 123705863954585) (lf 869299194036617376) (lf 909361) (lf 98967321215016))) (node (node (node (lf 84122371432581) (lf 15301640259) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 12544182333624451366932) (lf 3490077)) (node (lf 29139004497941) (lf 3557187619) (lf 139103322218709) (lf 3490135)) (node (lf 10537361555) (lf 103916399599773) (lf 66527500738601) (lf 1105999)) (node (lf 87650737709102135901454371) (lf 125907571875973) (lf 2072757) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 16643981391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95669055742114) (lf 122060287959190) (lf 3440941)) (node (lf 117108257235077) (lf 34638307581975) (lf 123710025113761) (lf 3457383)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 1117020816129425576) (lf 92369177608216)) (node (lf 55528357404677) (lf 99135754527527676485877828) (lf 140203773386943) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 15033860148) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 128107132035271) (lf 1024121)) (node (node (lf 94567664820356) (lf 125358553464916) (lf 94567664820356) (lf 94567664820356)) (lf 11068532857727317475340) (lf 48934106603593) (lf 3424565)) (node (lf 7822230220957885309060) (lf 11437260579116744491030) (lf 1013431976446263456) (lf 3408241)) (node (lf 2214846487) (lf 106115691405487) (lf 7315742821) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 6241755205) (lf 3490053)) (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 136903762043081) (lf 3178821)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 1892455) (lf 3219847)) (node (lf 14966841503) (lf 1441187619047604256) (lf 15906668716) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 57727112241161) (lf 5704933395) (lf 3293455)) (node (lf 10134659219) (lf 3288670225) (lf 1810525) (lf 3342667)) (node (lf 7969822190145161576596) (lf 11585104751532957909018) (lf 57731273498665) (lf 12080021511)) (node (lf 106113677893777) (lf 811075) (lf 1007667) (lf 109962437656616))) (node (node (node (lf 92919001391241) (lf 116561655005256) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 990910679573102740) (lf 3359011)) (node (lf 29139004465157) (lf 1482805) (lf 15101321431) (lf 3211615)) (node (lf 1286173) (lf 139101174472885) (lf 66527500509225) (lf 1835015)) (node (lf 29139809902627) (lf 56630687899719) (lf 206716307046488) (lf 11543371820)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 128106595131529) (lf 3162371)) (node (node (lf 9961593105864873607174) (lf 15034138710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 48934106505241) (lf 3359031)) (node (lf 30238650343447) (lf 104465954168982) (lf 6778806307) (lf 3359091)) (node (lf 6375596059) (lf 106115691372703) (lf 68726792478765) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 12482895930) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 6241755149) (lf 3211529)) (node (node (lf 10805715085) (lf 17047535718) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 136904298930389) (lf 3211591)) (node (lf 13745439023113) (lf 101716973658265) (lf 13208364209916567142438) (lf 3441021)) (node (lf 35736342732825) (lf 106115691389105) (lf 13503516619794991923246) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 136352327729216) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 51132995624981) (lf 3277079)) (node (lf 15944596496403) (lf 106114751766697) (lf 68725718491165) (lf 3424597)) (node (lf 1269787) (lf 104466222637210) (lf 66527500755017) (lf 12482723847)) (node (lf 123705863905425) (lf 46734143692805) (lf 1666398938913718322) (lf 15033761832))) (node (node (node (lf 7379454313395251101828) (lf 136352864600136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 12617996333166656897046) (lf 3309863)) (node (lf 86321931657363) (lf 1387137825643986964) (lf 123710025162911) (lf 3391845)) (node (lf 51129237020685) (lf 139100905971869) (lf 136904835915945) (lf 16643981319)) (node (lf 29140078370853) (lf 127008023060679) (lf 8389615723) (lf 125355869110316)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 3252619)) (node (node (lf 1302663) (lf 17047404630) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 66526426865689) (lf 3522871)) (node (lf 84022336846697872777953286) (lf 106115288719541) (lf 59930162520101) (lf 3252619)) (node (lf 10805829787) (lf 105015911309487) (lf 8389501005) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 125356808634426) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 909391) (lf 3178765)) (node (lf 11879456905) (lf 16040583343) (lf 123709622395033) (lf 3408201)) (node (lf 10330573011789929414664) (lf 136901614182553) (lf 130857454854342) (lf 3383707)) (node (lf 106113677910173) (lf 869299194305118384) (lf 7449976913) (lf 138548935098396))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 51132995510293) (lf 3490073)) (node (lf 46731190509587) (lf 797232803100295312) (lf 16980386013) (lf 3359063)) (node (lf 102815008792731) (lf 106115557187757) (lf 7047258185) (lf 13422362631)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 2039989) (lf 138549740404776))) (node (node (node (lf 24740957888517) (lf 14362001487) (lf 24740957888517) (lf 24740957888517)) (lf 10994736874783114616866) (lf 122610110881943) (lf 3506473)) (node (lf 99516339658901) (lf 846777897163456660) (lf 140202699579551) (lf 3539301)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 128108474212521) (lf 2080775)) (node (lf 55528894308389) (lf 1646665) (lf 8389615709) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 647245) (lf 3350935)) (node (node (lf 1187857) (lf 16913268860) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 119311441764553) (lf 3277119)) (node (lf 100615985504407) (lf 106115288719513) (lf 13134568226422340206628) (lf 3473785)) (node (lf 10671579287) (lf 140200551833775) (lf 68726792429613) (lf 94568469331996))) (node (node (node (lf 188423) (lf 17047175226) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 12396576851988690042896) (lf 3162383)) (node (lf 14027202705) (lf 26941055115281) (lf 1827037) (lf 3195211)) (node (lf 88520954929289) (lf 9150449853405299277976) (lf 1908841) (lf 10470088732)) (node (lf 123708011454623) (lf 869298094524989600) (lf 892977) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 16643981379) (lf 92918464454789) (lf 92918464454789)) (lf 101716168319113) (lf 12544200348022960848916) (lf 3522845)) (node (lf 46731190542357) (lf 3557187603) (lf 123709890928797) (lf 3539287)) (node (lf 12550643867) (lf 139100906021037) (lf 57731139051561) (lf 14227767303)) (node (lf 11208532131) (lf 125358554284229) (lf 1876181) (lf 102266124582956))) (node (node (node (lf 86321394720901) (lf 16912449615) (lf 86321394720901) (lf 86321394720901)) (lf 102266259734699) (lf 118761685827734) (lf 3457325)) (node (lf 117110136316053) (lf 1396149973036711974) (lf 123709890961617) (lf 3506535)) (node (lf 8117414157133615939732) (lf 34638576148527) (lf 1049465172316979368) (lf 94568200896536)) (node (lf 55528894275589) (lf 99135164195684672269221896) (lf 17114710238) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de23785cd0601 0x22e611485ad0a55 0x20dc41883cd08b1 0x83400848bb905a) (w 0x1cb434248bd840a 0x1c6a460c71b117f 0x188c34348c38e5a 0x185438b86c0918b)) (q (w 0xe8a463c0030842 0x1b32464c093012a 0xb6417548cb8e5a 0x233e38686f2919b) (w 0x234e28f88d18d12 0x185600186170c29 0x23c30987270c81 0x54c0a886178006))) (q (q (w 0x23560b9817100ee 0x85e003800f042d 0x1be246bc7370d1d 0x236637686f98e6e) (w 0x7cc112851f0a56 0xca41db48db8a16 0x237e46b871891bb 0xbaa395c72d0e55)) (q (w 0x18a436948e185b6 0x2396462872e91c7 0x239e16d85f905d6 0x1172474c1f705d1) (w 0x18ac39148eb8792 0x272476c68d0bce 0x272477c1bf03a6 0x7ec17448f1838e)))) (q (q (q (w 0x23d60f782e891e7 0x23de0dd81cd0139 0x187e047861f0c91 0xc0a324c0830531) (w 0x18b247cc52b0b96 0x23c02d863f0e4a 0x1c3e38785ce91f7 0x1a2a47ec48910d1)) (q (w 0x1cb432948ff91c6 0x4dc342c6850ca7 0x1a36315868c9203 0x1c62481c2250a55) (w 0x15ac29c49058df2 0x1a5e3158696920f 0xc3418881a30251 0x190439386be9213))) (q (q (w 0x1942485c08f0842 0x19c2347c68f0e6e 0x83c134490d91ae 0x222a487c577065e) (w 0x1f0a488c5dd0bc6 0x52a197c32b065e 0x2262489c4b703a2 0x4248ac84d03a2)) (q (w 0x1c7437849178ea2 0x22f63ac88bc8de3 0x213a48cc7610139 0x222248dc3370662) (w 0x1c6a48ec4bb0966 0x248622e891f9196 0x19f2491c71b0bcd 0x17e2492c6870e3a))))) (q (q (q (q (w 0x13b423e4927899a 0x24ae222845c9253 0xf8c20c492d8912 0x24c61c5834e925f) (w 0x9b413581df0431 0x24d639686ee9267 0xb3404e47078e0e 0x230e46186ee926f)) (q (w 0x197a33fc70d0cfd 0x1894344465f8c56 0xb34119826a9273 0x24f611783109277) (w 0xaa449fc19b0139 0x8cc1c683129283 0x1bcc38686d09287 0xe261c4809c928b))) (q (q (w 0x1b4c314868b05e1 0x2344290494788ba 0x18024a5c2ed1293 0x12e40a5494d8722) (w 0x150c290494f83a2 0xb6417649518a16 0x255634682ec92a7 0x17b2398c70d0e61)) (q (w 0x236429649578976 0x256e1f7847e92b3 0x1c7a4aec37b074d 0x182c458495f8c4a) (w 0x258e0ce860292c3 0xbc24b2c23704d1 0x259e37986250d12 0xde41a749698a42)))) (q (q (q (w 0x25b647f845c92d7 0x25be25d85790bd9 0xc3a4b8c2330139 0x77c1364973870a) (w 0xe5404e497584d6 0x25e61dc89778726 0x212a4bdc5db0f6d 0xcdc4b7497d838a)) (q (w 0x25fe1cc830e92df 0xd324c0c5dd1161 0xe224c1c279070e 0x7140a24389870e) (w 0x261e2768502930b 0x2724c4c20304c5 0x180a4c5c34f02ae 0xb6c177498d89da))) (q (q (w 0x66c30188a0931f 0x25f20dec1bd033a 0x18a432e497d8386 0xe5e1cb834c8c53) (w 0xe5a32ec6bf0841 0x13dc04e439784f2 0x9ee13d834c89ef 0xefa35fc4b71309)) (q (w 0xb3c4c4498583a2 0x1b3e38e86ce9323 0xaac135471d8e5e 0x7dc4524993856a) (w 0x23441744995901a 0xbac2e6845c932f 0xff24ccc0e5092a 0x11ba4cdc4010152)))))) (q (q (q (q (q (w 0x15c41f8499d888a 0x142c28f499f87ea 0x268e16d82e89343 0x184630886bd0841) (w 0x1af605d82ab0139 0x1eaa4d2c3ef08f5 0x180a4d3c7ad0926 0x13744d349a98722)) (q (w 0x74c28385030882 0x180c15b8395013a 0x181c3d387b70bfe 0x121439f84ed0c1a) (w 0x13a43d849a78f62 0x26b630687a69357 0x1eda4d7c50303a2 0x26bc26e89b18c0e))) (q (q (w 0x1ec43bd87ad1356 0x269c3d784910912 0x269e3dc85e7090a 0x2724d5c2370a75) (w 0x139c23d49af823e 0x181c2ec87b69367 0x269e4d385550f66 0x2724dac12108f9)) (q (w 0x6760ce89b78176 0x1a7e32287050d3d 0x73416a83310779 0x854004821a9373) (w 0x86e1c2834e842b 0xbc236bc7370dad 0x230417449bb81ca 0x8942a9824c937b)))) (q (q (q (w 0x151c112824a937f 0x270e2b582649383 0xedc1df839511e1 0x89417f48f186d2) (w 0xfbc2b4853a938b 0x27260918310938f 0x147a4e5c2db11e9 0x1bcc4e6c5f90b86)) (q (w 0x1a2431186250e5e 0x1bac32b46238d0e 0x1b0a343c7210caf 0x1b8c30dc4210c36) (w 0x7c60f882508d87 0x98a4e7c22f0619 0x153c2f349d1827e 0x11724eac49313a7))) (q (q (w 0xc8c18749d781ca 0x15409d49d98246 0xde418649db892a 0x277e091830e93bb) (w 0x24aa4f0c3270619 0x172422e49e3879a 0x155c29249e58a42 0x48c23f49e7879a)) (q (w 0x27ae285851c93d3 0x1b324f6c9350ce5 0x1bbc4f246538ca6 0x1b0421046cd8d9a) (w 0x1b3431089228d83 0x8741f2853a8c43 0x1bbe486824e8d9b 0x11142f3891f08b5))))) (q (q (q (q (w 0x247e11b830c921b 0x19d24f7c8df0bcd 0x257c33a46258c4a 0x26f64de85e692bf) (w 0x14a24f8c8d105dd 0x190404749f38a16 0x18ae31586588c83 0x27232cc7310de5)) (q (w 0x14b2379c2d30596 0x444180473187ce 0x27de10e824e93eb 0x1c762fc871d08b5) (w 0x116a33ac9390ce9 0xf344f549398b9a 0x27e610e831093d7 0x185a4fdc1f712a5))) (q (q (w 0xba24fec10f0216 0x171422d49ff85b2 0x280e25a85ec9403 0x28162888513118d) (w 0x1472503c06d0831 0x121c1e6845d128a 0x196428f4a09888a 0x282e2e385cb0bf2)) (q (w 0x24fa506c36505ed 0x24fe188830f0566 0xbaa507c2d90605 0x147a508c13b0d0a) (w 0x142c2a389c113da 0x7dc2ac825093db 0x1b1e36384209427 0x285617588ff08b5)))) (q (q (q (w 0x11f250bc6f90ce1 0xb3c1db4a198946 0x250e18e89429437 0x4da318c7170c61) (w 0xf942384a1d8216 0x1aae38b86aa943f 0x183e392860f0005 0x288604181c10305)) (q (w 0x1882511c06b04d5 0x12fc30146218926 0x8d42d88538944b 0x28a62228470944f) (w 0x1c62515c0670181 0x25dc3014a2d8dae 0x48c0a54a2f8882 0x28ce22085069463))) (q (q (w 0x28d61cf83a10139 0xee249bc2d5126d 0xb6447a4a3791de 0x7ec0f787d09473) (w 0x282c31182e89477 0x13b45178506947b 0xe3c1c6809c945f 0x2906084846e947f)) (q (w 0x272521c4bf08f5 0xcc0824a458346 0xc3408f8970948f 0x111422d4a49861e) (w 0x172422885209497 0xbb433a824a88a3 0x1bac34582ea949b 0xb2c1dd46d38da6))))))) (q (q (q (q (q (q (w 0x26f2527c977013a 0x294616c855d03ee 0x28ba529c331077d 0xe2c1dd4a2f8942) (w 0x12244474a5586ae 0x296616c89c494af 0x191252dc1f70fdd 0x1a7c04746458e0a)) (q (w 0xe0e15d82c70706 0x1a7e167833d0771 0x20ca52ec3ef0901 0x2632517c751145e) (w 0x1c943304a5f8716 0x124c4354a618c7e 0x2986530808e94c7 0x2282532c55b0bcd))) (q (q (w 0x7dc3ca4a678722 0x1b40a64a698efa 0xe443bc8a3e94d7 0x11c024830a94db) (w 0x29be09184808617 0xbaa538c0350209 0x8cc47749399272 0x4941874a73861a)) (q (w 0x122424b8790824b 0x29de15b809c94eb 0xd3a387c7370e1d 0x57c1a8415b82b6) (w 0x29ee2b385e694f3 0x147a494c4a51251 0x9640a14a7d8b96 0x250605d894094ff)))) (q (q (q (w 0x149234cc7370d31 0x932540c71f119e 0x17c1314a83844a 0x184e3098002950b) (w 0xb7c16e81f50c29 0x1916322808e950f 0x11ba503c3ef140d 0xef2544c4450222)) (q (w 0x142c2954a8b8722 0x2a3e220809c951b 0x1c213ec2b104f9 0x295c4424071808a) (w 0x8fe024823e94af 0x49a120c0490481 0x11c0954127808e 0x4a602381288257))) (q (q (w 0x462037c04500dd 0x10c421f4119807e 0xfa602183e8887f 0xfb21f5c04307d5) (w 0xf402b43ed8086 0x16601e805880af 0xf5a02dc03d00b5 0xf041ed43d78782)) (q (w 0x139621a84e487b7 0xf6221bc4370b5d 0x10411543d98782 0x45e01f81168457) (w 0x243a116c0410459 0xcd44a745af80da 0x24ee18e893a921f 0x2a224a7c5431341))))) (q (q (q (q (w 0xf447d4a898916 0x236e2a388da91f7 0x2812486c4891219 0xfc4fe4a05878e) (w 0x29261918a4893fb 0xa1c1c2c50705 0x1864001461d8c3a 0x9631380248007)) (q (w 0x23a30cc643011d 0x191c04746278c7e 0x18fe32580c4811f 0x772062c64d0189) (w 0x1b1421041dd8cce 0x190e38885ce8843 0x173a323c7150b9d 0x1cdc31f45cf8e26))) (q (q (w 0x77639b81dc8c7f 0x1bf2325c70d0d71 0x1c34385464d8e1a 0x1ae637586ba8ccf) (w 0x9235dc6eb0db9 0x1cb434d40258dd6 0x190e39686428d37 0x19e2340c6a50d01)) (q (w 0x1a9406246798d4a 0x1a9639286e4818b 0x189a335c7250cd5 0x1c9c31c46278e4a) (w 0x1aa639386a88c73 0x1972309c7270c25 0x1c5c358465d8e4e 0x19a638b86688d63)))) (q (q (q (w 0x18ca001c7050005 0x1ba404746338dd2 0x10863748420811f 0x18f231ac6a10c69) (w 0x1a8430e463d8d42 0xfa61e183e88c3b 0xfb21f5c3c307d5 0x10cc1f443ed8786)) (q (w 0xfae21983ea87d3 0x421f6c43307d9 0x1d6400846a18096 0x1b763a180108d8b) (w 0x42372c7790021 0x1cfc00846e98eda 0x1bf63b280108dd7 0x42382c7610021))) (q (q (w 0x1d54008470b8e92 0x1c463b880108e1b 0x42389c73b0021 0x1da400847158eea) (w 0x58e0b180108e2f 0xc02392c2d905fd 0x7dc3d9472785b2 0x55c1a8472d8f3a)) (q (w 0x1f4239bc389013a 0x143c387473f8b22 0x1d86286870e8e87 0xd5c16582d30e6d) (w 0xb7416f86148e6f 0x2a461cc83528ed3 0xbac549c8bf0d21 0xc3a54ac2d90e4e)))))) (q (q (q (q (q (w 0xc7c1da86f3023e 0x27254bc38506ae 0x32c0954a9980ce 0x88417f4a9b833e) (w 0x7cc1284a9d85c2 0x2a8604982d6953f 0x2a8e43785d110e1 0x1744552c5d7101d)) (q (w 0x1a5435d8470954f 0x2aae1e784609553 0x2a72556c21f13f9 0x138c3014a9d86fe) (w 0x2abe4fa8a8906f2 0x2ab2558c8d70dae 0x16544f34aad8442 0x2ad607282ea9567))) (q (q (w 0x116a55bc0dd05d5 0x1d41444ab9888e 0x42c31f4abb857e 0x5b409a4abd888e) (w 0x122c222811108b6 0x2afe027824c82db 0x2b0602a856504a1 0xbb2561c5850bf5)) (q (w 0xb4c4bc4ac59526 0x17644524ac7877e 0x2b2e2ee833c9593 0x2b362af83cd13c9) (w 0x13429d821d0499 0x129c2b683ef0832 0x186435883ea959f 0xdfc112805500a6)))) (q (q (q (w 0xc0c23881370702 0x235c36b865713ea 0x44417086830d16 0x1394352866095a3) (w 0x2a24029818b0366 0x195c35d8137026a 0x1986088848b0d2a 0x231a352c3cd0a41)) (q (w 0xad42da4ad381da 0x2b561f789c70a6e 0x194256bc3c90a41 0x7cc28f46518dae) (w 0x2b6e274860295b3 0x20d256ec4a31069 0x1ada56fc82d096a 0x151c28f4ae1926a))) (q (q (w 0x19343444ae38a16 0x74215807a95cb 0xf409b401d93ae 0x7bc52d4ae7807e) (w 0x2b3624a8acc94b7 0x20e2574c4790621 0x1bca575c56d0a16 0x2bb61df83b9071e)) (q (w 0x184431b4aef8642 0xa24142807b04ea 0xbb42e689d695e3 0x1bdc37a868d11c6) (w 0x87429c4af38a42 0x143428f4af58496 0x3240814af78b0e 0x2bee16d8ab495f3))))) (q (q (q (q (w 0x229a57ec21d0619 0x7dc5664aff8ba6 0xdac5764b0181ca 0x2c0e2c986c095db) (w 0x2c163eb85d10fa9 0x2bdc29283d30cb9 0xf141e3870e960f 0x2c2e53081b29613)) (q (w 0x11722b4c56915a9 0x134a56ac3c50782 0x1172269c61b0dc6 0x197430dc45b084e) (w 0xb943a183d88dc7 0x1b1c308861d0d4e 0x2c3635583d88e87 0xdbe1b3836f0f4d))) (q (q (w 0x932587c5130a59 0x641274b1180aa 0x186c2694b138496 0x147a58bc45b162b) (w 0xb143f04b1983d2 0xde43004b1b8582 0x2c7e2748504963b 0x261a590c21d0a55)) (q (w 0x6b409d4b238942 0x4244fc4b2580a6 0xafe15f825093f3 0x187422380d308b9) (w 0x164c2c3851b0d8e 0x2c9e1c8830e8a37 0x2bdc58385930cb9 0x2ca61c08300960f)))) (q (q (q (w 0x1b1a595c5e1114d 0x2cb62e285f30c36 0x2cbe02781f904a1 0x2ab617f8aad0601) (w 0x14a20f8c04f03e1 0x3344754b318b56 0x2b9c56a890a91d7 0x2c662878b189667)) (q (w 0xf161e283c108b1 0x2cd61b283630f3d 0x219a268c6c309a1 0xb844e246c38932) (w 0xf540fc89e4966f 0x185259cc9351196 0x92a59dc6c10a1e 0x17242964afd95fa))) (q (q (w 0xb840878b28967b 0x2cfe286851c9653 0xf620c3c187026d 0xde44c64b418d5a) (w 0x2d1627385029687 0x2b625a3c4e9107d 0x111c22e4b498a1a 0x2d362c888369697)) (q (w 0x223a324c2d30c91 0x11625a7c86b07de 0x1b1a5a8c72f0d9e 0x18622c7c5a30b1e) (w 0x140a2d1c38106fe 0x202a208c5050822 0xee2405c7ff0ada 0xefa5a9c3210722)))))))) (q (q (q (q (q (q (q (w 0x6ac0b84b5585a6 0x122c5254b5782a2 0x2d6632586d09497 0x1f6a495c48b1255) (w 0x1ec25adc7a106d2 0x1a525aec7ed06d2 0xd8c5634b5f8d76 0x14742e48458958f)) (q (w 0x1174329813696c3 0x14dc15a823e8ca7 0x167c56c423f8a76 0x2d96190830e96c7) (w 0x14a25b3c3690775 0x2c7417f4b698b52 0x2dae112852b0b52 0x12c45b6c4ed08f5))) (q (q (w 0xb042ca89ec96df 0x28fc1de4b7183e6 0x2dce18f81d100d2 0x26ba5a4c58d1691) (w 0x28fc186830f047a 0x36c09d49af863e 0x13c454740db809e 0x244a547c5030a12)) (q (w 0x244e18f812316e6 0x2714297864d0d25 0xe4445a4b73844a 0x2bce0fb8af296eb) (w 0xbc25bbc8d11375 0x7dc4b44b798d1a 0x25a628580df154a 0xe141ab8397146d)))) (q (q (q (w 0xad44a688b4946f 0x293415c83bd11de 0x2dee3ba830d043a 0x2dea5bec4e30a0d) (w 0x28dc41e82db16ea 0x233c28f85950fe6 0x142c3ba82f10d12 0x277251bcaa703ee)) (q (w 0x1a8c12583a7043a 0x26ec34488c50c4a 0x28dc42881af058a 0x277606f8aa703ee) (w 0x63403e86390c81 0x2cca03ec17102e6 0x1f422981350322 0xe9c02982230b2a))) (q (q (w 0x284c1258af70a3e 0x238c31288cf0d46 0x1a2446286570c52 0x6bc16289bb0d16) (w 0xc84407885103ee 0x21fc3b989dd0636 0xf4c1ea850b01be 0xb64526407d92d2)) (q (w 0x27ec553417183ee 0x234a0c6c7010d1a 0x7dc0b889fb0b72 0x8940c6852b154a) (w 0x14fc285807d104e 0xbb203ec89f01be 0x172c2e4817192da 0x2a9c0c6c1f715e6))))) (q (q (q (q (w 0x15b44388495079a 0x37c29f807d115a 0x232c4cc407d95fe 0x16dc1fe4223917e) (w 0x1b4437c864b0a52 0xf9c504892b0d96 0xc6e1e6850b092a 0xef22dbc4a316d9)) (q (w 0x16dc45a45b994e6 0xfcc453831b112a 0x15bc2ba8871115a 0x227c03e87d70af2) (w 0x1f629f877501be 0x16de4fa8b5f1511 0x5c600c801b02e1 0xfa231cc1ff05d9))) (q (q (w 0x4624b4c6130d5e 0xbfc00181910c9e 0x2da42ff40038606 0x1bfe35d86fe8233) (w 0x20b20c6c0e50319 0x14fc4f3851f15d6 0x140425c87849333 0x10042718439025e)) (q (w 0x1ae4238846d07fa 0x147437686f50dae 0x111428583cd1412 0x2b02097c48707ce) (w 0x251422c46758cea 0x4bc1e684c70a3a 0x4be2858445090e 0x16ca4eec0e51529)))) (q (q (q (w 0x13a430185ff056e 0x4be2a2812e946f 0x1b62539c2c11581 0x116c2368aa59196) (w 0x1a3c09b4aeb888a 0xb541df468f8606 0x41a599c1c715e7 0x16ca080c101000e)) (q (w 0xe7c2d941078726 0x2dd616c88e896bf 0x2b8a356c61d0d59 0x4242404ae383ee) (w 0x93c026814a96f7 0x2c0e2c38b0296ff 0x4aa5c0c44508d9 0x1ea5c1c14d018e))) (q (q (w 0x189e31386378c6e 0xeda5a2c4dd1689 0xe440db8b858de6 0x15fa5c3c32116a6) (w 0x7340a5825b00d2 0x17a41878311147e 0x1fe212dc3210ba6 0x6a40a545e98bae)) (q (w 0x2d642024b898212 0x9c019826896b3 0xbc454382ea804f 0x15640fb824a950f) (w 0x4be09788389717 0x2e362bc856f105a 0x4242098b7d1339 0x1e140e1825b029a)))))) (q (q (q (q (q (w 0x33407580e50f4a 0x238c45d845b0ada 0x266437686f50dae 0x16445c687c103ee) (w 0x112c2e8883d0ea2 0x11142e988370bda 0x72c5a3850284b7 0x174441e84cd0f4a)) (q (w 0x20ac41a825b098e 0x22ee2d48b2084b7 0x20fc1c8894d061a 0x7dc28f86ed0df2) (w 0x20e43e085910a16 0x121c416856d0af2 0x14fc2e8883d04b6 0x20ac2e988370bda))) (q (q (w 0xe444c6883484b7 0x20ac12d8833107e 0x2c865b6883284b7 0x2d1e2e8860b1079) (w 0x174c41b425b84b6 0xc84305882a96fb 0x96e2e8883d04b6 0x11de3018477061d)) (q (w 0x20ca0c6c3cd0319 0x20b25c7c92b15ba 0x2e461e68833094e 0x4bc5c9c56f1355) (w 0x12e43c2818d0f82 0x1d4441983f1106a 0x20f42c8825b090a 0x2b742ab83f70ba2)))) (q (q (q (w 0x2df412d8adf04b6 0x6dc51f8b84825f 0x96e1908aef038e 0x268256ec5d51061) (w 0xba24d0c59103ee 0x22fc49a8adf94fa 0x16440fb8a130ce6 0x17a40978adc970b)) (q (w 0x4662718118825f 0x2dd25cac64d0da1 0x7dc4f386f70d1a 0x20c42eb87f90b22) (w 0x20f42e988370baa 0x2e5e09788130ba2 0x14b25ccc5910a49 0x26fe11289bf07f2))) (q (q (w 0x2d325cdc8cb08b1 0x2d362e8883d0aea 0x15bc5c683f31641 0x164441a84b90bda) (w 0xfdc2e8883d0ea2 0x20dc19b85d51062 0x2b841fe4b218ba6 0x20fa5c6c51d15c3)) (q (w 0x1e145cb87c11642 0x2c844b7882c9643 0x6441c14b978f0a 0x1bb446b87250606) (w 0x1644112899913da 0x1fe441c82d903ee 0x20c441b85d70ada 0xcd42ea85d30bda))))) (q (q (q (q (w 0x174441e874f105e 0x20b425d812f1026 0x2e5c3e087851642 0x26660fb89ec8e9f) (w 0x1d3e3a78b471055 0x27b627684a30901 0x2c8606980e30c25 0x1fe441b84950319)) (q (w 0x17542eb85d31062 0xf9c5144b478e9e 0x7a44634b978222 0x23444d041e98b16) (w 0x20f40728b7d13f6 0x4bc409874f0ba2 0x2df62a685e915ba 0x4bc40982d90bd1))) (q (q (w 0x2e7e0d28126973b 0x256c11f847b001e 0x20b42b684a707de 0x1a2447188cf1602) (w 0x20dc07289fb0d16 0x175c2e988310ff2 0x90c09688330baa 0x20e43a7812f1026)) (q (w 0x1b345144b0196fa 0x1a0c46b86d70606 0x20dc24580e513f6 0x175c2e988310ff2) (w 0x2e745be88390baa 0x204c3a78b010222 0x91409b46cd825e 0x88410f86169603)))) (q (q (q (w 0x4e40c489f48c2f 0x2e76088862b0d2e 0x14fc2b68b471059 0x1b365be88390d9a) (w 0x17b25a3c6e709c9 0x240455a4b7d8666 0x122c08882d901ca 0x20e44f5882c9203)) (q (w 0x14fc2b78b4d0af2 0x15d441b86cd0f82 0xee40ce8602969b 0xb54166833312ee) (w 0x23240d18a769743 0x13b430185ff08fa 0x1b5c55788330946 0xb6455a868311ae))) (q (q (w 0x204c3a885d70ff2 0x2b741d2874f025e 0x2d343e048c9906a 0x2e4441b4a778d9a) (w 0x17b45c785d3155e 0x1b5c47188cf14ee 0x1a0c345868911ae 0xccc3a780e5156a)) (q (w 0x232441586cd0f82 0x2b74097881305b2 0x9a2097c83f0bd2 0x17142fc45e9843a) (w 0x1d3e482852e8d9b 0x17e2464c3e713aa 0x230c2f34a778b86 0x14aa5a6c94f15bb))))))) (q (q (q (q (q (q (w 0x2e3e4e282250b96 0x20ea5c8c1590989 0x17fa5d1c12f0c0e 0x41e25f8a25020e) (w 0xee41db89630d79 0x70c5294a258722 0x2e9e0db809c974b 0x2ea609785551075)) (q (w 0x14925d3c1c7174d 0x7ec4de4bab83ee 0x2ebe0f68614975b 0x2ec617485cb0a41) (w 0x3ac5d9c5db1061 0xa7c14d852a976b 0x20c45b78832853f 0x20ec2f389d5091a))) (q (q (w 0x12945b6452b825e 0xc8c08f814a96df 0x2db61f78b6c976f 0x20ea4b2c32312c9) (w 0x20fa5dcc12f0c1a 0x1c6c2f38489145e 0x157407582f1117e 0x2ee441581d103ee)) (q (w 0x20f45d9812f1076 0xe4c3004a2f9746 0x230c28f4bbb8b62 0x183c35383d6977b) (w 0x28be51788348c1f 0x204c29485a91299 0x254441989bf07ce 0x1be433c893516de)))) (q (q (q (w 0x14ac38c87230e36 0x15745dc882b106a 0x4bc41d882d03ee 0x1d4429383f30a16) (w 0xf34310452b945e 0x7dc2ae80eb0c43 0x1f04295883e96df 0x2efe4af85e68a57)) (q (w 0x20cc15c848d0496 0x73410e8123077a 0x1d444d7830d061e 0xe4418f812f1076) (w 0x20d40e88b449783 0x2944242848d1066 0x2f044098ba3107a 0x20ac2958839107e))) (q (q (w 0x20c40fb855d1772 0x1f04517882d16de 0x1c8a295c12f1076 0x125c5d9483996f2) (w 0x1e145d1883d145f 0x2d16097883b0a56 0x3745a288390bcd 0x15740fb852b0f0a)) (q (w 0x14ae097883b0f82 0x16e4576838d11dd 0xbac16c8813063a 0x20e40fd87df059e) (w 0x1a34295875101ba 0x16e65dc882b0e46 0xcc41b582cf1309 0x7ec5da82f0930b))))) (q (q (q (q (w 0x1a3429589850fbe 0x1f7e5dc882b0e46 0x16e63ef85b90f09 0x16e43efcba31079) (w 0x20b424688328b73 0x4bc41d8a8f130e 0x2d163a888ef090a 0x20ec5d48a2f0bcd)) (q (w 0x28be3ef85b9025e 0x204c5b7c1091529 0x20cc03689130296 0x3ac2498489105a) (w 0xef41bc85db1062 0x28bc3c2833103a2 0x179c242852b0ea2 0x16e4097883b1752))) (q (q (w 0x1d465dc882b0fbe 0xb3441f84d71689 0x1f7c5d485e70ea2 0x20ac097883b0b72) (w 0xc4a295c52b1772 0x28fc04e85b9823e 0x1d4619882d5059a 0xc423c2c50d1675)) (q (w 0x87413147df827a 0x20c616c8bac905b 0x179a295c52b1069 0x1472489c5cb177a) (w 0x2cee22e8a2f8b92 0x2432580cb010605 0x7bc3df4b4581d6 0xabc15981e296f3)))) (q (q (q (w 0x65e0cb89b6855f 0x14ea159c40907e1 0x102610882070d42 0x1a8607580dd0f1d) (w 0x1c00782d10431 0xacc484826904d6 0x17b4025831108f2 0x12c18881a3013a)) (q (w 0x26ac1868539056e 0x15bc11b85d70ba6 0x99405b82688567 0x2504523814c88f3) (w 0x19c1f8826b0976 0x11e4159811b0246 0x12c15b81a3013a 0x26ac29c8311061a))) (q (q (w 0x15bc11b85d50bae 0x12542af818c8567 0x11e62668a4a831b 0x4a2484c53507e5) (w 0x17cc1a34129833e 0x191432d890b02aa 0x67e035826c82ab 0x196e2ea85d71005)) (q (w 0x1e4c442848b111d 0x142c2a0851e9357 0x29025d1c591136f 0xe443018b6509c6) (w 0x2d961c283b69483 0x2ea62bc84b516f9 0x1945d6c21104d9 0x32e06581289767)))))) (q (q (q (q (q (w 0x105a094c2370621 0x11c2032c06507ba 0x8241364417967a 0xc3259ec2d100be) (w 0x2a425dac233073e 0x1241884a918196 0x16ec2944bb9808e 0x27ac3768b8d0df2)) (q (w 0x1faa2ddc3cd0a16 0xbba5dec7af06d2 0x1bc45b04bc183f6 0x2d862fc872f0d9e) (w 0x26da5e1c0df0635 0x27c62ca81fb13e2 0x17fa5e2c6bb0de9 0x37c38e4b5f96be))) (q (q (w 0x2e9a5e3c445099a 0x2f261df83b70726 0x18025e5c60b1095 0x2ba41f84bcd8732) (w 0x2ba65c982370096 0x2f3e18881a30619 0xf345cb8bc50a41 0x231a5e8c50b0a8a)) (q (w 0x1cc21e5c3cb07a2 0x2e9a398c5450a16 0x2f4e1db83b9059a 0x26da50dc36b1435) (w 0x1f6a5eac1fb0b2a 0x2d6422c4bd786d6 0x28fc092809c96b3 0xfc602583f0824b)))) (q (q (q (w 0x14ea5ecc1ed0a35 0x2ccc51f4bdb8ad6 0x2f5c4074a3f97a6 0x2a125ebc5910b2a) (w 0xe141864a858412 0x67e16a819e97bb 0x147a5efc23717b5 0x14825f0c50b0a8a)) (q (w 0x52a5f1c3d103fe 0x24c0338be58256 0x196632c85f897cf 0x1ada1bdc37b1529) (w 0x1c3c3764b9b9736 0x2fae33c824a97d3 0x42402680cd0291 0x238c238840108ba))) (q (q (w 0x1bb437a86d70d72 0x142c2a283cd0a42 0x11c624383e7088a 0xf342968b9508b9) (w 0x142c22283e7090e 0x27d434b8646972b 0x394562830297db 0xfa45984ac585b2)) (q (w 0x902598c6b30d8e 0x187459841e183c2 0x4bc41d4241888e 0xfce02583f29077) (w 0x267a1fac04b07e9 0x124484499f8096 0x2cc659a8b5a9213 0x192259ac4891339))))) (q (q (q (q (w 0xc94159464986d2 0x2d6e2bb8bb28567 0x27aa032c57700c9 0xb4454249eb8a8a) (w 0x2af61718abc950b 0x2e5a55bc2db156d 0x15ac2044b97890e 0x24fe5dc893e8813)) (q (w 0x2e1a18dc54b0635 0xf043074b8786d2 0x26862a689a08c1f 0x2f0a51fc31d147d) (w 0x123c5e84bb38a82 0x5c607681709787 0xf2a30bc0410c2d 0x37c0b643cb8782))) (q (q (w 0x26fe2a989be82db 0x2c5a2ddc54b0b75 0xf043a14b17886a 0x2af60698abc8e87) (w 0x2c5a5c2c5591709 0x19c0a14b1795aa 0x2b942964bd18662 0x2b96285822513f6)) (q (w 0x2b925f7c6970ded 0x26fc2904ae58a8e 0x1a4c49a86250c9a 0xb6411283030d22) (w 0x2a7a4dfc1f70a16 0x29840d84a9f8abe 0x298618f830e8363 0x2b762858add15b1)))) (q (q (q (w 0x2912574cae90bd9 0xefc1dc82a9016e 0x9e414a42a9808a 0x263c47285f8948b) (w 0x167c0fd88e58be2 0xcd425c85ec97e3 0x2fd6029813897e7 0x1c8a5fbc2db1781)) (q (w 0x124c59d495592aa 0x233c4a74bf9879a 0x2c7e26c8b1e929f 0xd321c3c38706a1) (w 0x2fc58f4bfb8716 0x72c5e483b912ee 0x2c7e41088290e9a 0x2ff6309866d0459))) (q (q (w 0x2ce255cc0d31571 0x2f641764bff81c6 0xbb25ecc0e50c72 0x12ec1f84c019226) (w 0x15944364c038956 0x2fbc4e24c058ab2 0x15043e949c585b2 0x153445147d38fa2)) (q (w 0x2e123e9c7d30ab2 0xb644fa48a380aa 0x10542b683f497df 0x14e41fa4c07883a) (w 0x142c5f44407880e 0x20544e289a097d3 0x22c24e2c7fb109a 0x2542604c8a50b22))))))))) (q (q (q (q (q (q (q (q (w 0x3943cb49519186 0x303619389c89817 0x2b8a607c5cb05fd 0xc845ee4c11926a) (w 0x305630588529827 0x2062342c6850269 0xf545cc4c17831a 0x1e5260cc55903f2)) (q (w 0x4d260dc88701ca 0xe245e94c1d8322 0x265a599c3591666 0xb645e9cbd503f6) (w 0x7dc4cb8ae2983f 0x308e46889a29843 0xb8e171810b0605 0x309615e81ef0509))) (q (q (w 0x27aa4a7c94f0d11 0x256628583e712b2 0x179a613c1f70499 0x2a0624983cd1502) (w 0xc12614c29b0499 0x18c430c4305844a 0x7bc1784c2b80b2 0x30be08d8310985b)) (q (w 0xed618f81c30769 0x11b2618c6170605 0x4444ee4c3387ce 0x30de30e86b2986b) (w 0x275a61cc48508b1 0xc945744c3b879a 0x21bc4e388a495d3 0x1002455c8ab1126)))) (q (q (q (w 0x156428f4c3d87ca 0x220c0c68890987f 0x6344354c4190d2 0x1a24312824c9887) (w 0x15b43e34c45843a 0x2fc1354c478ade 0x12544354c498172 0x31363468ab49897)) (q (w 0x270a015c02b07c1 0x136c3d849c38812 0x13cc3014c4f89ae 0x5ec260818298a3) (w 0x234e46982e88983 0x1eea5cfcb9f08f5 0x208252dca3b14b6 0x11ea629c84b0642))) (q (q (w 0x16446104c5589e6 0x13b45af898c98af 0x30ee24a8c3a96bf 0x316645084e10f71) (w 0x253262dc8ff1875 0x251461d4a25944a 0x15e43ec4c5d93d6 0x6344454c5f90e6)) (q (w 0x15b45014c61914e 0x31962e8889e98c7 0x319e023804b08fd 0x310e44c8c430f9d) (w 0x26925b6c4a116d9 0x176442649a58942 0x31ae461852098d3 0x2852636c39118a1))))) (q (q (q (q (w 0x15544364c6f899a 0x109c1fe4c718ac2 0x31d62ed889e98e7 0xc3263bc8d10a45) (w 0xdb451f4c79863a 0x31ee2ec8890947f 0x267e29e899f0a71 0x2232361c4970d85)) (q (w 0x14d44f44c7d8bb6 0x15e41f94535981a 0xc8c09449e98ade 0x30360e0814c8253) (w 0x303263fc0690139 0x1740a64c0d80d2 0x84403f803880bb 0x2ee451a8a4880ff))) (q (q (w 0xb444c487109773 0xc8c5dc4989950a 0x3d407787109773 0x320e0e081431903) (w 0x51c0a681211531 0x84410387109533 0x321e27985fe990b 0x2262644c4390809)) (q (w 0x17544424c8b8ba6 0x1c4411d830c991b 0xe440918a60991f 0x166c03c82889923) (w 0x166e38385c080f3 0x1c1e44484b11139 0x1d42649c4f308f9 0x2b6c44e4c95846e)))) (q (q (q (w 0x326621c83fc992f 0xe4418f830b1449 0x1fcc1b487b69937 0x13de27b8602993b) (w 0x1006200899b00ad 0x266e1c889b91771 0x836102820d0e21 0x1c1264fc4db02fd)) (q (w 0x251a650c0ef01ea 0x1c424a3c1f7079a 0x1ba651c0f101f6 0x66c0a180298052) (w 0x3e4650406f8126 0x10c51487628337 0x14ac41b4ca1807e 0x31fe0228c7e994b))) (q (q (w 0x11ce01f804308e5 0xc340f0c2ad03c1 0x232c49c42ad869a 0x25c41894939917e) (w 0x7040a1430b8616 0x8cc13141c180ce 0x329e5ea87f492e3 0x98c16482d10139)) (q (w 0x10a430742038406 0x51c05a893e8853 0x2d8a307c1230292 0x78a5b1c50b0a8e) (w 0x285c2974ca984de 0x171c2e188d2942f 0x32ae07e871091a7 0x2592656c0450291)))))) (q (q (q (q (q (w 0x102611b856b0812 0xbc24b2c64b0e3d 0xf344a84caf83f6 0xf5402c495193aa) (w 0xf343f24cb18c62 0xf542904cb38fde 0x327e0af8c9e996b 0xf8261bcc3707d5)) (q (w 0x3ac46643e18062 0x32d60fc8cb4996f 0x32e649780370831 0x2dea65dc2251519) (w 0x154429788f907ca 0x2e6c1fe4b7b844a 0x327a5cdc557079a 0x13461e4c9f86c2))) (q (q (w 0x2d2a61ec2690a76 0x3b431c4b4b81b2 0x3b41ea896d197b 0x8ae0eb822a92db) (w 0x1c3a4f9c54313e5 0x1abc1f54cbf8a16 0x25244ff4cc19452 0x3643698b4a9293)) (q (w 0x109c21685248da7 0x10b635483d8884f 0x2172354c56f15d1 0x2ba61e383c10a46) (w 0xffc202854f07d9 0xffe58a8a0087db 0x153e5148651026d 0x2b6258ac2e11075)))) (q (q (q (w 0x1f52661c50b0a8e 0x1bfc297420d841a 0x1bfe24383e71452 0x2e52662c59113d5) (w 0x121c6194b958a8a 0xf1c2944c33888a 0xf4c22c43c38786 0x12dc5194cc78996)) (q (w 0x3326033814c9467 0x229a517ca2f08bd 0x285c1274ccb8636 0x285e021803d0082) (w 0x1472666c055049d 0x278a667c3c1078e 0x334e0668cd1890e 0x278a66ac2d91569))) (q (q (w 0x278e24388cd11fe 0x28a21ffc5c507fd 0xb7c1754cd78212 0x117a06cc0d919b3) (w 0x19c1314cdb8b92 0x2f460e68bd099bb 0x28ca58fc365163d 0x101c1f84a33839e)) (q (w 0x26fe2a989be880f 0x1fa503c4a9140d 0x34101407f80be 0x32ee2a38cba8407) (w 0x2562369c2df0da5 0x12ac29a49598a8a 0x1be0d1806e8a6b 0x2b723c2c3c70f09))))) (q (q (q (q (w 0x15c45034add8a8e 0x2a062ad8a80940f 0x28ba120c4450481 0x1052517c3d30b26) (w 0x12841f94cdf98fe 0x338e2508a5c99c3 0x1472672c2370629 0x24d456c4ce78b3a)) (q (w 0x17607e805c95b3 0x42674c0eb13c5 0x3cc6554ceb806e 0x33b606e8a949957) (w 0x27d2294c5110a51 0x7dc4d14cef85c2 0x111462d8afa99e3 0x2b5e56b841898b7))) (q (q (w 0x1c42679c1f705e1 0x172c2914cf5845e 0x8a411389fc99ef 0x31aa113c2ff0602) (w 0x143894c6b8b96 0x3ac1784cf98016 0x14840f4851c99f7 0x175c45241e98f0a)) (q (w 0x130c3014cfd8bc2 0x34062b187d899ff 0x33f2681ccff069d 0x2e0443b4cfd8ab2) (w 0x2fac37b4d058866 0x2fae2a38b6303e6 0x341e34186d71511 0x1a12620cc410f99)))) (q (q (q (w 0x335424586858222 0x174c4044d0981ca 0x280e2bc8a029a17 0x34366688aa51865) (w 0x2ed20c4c1891839 0x280c3544c1d864a 0x19445734d0f864a 0x194624584691942)) (q (w 0x92a688c4351a09 0x201a689c55903e6 0x17444494d158bba 0xac615885b29a2f) (w 0x2aba68cc33f061d 0x332c4384aaf85b2 0xc9450185d3115a 0x2b6c44f48ad9a1e))) (q (q (w 0x2262501c3790c16 0xde464b4ccb8bb2 0x346e48989bc992f 0x183464b4d1d83f6) (w 0x2ac65588682992f 0x347e30184f3111d 0x280e64b85d11405 0x22d42e8860d1165)) (q (w 0x280e5018c978c16 0x156c2f388c317f1 0x348616d8a149187 0x13943738b210dc5) (w 0x32840c7858303b6 0x232c35d8345068e 0x1a5421a83c70d36 0xc042db8bed0d22))))))) (q (q (q (q (q (q (w 0x1114234811105c2 0xc320c7c5f10916 0x1bdc29241db8732 0x203461a8824878f) (w 0x160e2718c3289cb 0x224a2dbc4f50c05 0xb6c40944e589ca 0x7ec4f346e385b2)) (q (w 0x1fb443588990dcf 0xffe2f983fe9027 0x32862418ce108f9 0x25064a080b504d5) (w 0x11e2670c60d12c1 0x24142f3447981be 0x175c2ee8ce0920b 0x348e553880c99c3))) (q (q (w 0x349641285d1104d 0x1f544f281e51879 0x14c40c683cd0aae 0x8742ec85ff114a) (w 0x22c419d886f090a 0x338c241847d0e4a 0x238c4678a191942 0x1a2408488d70d72)) (q (w 0x33544ee86830d16 0x348c072812d1a4a 0x2bfc458433b89da 0x2b262e88ac89433) (w 0x31843eb4a199432 0x2bfe45888711a1e 0x2cec0f681ff0a35 0x1a2447188cf13ca)))) (q (q (q (w 0xf342ab8afb0d16 0x217c437883b092a 0x17441cc876f10fa 0x2d7c4d28aff131a) (w 0x112c1d284ed0676 0x338469180e51406 0xcee3058a190a2a 0x146e44f85d11139)) (q (w 0xcee306860b0676 0x26066918aa71301 0x174444a49a58c16 0xb9c69284e5186a) (w 0xe9c162805a89cb 0xffc31a81af0276 0x267231aca03165a 0x4340a98aff962e))) (q (q (w 0xd1c287850d118e 0x1a8c30d86350e1e 0x1a6436b865711c6 0x1a0c34588c512da) (w 0x27c57d82db18b6 0x2b6c1cc8a351076 0x26942728a1901ca 0x21f43b8876f1406)) (q (w 0x122c222860b10be 0x182c28d833b1126 0x4c40d78afe8c6b 0x1a8c1288af7074e) (w 0x1b5c4718625119e 0x1a0c3458689118a 0xb142ac81f719e6 0x286407288ad0fae))))) (q (q (q (q (w 0x111450189a509ca 0x18d42e888950916 0x182c28d860b0676 0x149c2d941318c1a) (w 0x174460a88b4835f 0x4c609883a51166 0xf342f382230e35 0x4c219dc4970ab6)) (q (w 0x82401c41318c1a 0x237c4fa405f80be 0x13d45c844e58bce 0x5ee0af817a89eb) (w 0x233228dc1ff175d 0x182c44545b38d0a 0x25842ea81310c6b 0x22b62ea87e88d0b))) (q (q (w 0x222246fc5d51115 0x27fa501c1310bb6 0x280c3424aff83f6 0x2222342c6850ba2) (w 0x308c5ea4a038bc6 0x17543d64b1783f6 0x2e462e887d696bf 0x261a5d7c0dd1199)) (q (w 0x1cc0b94987893a 0x4c432d4173898e 0x30f60fb82509847 0x1c9a62dc3170619) (w 0x9fc0f14ca18326 0x9fe0238cac83c7 0x1c016812b17a1 0x28b651685e6805b)))) (q (q (q (w 0x26f2101c22f0405 0x344a656c55b0932 0x25146684ce18582 0x338e303884e928b) (w 0x33ce2ed88510baa 0x2992687c5610bcd 0x4c43cd4a658932 0x9e41c34d13911a)) (q (w 0x23ca1c3c35d174e 0x16ac2944d2385b6 0x34960a986148a53 0x1802654c21d1951) (w 0x1b22158c34d0562 0xaec48546c98d56 0x2c741824d27858e 0x191c34b8302963b))) (q (q (w 0x33362a98ccc8c8f 0x30c2555c0e31555 0x179a618c2e11652 0x23b44fd4d298aba) (w 0x17c43874d2b8aba 0x34be2d485c09a5b 0x143c1778b4b15a5 0x1a3447184c90a1a)) (q (w 0x1bdc37a8b610e1e 0xf344f384870dda 0x191a569c4450b22 0x92a323c50b044a) (w 0xb1c1274d3183de 0x8ae122822a9a67 0x1684144842b0a49 0x10ae4688baa848b)))))) (q (q (q (q (q (w 0x33b268ec5551a39 0x13545474d358222 0xe4c256877111de 0x182c4274d378baa) (w 0x175469dc8b11a73 0x2b6c2ed8d371a7b 0x34de16c8c2095b7 0x2a3a69fc4910bcd)) (q (w 0x23645f04d4191de 0x167c32c47318e62 0xedc0e683888cb3 0x19645b148d9877e) (w 0xe4408d8a608cb3 0x47608e847e97c3 0xb0417789250511 0x19bc115492583de))) (q (q (w 0x29447d808f07ce 0x6241518b010032 0x28a41768137026a 0x1a343158bef0606) (w 0x1b2c36a88d70dae 0x23e08880e505b2 0x2c06531895b1135 0x22826a1c10d1981)) (q (w 0x26ce23d89b309e6 0x9a6036857104d1 0x336206cc0d9118d 0xde439340d181a2) (w 0x24d439589cc99b3 0x11b40868c36939b 0x155c28e4c3788de 0xe1c0c04d458b22)))) (q (q (q (w 0x7045dc4d4786ba 0x2ee20e0c3230236 0x3376191822f19ba 0x226e4578a371135) (w 0x3ec457c3e30829 0xee41c789369a93 0x9cc0ee4d4b877e 0x2f920eec50f043e)) (q (w 0x2aca5f2c093016e 0x6b45fa4945928a 0x2af60a98abc97eb 0xa5a0f8c2c103e1) (w 0x2e9c1c3827902ea 0xa5e0308bac82eb 0xe1e1ac83850769 0xed616d81fb1959))) (q (q (w 0x13da5d2c36d1749 0xcc446c44f792ee 0xe244c1898a975b 0xb4c1c4498b86d2) (w 0x28c26a6c3bf0772 0x8e41864a318952 0x118c232814c8473 0x7ec2ca8a7c88c7)) (q (w 0x250c47b446591e6 0x28c603681231462 0x24e253ec04d04c5 0x282c47a4939899a) (w 0xe226a7c59f0c46 0xd6c46c83b905aa 0x7ec4a24d518662 0x35562498a7a9aa7))))) (q (q (q (q (w 0x1dd23bcc3910ef1 0xc9c1884d578c12 0x1240238d570ee2 0x175448c4d578e9a) (w 0x355c67c81311ab3 0x340488099012e 0x355c30487709aaf 0x1de418a4d578eea)) (q (w 0x1d543a68049008e 0x183438647799aae 0xc543b883911aaf 0x11c00586e50ba2) (w 0x1d34024800d000a 0x38431c474d8ef2 0x18e602a8a8281c3 0x130234fc69f0775))) (q (q (w 0x181c3ba836d010e 0x2c6ab8091000a 0xcf23bcc00d000a 0x1afc20883bf04ce) (w 0x177422182910526 0x12402280470bf6 0x17943a682f90122 0x5fc26185050982)) (q (w 0x1de4306875506d2 0xa4630387748093 0x72c6ab40498092 0x104600680050016) (w 0x40a35fc1ef1379 0x12b425b87750bba 0x140c28284430c0e 0x104402486e509d2)))) (q (q (q (w 0x24400680050016 0x14005871709b2 0x319c3b24049801a 0x32da081c4850912) (w 0x179c208c7230d1a 0x1db42aa81030ecb 0x1d242ed85d90e0a 0x124375874d0bba)) (q (w 0x126002800b001a 0xb6447981fb129d 0x1dd61aa89308207 0x27b2024c0490521) (w 0x1243b8804b008e 0x1de61c586008523 0x52c13f81c50209 0x4c439d83370bae))) (q (q (w 0x1243b88045008e 0x3400580050e0a 0x1d2450686ea84ff 0x33407280df03ca) (w 0x226c3b6831b1786 0x33e43ac856f0aea 0xccc4878ba916fa 0x114023827f0eaa)) (q (w 0x1c1402487710e9a 0x9fe006800b000a 0x1bae02485d70ee1 0x15ea1f9c52707e5) (w 0x149c2be457b8a4e 0xfd629383f48afb 0x226a29bc5371135 0x14e444d453b8a76)))))))) (q (q (q (q (q (q (q (w 0x14f629e889a8a73 0x226a2b6c56d1135 0x15bc44d45718ae2 0x15ae2b5889a8adf) (w 0x15fa298c5311135 0x8dc44d457f8a4e 0x16c62d8889a846f 0x226a299c5331135)) (q (w 0x8ec44d43ef87de 0x8c6118889a8477 0x226a11ac2351135 0x256c44d423d847a) (w 0x1d264e3889a8e77 0x226a3aaca271135 0x2b3c44d45698ad2 0x1db657a889a8eb3))) (q (q (w 0x226a498cb4f1135 0x8fc44d494f935e 0x256e5c9889a847f 0x226a083c527020d) (w 0x2eec44d42b38566 0x271e5ed889a935f 0x226a3e9c5270fa5 0x270c44d46a98d52)) (q (w 0x27b652e889a9387 0x226a0f0c52703c1 0x267c44d4a0d988e 0x4a6094889a933f) (w 0x226a503ca071135 0x323c44d45358a6a 0x29765b6889a944f 0x226a48fc91f1135)))) (q (q (q (w 0x318c44d4907920e 0x2b3e64a889a9507 0xab2204c4091135 0x2f7c44d42ad8a4e) (w 0x2d3e672889a95eb 0xac2134c2691135 0x149c51b42b18a4e 0x1dc602487708a4f)) (q (w 0x140426b860b0e29 0x24422186e509d2 0x2c002870d07ee 0x149c372489b801a) (w 0x28de00680050016 0x28dc2b685d5125d 0x11444d86c50ba6 0x3400587710096))) (q (q (w 0x8942b6489b800a 0x7dc48c892f158a 0x1c2c56d86e90222 0xa442eb85d30dfa) (w 0x26404b80910096 0x1c4c36e874d0092 0x11c022889b121e 0x3400580050ee2)) (q (w 0x14006800b0dca 0x1c2c0c68d588093 0x25c04886e90bae 0x1b7402486c50132) (w 0x11444d890f0e26 0x2c0028771008e 0x1163b885d3001a 0x319c37e85d504fd))))) (q (q (q (q (w 0x1dc400680050016 0x174c3744045808a 0x1bac385808f1876 0x12143a6875d0076) (w 0x1b1425186fd088a 0x25c2578919096a 0x12e438980910132 0x340058005008a)) (q (w 0x1400687170ee2 0x173438e40058016 0x28042fc400b8b8e 0x2314471872f001b) (w 0x3ac00582ef0d16 0x14008403b899a 0x1165cf847e8023 0x2c3a023c49f08f5))) (q (q (w 0x125c2f3404987d2 0x263451989768097 0x2a02048c00509da 0x12344e9409783e6) (w 0x9fe67f83508133 0xe2204ec0050139 0x144bc4291800a 0xe2600288f086a3)) (q (w 0x67223fc00511dd 0x1435e419d800a 0x1af60028a48893f 0x293a36ec00512ed) (w 0x1451a46eb800a 0x1c760028a968e27 0x1bca39bc0050e6d 0x140b146f3800a)))) (q (q (q (w 0x1d360028aec82c7 0x2a3a3aec005129d 0x145634771800a 0x23be0028aee9137) (w 0x2e1a478c005174d 0x145d0490f800a 0x49600281249233 0x65a3a8c0050ea1)) (q (w 0x145e44197800a 0x24de0028936929f 0x28924bbc0051665 0x1454c4979800a) (w 0x23de00288f69403 0x2502512c005159d 0x1446c4941800a 0x28ce0028cea91b3))) (q (q (w 0x351a51ac0051a81 0x140ba4a37800a 0x13de00284f682eb 0x262a524c0051759) (w 0x1412d498b800a 0x293e0028d4c84b7 0x3542518c0051461 0x1451f4a8f800a)) (q (w 0x160028d4a947f 0x1bca54bc2d51455 0x6ee52788d90376 0xa7c61380530c3d) (w 0xfa437c86250d66 0x44408786830d12 0x2b144a98ae5149a 0x89428582d901ca)))))) (q (q (q (q (q (w 0xa740538c2a853f 0x29640c889c1184e 0x29e11282d90606 0xa9c0cc80bb0139) (w 0x1be420b41998772 0x2f144f5429d8dae 0x4da20bc3e71452 0x3b43c2410d821a)) (q (w 0x8d404e46b39696 0x67c16781a504ca 0x129c39d847b0666 0x21ac49887cf0fda) (w 0x7dc0fd853f0a82 0x148c28e8d4503ca 0x1e4a0cfc88f0b22 0x2abc41042659376))) (q (q (w 0x129c44784451482 0x212c45085ed090a 0x18f400e48d98262 0x133422986c700a6) (w 0x2d242e48a13048a 0xb046a789250a4a 0x1f3c16c8559187e 0x19fc46c833318a6)) (q (w 0x235c36b88e30c4a 0x212c341868b0d12 0x394098856d04ca 0x145442d88791026) (w 0x2f540fd82830b22 0xb04128401d8f26 0x9963448625048b 0x27214fc559053d)))) (q (q (q (w 0x8dc134463d823e 0xc8c48f48d98646 0x1fb42ca88129483 0x42439348139132) (w 0xb046984a9986f2 0x1ec44be8c9e955f 0x20844a980cd01d6 0x2b1e1d2835b1936)) (q (w 0x1a3456389a31069 0x2b3e36e8602958f 0x26dc279893108f5 0x1bdc26d85fb0b0a) (w 0x295c2448493090a 0x221456387230bce 0x22643c9836d0ac6 0x16f465d44f38bb2))) (q (q (w 0x42458045bd9382 0x314424283790e4e 0x235c52b87010b7a 0x254c34486250d06) (w 0x1c8c2f387b101d6 0x332c2b18885158e 0x32443c9882109e6 0x2b1c39185e714ae)) (q (w 0x1e4c442889f1142 0x13ce632889d0ac6 0x13cc2dec1f71995 0xf5405344f3913e) (w 0x295c5188a629263 0x29b41de49b78662 0x29261ad8a489383 0x11bc27189a91141))))) (q (q (q (q (w 0x111417786830dae 0x4fc131888f03ca 0x250c11981090246 0xef252bc33111ee) (w 0x22744db8a5714ce 0x2e943d8888501d6 0x292441a82db0662 0x14fc0f289bc936f)) (q (w 0x52c1358263090a 0xe4c36e88f700ce 0x2a5417f8109043a 0x180252bc33106f2) (w 0x21ac03685771326 0x26bc5ea89d51132 0x286c1de87ed11ee 0x233c38d88a114ae))) (q (q (w 0x1a0c34488bf11ae 0xb6c4db8821196e 0x29243d8883501d6 0x22741988885174a) (w 0x26de1ca85b69327 0x264e4c989371142 0x1f3a4eac1af1299 0x227c3c984f31326)) (q (w 0xa940cb44f398ca 0xd3410d800516ca 0x20d40cbc35b070a 0x8da10dc31d05b6) (w 0x26a40d2831313aa 0xc7449b838f1142 0x152411b8312834b 0x1c6c09a804b0212)))) (q (q (q (w 0x2ad434588bf0cae 0x125c07283bd0352 0xb340d242a5863a 0x86c4508391054a) (w 0x22742798885113e 0x2ac468f41a598ca 0x86e16c80e5119a 0x155443587491131)) (q (w 0x12c10e85610a92 0x223c46b871b05fe 0x335461a8683117e 0xb64450821b06f2) (w 0x13cc44281a51042 0xd3a0d2cc65113a 0x16f444f421b8522 0x12c41c81a50f9e))) (q (q (w 0x13cc44280e50ac6 0x6943e78c65113a 0x2274306884a834b 0xd3a0d2c1a518ca) (w 0x31d40d2416382c6 0xa9647b814a834b 0x23dc05680b91455 0x1d441c68a6d12ea)) (q (w 0x2b6198822f139e 0x2720cbc31d032d 0x179a279c6dd0b6e 0xfbc08e45bd9242) (w 0x24860f98ab2823b 0x69644f81a51a29 0x1ec20cec19d0c05 0x17e430584cd12fa))))))) (q (q (q (q (q (q (w 0x1b3422f489f834a 0x1bd437888e30e5e 0x1b361e6855f0a4a 0x22724c9c62305dd) (w 0x6942e98a2b8c0e 0x17b4601853a94af 0x299e30381a494c7 0x25dc56985f11069)) (q (w 0x223c43587b10aae 0x121425584bb0076 0x69443c885b0ece 0x15bc2ea88850bda) (w 0x6942cc884b05b2 0x173c22785f88957 0x1ec44bb88350be2 0x17545e0888501d6))) (q (q (w 0x1bc4467868d0e5e 0x12ac2858ba30dee 0x6942cc884b05b2 0x1fb42e9889903f6) (w 0x12ae0d2860b066e 0x2214531856d1025 0x8745e585d5066a 0x1fb444c8b6319c2)) (q (w 0x189446785d3034a 0x12ac3e78a390d12 0x12ae0d28a2b0fda 0x1a24467801d1919) (w 0x174c44c88f3003b 0x1fb42558a67113a 0x31ba255c2d9034a 0x70c1de45cf81d6)))) (q (q (q (w 0x740d2485b8662 0x17544dd8884803b 0x295c44c81fb003a 0x1fb4533889d0f26) (w 0x2d4c1ac87b0803b 0x348c44f8927106a 0x1bdc378868d0e5e 0x2f2c2ea88851026)) (q (w 0xfdc2ab88d31142 0x166400e84ab1042 0x1fb40fd8515034a 0xb0410e8bea9027) (w 0xe443e7856d061a 0x22845e5896f12ae 0x204c4358327034a 0x1fb400e84ab1042))) (q (q (w 0x12ae2fb8458803b 0x227200ec01d1915 0x7600e85f794ce 0xc645e88a6d061d) (w 0x201c2eb8a2a8633 0x17da00ec1a5003a 0x73436e45f78bae 0x204e0e68cc88fdb)) (q (w 0x10fa44fc2e11a59 0x108e21183d70d92 0x173a21fc60b0349 0x2ee2364c88f088a) (w 0x46c4bf4a2b80ce 0x2ac62c88c8a94c7 0x2274199894f1141 0x741b482cf14ce))))) (q (q (q (q (w 0x22824a7c43f1096 0x227419983b70716 0x741ab82cf14ce 0x2372563c43f1096) (w 0x1b2246ec2cf06c6 0x17b44428485094e 0x1ec40d285790baa 0x10fc4258333129e)) (q (w 0x22742eb880705b6 0x1b26563883514ce 0xf3423088ff11c1 0x175444284cd01d6) (w 0x20d44a787b1034a 0x22642eb8807158e 0x21ac533889d0ba6 0x23444704ad38d92))) (q (q (w 0x3ac1e68487033e 0x17542b788850a16 0x21ac56984850bda 0x174c40388990d92) (w 0x299c44e85d70666 0x253c3d88ac7106a 0x67e0d2843f1096 0xf3422f85c91a89)) (q (w 0x8cc4e88942887f 0x19c4e046c991ee 0xb44164809c929f 0x299e53683b693a3) (w 0x251a4c9ca0b1325 0x3c0224947888a 0x2522022c3ef047e 0x142c0fb8553079a)))) (q (q (q (w 0x151c4988948847f 0x235c0fb850b047e 0x2dd434486250d06 0x2d7419a8350847f) (w 0x74141884b12fa 0xcd45aa45478f62 0x212c4be854716ba 0x151e3d8801d0506)) (q (w 0x23143978ab10bf1 0x151c26680eb11c2 0x17dc40385f1110a 0x694303889d0c16) (w 0x17c455889268a8f 0x23143978607113a 0x6942a3879315f6 0x212e44285f7100e))) (q (q (w 0x223c4d5844515a1 0x67c3e788790ece 0x151c3c980e515f6 0x20842fb8807110a) (w 0x7442587b1121e 0x694303889d1796 0x2eac1e487588ecf 0x16442ac81f71342)) (q (w 0x1d9c52b88991886 0x2bec3448625119e 0x181c44e85470f26 0x1f3c0d285f7100e) (w 0x151e4508885033e 0x151c41a828f14f1 0xa2c39b428f803a 0xd5c0ba817a8517)))))) (q (q (q (q (q (w 0x74019828b010a 0x9ec0ad8717051e 0x228400e83570716 0x29120bac547106a) (w 0xd5c0db88f10de6 0xd5c39b829482f7 0x5ec1468a548517 0x1c5c04281750516)) (q (w 0xd5c1c5827b02b6 0x151c41a801d1142 0x214324898a810b 0x151c41a801d02ea) (w 0xb644d585ce810b 0x1ec41d28c53066a 0x223c22281a5010a 0x158c486415b910a))) (q (q (w 0x13dc447815b113a 0x22840cf87cf149e 0x151c41a801d06ae 0x221407581a5099a) (w 0x1dd20adc0850f62 0x151c41a88a102c2 0x56a0b0c01d0de6 0xb4c0b08807033a)) (q (w 0x7413c88a10716 0x28420adc547106a 0x21ac62580550016 0xa642c285a507ba) (w 0x67c3e785f50072 0x151c41a84cd06ae 0x3ac0d2815b003a 0x58604287b1110a)))) (q (q (q (w 0x22642c885590c45 0x5840f282131376 0x258c0ea80b5015e 0x6a447b87930202) (w 0xe2c0cf87cf14aa 0x9e444284cd1142 0x56c2a38835003a 0x69404287b1100e)) (q (w 0x21467f8774810b 0x151c41a88a10716 0xe2c00e835704fe 0x58c2a388351142) (w 0x741ab838b04f6 0x2f2c2a388351142 0xc9c0a6401d834a 0x2be2ea889c810b))) (q (q (w 0x2ba05ac3e50a75 0x760d2801d0c0e 0x274a057c3570375 0x13744c341018932) (w 0x74293888082b7 0x58e5d4801c82c3 0x720bac33512ad 0x2fcc00e417b8972)) (q (w 0x67e0bd85ec833b 0x6ee0b081a58ade 0x21dc6888aa519a1 0x7425a84a310ca) (w 0x12142ea887501ca 0x1e342e9887b0bda 0x6ee0b0856f0376 0xccc3c686851089))))) (q (q (q (q (w 0x6ee2f281bb066e 0x17020eac5d110fd 0x21ea109c6890cce 0x182c43f427b8ba6) (w 0x9fe19a88450ba2 0xbc41fe84550bf1 0x1bc434686b90e5e 0x279c1e686f70dea)) (q (w 0x234c00e8a8310ca 0x7dc0b084330862 0x16440dd87c90ab2 0xa36299830c8517) (w 0x21ec2ea828b10e9 0x7560ea827f0ba6 0x63413fc5d510e9 0x7543c6856d10ca))) (q (q (w 0x1f240b085d310f6 0x12d400e428b8376 0x21d40c68865051f 0x21ec14585ed0baa) (w 0x1e340dd87c90ba6 0x129c022428b83aa 0x27ec43d40458ada 0x2e0436f85d30d1a)) (q (w 0x39402288770916 0x10d421985d510ea 0x1e340dd87c902c2 0xf6a25ac81b03aa) (w 0x63413d43db8d5a 0x12d443285d510ea 0x1f240ea878d0642 0x9fa0ddc28b0376)))) (q (q (q (w 0x1e340dd88450262 0x25942f341bb83aa 0x159c24c80550806 0x11f4276888083ab) (w 0x2d0c393427b8246 0x2204276847d0212 0x7443b827b1036 0x1c8453d8485091a)) (q (w 0x1e3435a86b911ae 0x10cc0dd887d03aa 0x7440ad427b8862 0x1834303884510fe) (w 0x6ec43e888110ee 0x124c00e887502b7 0x21f40ea878d091a 0x9fe21884330376))) (q (q (w 0xa2e0dd89bd10f9 0xa2c0fb81e707b5 0x56c23685cd0892 0x10d4219844b003a) (w 0x1b5c42a841f0eb6 0x6ec43e85e70e32 0x48c393881a82b7 0x26341bc89290212)) (q (w 0x21d4688801d1102 0x1c6446b86d702b6 0x100c2f383fd00a2 0x7543c6827b04fe) (w 0x21f421984310ace 0x183443e40518376 0x181c43f415b8376 0x6ec43e85db03ab)))))))))) (q (q (q (q (q (q (w 0x220452f882e84f7 0x1b5c3468d0511c2 0x39402587190e46 0x21142b0801d086a) (w 0x9ec43a849302b6 0x21f213fc1bb10fa 0x21ea145c1bb0c0e 0x21fa1edc5950bb2)) (q (w 0x2b8220fc28b0bb2 0x107c43d86e7079a 0x21fc4c287e707b6 0x124c13f878d0516) (w 0x56c422827b10ea 0x1443e4801d0ac2 0x6ec43e84330862 0x131c0668aea80a3))) (q (q (w 0x24451a814d10ee 0x10cc19884b700da 0x176c43a8881086a 0x2974682415b88fe) (w 0x1e3402587190dae 0x10d44d7855502b6 0x22040dd887d02c2 0x14443285db10ea)) (q (w 0x9ee1f789b282b7 0x4c43c684b702c2 0x21942ed8875108a 0x1834422427f80a2) (w 0x21ec0dd887d02b6 0x21dc048827e82b7 0x56c24b84890f1a 0x21f444085db10ea)))) (q (q (q (w 0x24602888650376 0x720adc3ef0a75 0x72048c5d90122 0x176c43a427f89ae) (w 0x12145168d108517 0x11fc26b87711646 0x1f242b18881135e 0x219400e828b0122)) (q (w 0x5840dd887d00a2 0x246256801c80a3 0x720b0c1cb0039 0x128c00e41cb895e) (w 0xf6e258801c8517 0x7220fc4e10039 0x71400e41c98392 0x10c626f801c838b))) (q (q (w 0x72219c4ed0039 0x13ac00e443589d2 0x128e278801c88ff 0x72256c4ef0039) (w 0x110400e44af89f2 0x12c627e801c8883 0x7225ac4ff0039 0x12dc00e44b989f6)) (q (w 0x1286250801c896f 0x72252c4a50039 0x74400e449d893a 0x135626a801c83a3) (w 0x7226bc4d90039 0x6fc00e44d989ce 0x6e60dc801c837f 0x720e9c1d30039))))) (q (q (q (q (w 0x142400e41cf839e 0x137e280801c89bb 0x72270c5030039 0x141c00e44e78a0a) (w 0x1618e8004803b 0x2a5a274c31f1461 0x12a408e41cd839a 0x12a61988812823b)) (q (w 0x1b9a275c3211515 0xcc436444ed8b2a 0x13c62ca8d1c89df 0x18e20eec1eb03b9) (w 0x7bc6a744f78aa6 0xffe2f883fe89f3 0x13ee25b81d109b9 0x14602885dd1001))) (q (q (w 0x211430685d110f9 0x17245c6405180a2 0x175c40044fd9736 0x140615b81ae89ff) (w 0x137e27080bd09bd 0x7520ddc1bb09fd 0x1460dd887d00a2 0x6ee22081d30039)) (q (w 0x52c1de8121126d 0x486250806d03a2 0x18120eac1bf0139 0x4c43f044ff835e) (w 0x27dc18845038efe 0x4dc09d81090156 0x2ae33c862b00a6 0xee41df838f0de5)))) (q (q (q (w 0x141622084148277 0xb040f786751859 0x142604d8aa08a0f 0xbba293cab50ef5) (w 0x179a2a3c0e50cea 0x302c44445538926 0x3944aa804a8b9f 0x18e602888d48bef)) (q (w 0x27f2324c05111f5 0x144502467580a2 0xe0e02883828d5b 0x1b0230cc0510c31) (w 0x14456846c180a2 0x190602886408d93 0x187a322c0510c89 0x144363461f80a2))) (q (q (w 0x1976028865c8d8f 0x1082308c0510c21 0x144578442180a2 0x1c5e0288b068dcf) (w 0x1d0a268c05109a1 0x144485473780a2 0x1d6e0288aac8e87 0x168a3b3c0511615)) (q (w 0x14459645a380a2 0x189e02886268ee3 0x55230bc0510c2d 0x1441e5415580a2) (w 0x1e360288bd88797 0x6c2120c0510481 0x1443c241b180a2 0x89e02882268f0b)))))) (q (q (q (w 0x163a3c9c051118d 0x1440f4458f80a2 0xffe02883fe83d3 0x30c2269c05109a5) (w 0x14469347b180a2 0x1f3e0288b028f93 0x362047c051011d 0x14414f40d980a2)) (q (w 0x29e02880a6853f 0x8fa359c0510d65 0x121c22d405180a2 0x2943b3423f888a) (w 0x3424480837f0ecf 0x1a0c46b8b2913ea 0x18623f3c2db05d6 0x175c44448018c2a))) (q (w 0xf5c35586c0900f 0x141e06e85069027 0x11e1f784d9008d 0x52c0348a6d13bd) (w 0x206e091831f03a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421964425521693604898524719820097372340228),(2,869298094457823392),(5,37782916774056632907096084),(6,940937193163728710173769506836),(8,10872832132),(14,122060287901856),(18,129659803073003585993244677),(19,8560118005452541960325),(20,900812295524974729),(21,125357748953225),(22,4340913555048982131126227610738821),(29,37782916756040582982565917),(34,75263565276285953167786086),(35,118211795820646),(36,886463599420017554482549538851),(37,1693419987324805145),(40,255046176605927825665819869190),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,65289853400915678338359429),(47,59243748495756043683463301),(50,8449545644995675234437),(55,495233748711197223085636001940),(56,900812294652502148),(60,11068393247788337758237),(62,76171514163677233965932569),(63,69218235057809073017856133),(66,75263602088697211659649160),(71,844301706370777174356961468422),(72,14564368585),(75,36573990994972750305927209),(76,1693419987257712713),(78,11678236816),(83,28319894875150207070679122471971175489453024133124),(85,8782738975627823879986247888961553),(86,8560158545545971130521),(87,869297544769151129),(90,127554489729095),(98,130869245464505973024653331),(101,117658147291287),(104,169328347652115),(108,6247244626905520860370820571119620),(109,84628054184646193965113349),(112,11363649242107861999621),(128,1693419987257597977),(129,36573991003988744445796397),(131,140202565181543),(134,84628054391807927929430024),(139,10256632915856673923090),(140,108208269163417895680335942),(142,968384431072108646),(144,64987179264703143416766617),(146,7932969247590541803664),(147,819742003801809042),(148,824251650810232934),(149,963870386419851410),(151,16711630906),(152,5704785945),(157,7121289990349184671904),(170,3501320452976240419227020895364778458119012358),(173,1044953324540182630),(176,12953329821),(177,136902688121001),(182,841883854731547916005938503693),(184,26599504347338682325344261),(185,10478746006902391676948),(186,1121523864054538393),(189,16711884953),(195,84628054148616846921859080),(196,10330573032681254363156),(198,3726625148993387438105),(199,37782141979266044318375961),(203,1139516821147672745),(204,58337681405931764204232855),(205,729669461565677652),(206,136904768495769),(207,136904768422041),(210,1121497473627660390),(215,16040444007),(216,13903864545800483934175238),(220,10805829789),(221,999917878022512785),(222,10805829785),(223,12953329823),(224,77075773269958246540673171),(226,10805813401),(228,10805813393),(229,16711885013),(230,7674714822310257369228),(231,10805780625),(232,12953329817),(233,12953329809),(234,106114550341776),(237,1148520721666203814),(238,1022569000003632902621381337123),(240,94019519832167),(241,6862972516324257071267),(244,484582861792471196922168561006293991604228),(248,10920940890739064381445),(257,55617339989819574940057736),(262,9150400302811999830056),(265,11400583292892121530416),(266,1026919682631073957),(267,1026915284316102803),(269,869298094726135952),(273,15384967403578830790681),(275,6287802012729674287392267459231748),(277,10847144907794593128457),(278,10847144912193109418018),(280,92919941062758),(282,96218610196582),(283,100616656707686),(284,855785096552505507),(285,100616522457190),(286,100617059360870),(287,12544200349122673844244),(288,3991974965117418985082538755479856008296185860),(290,10920940890739064471560),(301,9187347846801814560925),(306,11400556236655512813576),(308,60755311598653848641806438),(317,118761685852262),(318,131403183644834),(319,2072797),(325,16711885015),(326,8818593110412297166950),(327,16711885001),(328,106115691405456),(331,70126146975193350909665413),(334,1022569908321459731210048946198),(335,17115859179572330054997606062190960646),(338,65289115531160426537730184),(340,7121289990347640987785),(342,57430913249740898260287591),(343,105015105847459),(344,1148522371202113639),(345,1121496923871871078),(351,89464347776934416151093256),(369,1396146123604959251),(386,11437445230550092947478),(389,57430765657765662059315344),(396,58337423119981286930956436),(397,31133566489239492302675988),(407,833265447134036008),(413,4464566976134219472921),(424,9408708775686396182672),(439,1139514621720789020),(445,2398342472200383283220),(449,2324550989006577582086),(451,7121285486199331594393),(452,77076142272404161912217757),(459,846779546565206189),(474,36573732614440633812492313),(481,1612349146718330947),(482,1531274456747122755),(483,15938473325626191806500),(485,32040260790891270690193414),(491,11953868503918762827780),(492,11953940561512800755716),(493,14564368537),(496,125357748953229),(500,179226167279687),(501,179227241021511),(502,6653437523476615024646991385231368),(503,118210990497894),(504,14362935495),(505,13423403111),(506,14362927207),(511,841836404430021536007577632788),(512,54503702640835042062978554688285376516),(515,1071974373085733030),(516,69217755442460957411967078),(520,1697903792454279197),(523,267426182052135883570458206230),(527,16980353181),(528,222658218786882),(529,3099417835540070924292),(531,13134550210374026240036),(532,269896318663066720822047588356),(533,93393504530379916156772393),(534,14499591243684718878724),(536,14832803997),(537,17114587351),(538,2089183),(539,1648378493627318318),(543,881516071277998931781018525716),(544,14027399313),(552,107598235323379625314517013),(561,66801010733993954571919496),(562,13135468946347813937197),(568,4381456082568430915963916080717860),(569,1540282755513507847),(571,9408816876921262899383),(572,12544348967910376710169),(575,1826975),(590,14564384981),(591,131403519107230),(592,14564384969),(593,17114587295),(594,14564384921),(596,7969862727489610219665),(597,102763306907253045621047364),(598,14967038111),(599,14967087313),(600,14966988961),(602,14832836817),(603,14564270233),(604,14967054545),(608,846764701413179532),(616,3911128624576359579676),(617,4575269962972861579292),(618,1810645),(619,1810589),(620,1827031),(622,120960776274080),(623,122060556402833),(624,122060556402848),(626,299612924825390811113144598553),(627,122060556337312),(628,7933005281335363051673),(629,9408960980014241022112),(630,13134536690777708732461),(631,58337423097463289532391577),(632,544991086155046957),(633,140200685977744),(634,140202497794205),(635,89464311009554755215458329),(636,37782769240638636752740393),(637,990906280721260697),(638,17946687563786840534433244755131940932),(639,1148539963522269287),(640,16040583271),(641,864785696656367660),(642,7969898772232433442952),(643,2693463350283608498201),(644,97318323159199),(653,119989614136321549866778630),(659,93093044179071319994155036),(660,1612347497450889286),(661,837725059920863261),(664,131407277514854),(665,131407277252710),(666,9187528005630316191846),(667,130857454583910),(668,130857454321766),(669,127556637737062),(670,130855172620390),(675,210471871530302691900901326873),(679,217903744187065304816707338248),(681,1693419987324805193),(692,1144040213863538790),(693,128108473950310),(694,136904835670118),(695,136904835407974),(696,128106594902118),(701,1117020815994978407),(702,1117020815994716263),(703,1049464070926041191),(705,12618577305764924923977),(711,1837537374759305261),(717,13171470723968238485552),(721,14610105065593773359110),(727,8449514108801221181593),(728,140203772993638),(729,26599578012717786016718868),(731,17114316959),(732,7010591510957521100953),(733,32644797613786118465593414),(734,36573843362473366077866004),(743,9150539907251877355541),(756,8560118005452407636007),(763,36573843348944972861964313),(775,7969961814929762885780),(776,213862125764674),(777,14499438098204019703812),(778,14647012050793696116740),(779,163424709428498568361369796612),(780,1783450743219552262),(781,12544182333624451440660),(782,15089733908562725355524),(783,1841997538375368710),(784,36573843421020160629440532),(785,93394131737694472273362980),(786,3481897),(787,188180789725234124029280960516),(788,3514653),(789,3547417),(792,3252489),(793,3318025),(794,138552692867137),(795,14315015690164528848900),(796,3166831053069703132748883200831401373210902534),(798,824254399589310608),(799,124824616366432827151122451),(800,1765436344710070278),(801,1878068121400131634),(802,1805968741356404742),(803,302088503152099492075334344726),(804,21762362033678585266511876),(805,3481929),(806,3481959),(808,391859898503299079),(809,217903139613466025860607934472),(811,3514649),(812,37783433332437439970910249),(813,16710795316),(814,216061149020226),(815,3547421),(816,6308044813994540255788253755678740),(819,3481969),(820,3252517),(821,3186983),(826,163424709612943488351884935172),(828,3547433),(831,3481901),(832,3547437),(834,8053596185),(835,3088665),(838,3547445),(839,217894071489092187435565219848),(843,3547447),(844,3383611),(845,3416379),(847,5030515483991691649145729809907864),(848,954846687443263509),(850,107598235323386772274618404),(852,1121506270660337766),(853,3252549),(854,3800475177329927176196),(856,3252551),(857,56494238589367620699950238495420882950),(860,3514697),(861,3514711),(862,855784545856987280),(863,36573843362455771744149545),(864,217710416461890),(865,954873080286224409),(866,900808995714924616),(867,224307486228546),(868,51343216404663848929828644010869293062),(870,2535568626033715974157837093077012),(871,3449173),(873,396363501016621075),(875,3383639),(878,140200686117008),(881,102266795630643),(882,139648849559684),(883,408356786424695808316473282158346184556548),(884,1026909785281298532),(885,77076142290416910214611088),(887,11474343214599618478088),(888,3449189),(889,106114751766686),(892,3383655),(894,963859390498111574),(895,272378244514514779922241994774),(898,954852191243370580),(899,1117012014868136020),(901,810737003167514676),(902,864780198695960640),(903,1860053722890649650),(904,1116981777828708472),(905,140200551833744),(906,1134996176338190460),(907,118790096327347689904160804),(910,7121285486199130292377),(914,1396149973036736550),(915,1396149973036736534),(917,3416445),(918,8412471988114417819676),(920,32644797613785567904186404),(923,562166743030464524734323716443822037712900),(925,972895730502123622),(927,1026913082406707240),(929,32039338422149743168847878),(932,1031442525658071142),(934,9334921797192467718304),(935,13909340484717530103846),(936,7121267468501817540761),(938,1148545460073734246),(940,6004209801807637843031943939432484),(941,6287710403957583072697317876432900),(942,869295343665283174),(944,15237560102869279588402),(946,36573843362473364265803805),(947,19344510362924130330812422),(948,14647012061241271173124),(950,732932442902969873816969617444),(952,1010261835289832953430967541780),(954,1148524020402397338),(956,140203706032315),(962,3726688201035088969732),(966,462835196501346766856768260985893861662726),(969,32039338422143145293692932),(984,51508923621792879963710693824400588804),(996,32039338422151393174601734),(999,217710617993282),(1001,125355600715879),(1007,8006715690937836839061),(1011,14457078617451429223563482547464863750),(1014,1148524020670668953),(1024,163421989087109479419942584324),(1027,116560380231764),(1029,9187527986383426224180),(1033,32039633615105215064195076),(1037,7969961824276283056281),(1046,6789194545579271716903),(1048,36573843421021808689061933),(1052,207261498900500),(1053,12483231802),(1069,7121298993149453246617),(1101,9408708773487171707040),(1103,15237573608719084118071),(1105,37782658434051964116738073),(1109,74959525675627517491986504),(1110,136900741070892),(1111,564565947730748941818984988804),(1115,846844682090604492249562013718),(1116,13208337187768711438383),(1117,13208945208903181590626),(1118,7379512873936181411912),(1119,3416373),(1120,3088693),(1121,841835800705053561331783376916),(1122,3449141),(1124,299614738804488114755559039014),(1125,3416405),(1126,169328482099220),(1127,3481957),(1128,2924853),(1129,4538385488073688784932),(1131,3383607),(1132,7416415369282788204646),(1133,33249445000048514215288873),(1134,869299193835266217),(1135,138555176222804),(1136,169328750534676),(1137,3514709),(1138,37782916774040687840886804),(1139,37783433354950488090910740),(1140,1387164214124494889),(1141,12544673261168609632338),(1142,169882667515992),(1143,9187347846801814560928),(1144,106114550341789),(1145,1387164214124494893),(1146,1387137825644060713),(1147,106114550341785),(1148,886458763938104537794700689430),(1150,7896107249999589056584),(1151,2793781),(1152,3210116305033915211784),(1153,108202919607636519910039593),(1154,197370458210392),(1155,1071982616738316390),(1156,128106528039079),(1158,4464580490782332067860),(1160,12147720276),(1161,36573991008492346287743012),(1162,1026909235994984512),(1163,837758600931737658),(1164,9408960980014576574633),(1165,833258850064728128),(1166,977391630326628436),(1167,855785096552456294),(1168,13134536690777708666921),(1169,228706539602008),(1170,32642952709671524061315084),(1171,14020088513050138288157),(1173,12544177830023884120084),(1174,12544330953511867547668),(1175,574473094970082794893887996036),(1177,4706083584322330994628697533776004),(1178,3416421),(1179,106114751733918),(1180,126035128777207018860814356),(1181,8560158545546373832840),(1182,828762948092846230),(1183,828762947555868816),(1184,70124745022639900491784337),(1185,869295345141883030),(1186,30528587061584315644411924),(1187,250090487513794652300986621972),(1189,257522057164172478927826354196),(1190,140203706032311),(1191,477900472504160116484682752137),(1192,4464575992130372706340),(1193,1387138925356941332),(1196,32644797613785568709779494),(1197,1121505171148709990),(1198,11806208973589176516640),(1199,3088681),(1200,138555109081153),(1203,196266382622740),(1204,212947450041573385342862540804),(1205,103366643630143),(1206,30528623955077411402825733),(1207,136902687924377),(1208,55617340003333672759754888),(1209,869297544769233046),(1210,8560118009301034098824),(1211,869297544769118365),(1212,1148524020469530807),(1213,117108458356764),(1215,1148520721666203798),(1216,8322482228),(1217,869298094726308013),(1220,5030493195932348730587519055364216),(1223,1387141124380196884),(1224,58337459977440638203617416),(1225,309517654655852345187541221396),(1226,9150611980239077974053),(1227,196266382737444),(1228,32644797613767974376046633),(1229,1148524020133863577),(1230,12617996333166656921622),(1231,1071974370401108070),(1232,13134644787066249322537),(1233,169328750534692),(1234,8053596212),(1235,206718655995932),(1236,140202632290487),(1238,105563586240540),(1239,140200685985894),(1240,138548935073820),(1242,999917878961758361),(1243,17114341535),(1244,869299193029795985),(1245,1387155418031357977),(1246,4464580488581026824228),(1247,31133566426172603503026198),(1248,7121271975400449507472),(1249,69217792367483099657945190),(1250,4624864813620432626024280010244137),(1251,1031433177661751398),(1252,968375087236694169),(1253,1387141124380270633),(1254,126035128867289459990429732),(1255,855785096552456355),(1256,97318390276254),(1258,1148524020133904487),(1259,102761941677051505598177305),(1260,968378385771602073),(1261,84627943648301887787311124),(1262,3136225745947647483926),(1264,1121500773102174361),(1265,30528587061584316315639828),(1266,7221379649562506678158901750562836),(1267,13134568224771998818340),(1268,136904835653801),(1269,13134568225872584286281),(1270,8191327264457543041126),(1271,170982179143768),(1272,3800484171886946000916),(1273,13208413752811003355206),(1274,11437373172956055093273),(1276,101167350997015),(1277,11363649243207575085076),(1279,169328482099236),(1280,534855083523274103454310801556),(1281,136351589531732),(1283,7933005282983690838118),(1284,267426484283635823224025587732),(1285,37782916828106975730884644),(1286,1121524407165583400),(1287,1396146124611698710),(1289,10920927384338698674184),(1290,27808540860944495759736852),(1291,4058752127205418278919),(1292,8322482276),(1293,9334921800491069710505),(1294,84628054247692739853574152),(1295,12618469211127530799126),(1296,66497856833785376866992273),(1297,70125113957525223174881425),(1298,7121267468501817434214),(1299,614075690251206369365896134758),(1300,12617969311019002544150),(1301,1148518521636069513),(1303,881516070503235680685217390612),(1305,108312969625746),(1307,66498041364285305107202188),(1308,1387138925357015081),(1309,1026913077574344741),(1310,37782916828106975730901028),(1311,1139516820879122589),(1312,855784545856987238),(1313,121510532145350),(1315,7822230225905956069522),(1316,9334921798841265365145),(1317,12544200349122673451028),(1318,257507548283359593711190442004),(1319,7121289991998519222432),(1320,4464566977782278955049),(1321,7121289985950198530201),(1322,9408708775136103604384),(1324,11437445230550093045801),(1325,1026915284315185189),(1328,869299193969320086),(1329,9408681751889541537939),(1330,1693419987123380249),(1331,7121289990349184696464),(1332,8412471985915394564120),(1333,65289410679062857581273236),(1334,106115691372688),(1335,8191327264457341984921),(1336,7822306795345958576274),(1337,10920801279150615986201),(1338,963853891261898837),(1339,1711436585126092892),(1341,1693419986250965033),(1342,6789194545579406163977),(1343,455615435660289574526656888980),(1344,4464598510128509558820),(1346,6789181034780523896965),(1347,119997251088368065889599494),(1348,12617996332616766644249),(1350,13208364209916567396390),(1351,9334921798840795529369),(1352,77076917049169904617586839),(1353,2548021),(1354,279253417023684628),(1356,1396220897979195445),(1357,117659959255191),(1358,1396148323769245737),(1359,89464237222574612355031048),(1361,109959485259848),(1363,16711122996),(1364,11474271178448809017366),(1365,102762089264516543759458309),(1367,10920940895137379459110),(1369,13134536690777708666916),(1370,1387155418031472665),(1371,1387141124380139545),(1372,12544200349672429264915),(1373,90673421170501635002310673),(1374,124824727087445609443172371),(1375,89464347758918368374235141),(1376,10920801280799883427865),(1377,139102986403949),(1378,25691703047370651400871958),(1380,16979525732),(1381,9335169495721661759640),(1382,7221379648655221950059385349939220),(1383,140202632290448),(1386,1531272257522393108),(1387,59155351866307656331000883736912609316),(1388,126034501659974905887039529),(1390,36573991003988746660323369),(1391,107605761626497342771732516),(1393,13134568225872584024105),(1394,31133566412661804620914708),(1395,1261056275853246471),(1396,1603406818917769252),(1397,28413151358217949832331284),(1401,7121289990348245041297),(1402,1031433178601300070),(1403,1603340298196131876),(1404,7822230220408129495172),(1405,1387155418434150425),(1406,732917934022602852660830085156),(1407,1387164214258737197),(1410,92367299215400),(1412,227057338966066),(1414,14647165196274395291652),(1416,89464347903035205851840537),(1417,10920940892388331929605),(1418,102262634897459),(1419,463926290916220973),(1420,13134568226422339739683),(1421,105564659392553),(1422,93701159931524692765384726),(1423,7121271974851029213238),(1424,118780098020886115820675078),(1426,84628054184644544429195281),(1427,1148524020201087126),(1428,1396148323769114649),(1429,138550612820068),(1431,89464348029139843910148101),(1432,869298635421351964),(1434,12618117933655130808342),(1435,11437445230550361497641),(1436,1032473428561955796012945801221),(1437,7221379650771543236786418746949652),(1438,8560118007651766509701),(1439,13134568228071808999492),(1440,15052993565896005427204),(1442,36573843380488864300179485),(1443,26307452958),(1444,13134563722822712401961),(1446,36573991008493446672089124),(1447,855784545856962662),(1448,14056833363716612964420),(1451,85837127659277656353087508),(1452,2109598406346506581414622848909320),(1453,8449514110450958409861),(1455,136899667329052),(1456,2535603290470878943056946906439748),(1457,13134644787066249257001),(1459,7121298993149721706653),(1460,13208945174268498165830),(1461,7261870238004513334668136271986729),(1463,680077632284827668),(1464,463926290647719977),(1465,272378244514438206082985115689),(1466,1387164214258737193),(1467,1607831799772512281),(1468,6715371477258046119973),(1469,59489240908062784699889769356160589865),(1470,1121523865061171369),(1471,49185817300126573193436243843571064870),(1472,12617996333166656921670),(1473,4381530368342877992108847482986632),(1474,4612140911130032021512),(1476,7969822186295729070103),(1477,10920927384338698674214),(1478,2190757759251544668352068463411268),(1479,886458763938104537795170590761),(1480,136900472963112),(1482,31133566489239492302782484),(1483,103366957998189880329822233),(1484,13134644787616005259300),(1486,1072082673599152034199323746312),(1489,1603350193733672996),(1490,9334921792793481552025),(1493,107598382910851808959569961),(1495,1387138925356883993),(1496,107605761608481292780216356),(1497,31133566489239492302708761),(1498,1148519072331587753),(1499,65288746528717261757423752),(1500,1148518521636069520),(1502,7896075762185391144988),(1503,163285597749336),(1504,11363649242107862163476),(1506,2924887),(1507,309521886043736399437541646361),(1510,140203705983159),(1511,101167352037535),(1512,7121204404911619604625),(1513,463926290513543213),(1514,1603338098971156525),(1515,7121294491744822140980),(1518,869297544769233062),(1520,1148524020133732499),(1521,107598235323386771469148165),(1522,4381530368342878068671140659871889),(1523,4381530368342878032642343640907921),(1524,13171524764414786551858),(1526,302086991478316143573624832025),(1527,11437373172956055117849),(1528,37782658519623655907237908),(1530,84628054184644544429211665),(1531,11363649245406598373396),(1532,7221379654700699738004498948890644),(1533,1148524020469555370),(1534,2068969203979851894350259825983492),(1535,1032473428561955796012945842181),(1536,6247281772059056059876542721064980),(1538,125357748199465),(1539,75263602228335191608819848),(1540,1135043460841013357),(1542,65289410679056260041703569),(1543,1396170314471628838),(1544,15385071002865149321257),(1545,1121502422638190758),(1546,17047224445),(1547,495231025565569714135125794841),(1548,13134644785965663854597),(1549,8412670144302153113621),(1550,1148554806459490473),(1551,463926290647785517),(1552,3984960646211776692265),(1553,136893560160281),(1554,90673421260580225223573545),(1556,89464347794952113531158536),(1558,1387137825308483604),(1559,828762947891437715),(1561,12618036868861838139465),(1562,3210116308882340356121),(1563,3813566279774654318039936206666412908846563332),(1564,12544763301824874299460),(1565,102762421292397422382063641),(1566,89464348029142593159110664),(1567,13134568224772870971428),(1568,564565343267803087557919940633),(1570,11400839995867630174216),(1572,8560230603689764896913),(1574,1950105371452784665),(1575,16980353052),(1576,17114521790),(1578,140202229817542),(1579,4612149944717901447209),(1580,139654957080604),(1581,869299193969549478),(1582,267426182052122370021991555097),(1583,1144051210186719272),(1584,623990696393527666154492207129),(1588,139101106634816),(1589,13909313461468149473316),(1590,140202162528439),(1592,125357748330601),(1593,812120101274010199155186147398),(1595,11400574281844173340708),(1596,869299193969451174),(1597,139102583029846),(1598,17047724116),(1599,905319193217540233),(1600,9150314730021503279224),(1601,5030493192607359946244923663122552),(1602,9150616477794412150904),(1603,17114710231),(1604,99139628415845147576139784),(1609,140202229817494),(1611,2080833),(1612,99139628415845147576156228),(1614,9298028311789867204636),(1616,11437409201753074081823),(1617,9150400301163202388088),(1618,1026922973514604573),(1619,13135225789351465885749),(1620,90170892574759),(1621,9150544416351278243960),(1622,36573732614437335076208665),(1623,1387164214124453908),(1624,982954919705807997295122317321),(1625,8412616112100734443564),(1626,107598235323386772274356229),(1627,1387155418165714973),(1628,574473094970082794893888233608),(1629,13208364209366676987945),(1630,11363649259700249575429),(1631,15237560100670256332850),(1632,970648357720847341953768554518),(1633,13134568225872583958569),(1634,13134644787066249584713),(1635,102762421305909871135793181),(1638,89464311009550906924777497),(1639,1603340847951945795),(1640,12544240881519320178708),(1641,12544457061998149673033),(1642,1387155418165714969),(1643,12618253038345417039942),(1644,1396220891536728086),(1645,12544231877068844466196),(1646,77075773301490041740353689),(1647,534852968530387177594783252633),(1648,1333121018059104294),(1649,136352327770176),(1651,107599010100150317097787460),(1652,30528587061584316315639837),(1654,2287643992258494275606),(1655,11437373172956323569689),(1656,1387164214527172649),(1657,14295760960),(1658,74960153085638142573183096),(1659,13134568224770857787428),(1661,1387155418031357981),(1662,99513856237609),(1664,139649252008041),(1665,140200484765883),(1667,11400511223751936237593),(1669,136901278072884),(1670,31133566520765790011596820),(1671,206716306915401),(1673,139652205051969),(1675,139102583193686),(1676,614076294935477124259111960726),(1677,36573991008492346287759396),(1680,27808540860944496162414612),(1681,1387164214527172653),(1682,982944340645484518681075564548),(1684,1693419987123503145),(1685,36573732681992429199761428),(1687,13577880057941779415088),(1689,10920940888539839733768),(1690,3210012722242485723161),(1691,3984960646211910934569),(1692,136352327770232),(1693,138555109671032),(1694,138552760860792),(1695,1693419987324821529),(1697,7951551346449181425285271998636051),(1698,13134644785966536532036),(1700,37887379405293939354674200972111290504),(1705,30528587061584316181356564),(1706,1693419986049638441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2410c4911105 0xa42417c28f0516 0xd5c52783b703a6 0x13740bc814c906b) (w 0xaac16b80bf016e 0xee41de860106ee 0x1ac133484583a2 0x99e2f888e680d7)) (q (w 0xeea12dc36904b5 0x21561ac884b82c2 0x21960df81d30139 0x290a435c60d108d) (w 0x6bc2ff487587de 0x21e60e986dc90ef 0x21ee2ee86071115 0x201a43cc879076d))) (q (q (w 0x6fc49b480790f6 0x21ee19483b70772 0x120a9c1530f25 0xc1a43eca6d03a6) (w 0x53408482f5105a 0xde41d683ab0296 0x21fe49b83bc860f 0x17b2440c57f0519)) (q (w 0x223e2bc8885851e 0x27244cc09f044d 0x46c20441c98392 0x87429c41298252) (w 0x2f3445d8c128813 0x2286145847a913b 0x3bc37248bb8866 0x8417848c781ea)))) (q (q (q (w 0x46c18c40218046 0x7440a6431981e2 0x7ae0f5879291ab 0x118422380e908a2) (w 0x1146465893508b2 0x1774473c6071169 0x187426586c691f7 0x143c00f80d708b2)) (q (w 0x2fe42928b3f0b92 0x124c2ad83cd0a3a 0x16842c681ea8d8f 0x242e223879283d7) (w 0x243e2eb88fb1165 0x24a60e284b709b9 0x2afa498c0531a65 0x20c10d494983f2))) (q (q (w 0xd5c26b815f146e 0x25563118b748437 0x3a41ea8cdb1969 0x19d4358804892af) (w 0x126088810f0c32 0x2f7221bc4370b81 0x18b24b1c31d046e 0x142c0d2462d8c22)) (q (w 0x5d24b2c853066a 0x2c7c3d141758ada 0x1d9c09b497d8fee 0x24dc1db4137826a) (w 0xc74002887d037e 0x21f611880108ecf 0x11ba4c2c2cd11ed 0x29aa224c4490226))))) (q (q (q (q (w 0x128439d4987896e 0x8740848a0e9317 0x26ae0ad89ed131b 0x1382118c23102b5) (w 0x159c4de49b3886a 0x110426e49d383de 0x73c220801c93bf 0x27f6220809c93ef)) (q (w 0xa0c13f85a70bf5 0x73c0de809c940b 0x28b624e8c549423 0x11f22d3c2830b4d) (w 0x13bc4a74a3189b2 0xef251ac32304c6 0x2896512832303a2 0x33401982ef0e15))) (q (q (w 0x29b451242ef83ca 0x28de47388b2944b 0x2512522c237133d 0x1fc43da8a4f81d6) (w 0x21bc45288931112 0x16d45224a57901a 0x29041c88a25012a 0x289611b83231392)) (q (w 0x29b419184ef0779 0x9643a84a4180ce 0x27c43fa42599482 0x24da3a8c8111152) (w 0x12dc2bd4a418b6e 0x29766558888948b 0xc8c1de8bb7126d 0x13be4c284ee94bf)))) (q (q (q (w 0x47c18489b90139 0x24dc1d585b894d7 0x13bc0028323146a 0x28d41198a6a946b) (w 0x1b425b814a946b 0x29e62ec88e694d7 0xc3c1d5826d0af6 0x28944cd814b02f6)) (q (w 0x28d45358259000a 0x5ec459832309de 0x13bc4cd8a350296 0x52a12cc2590646) (w 0x29b418944ef894a 0x964191825500ce 0x5ec59388b28627 0x23dc189814b0646))) (q (q (w 0x15ea4cdc3231286 0x2a0e3888a35840e 0x225c4468d0d1151 0x4140bc84e109c6) (w 0x17542e980050bae 0x46c1fb8a251506 0x96401980cd1336 0x297c1c8830904d6)) (q (w 0x5344cd811f126e 0x29b452f4a838646 0x19c53686bc9517 0x2a5c0e88a82952f) (w 0x142c2a286a49507 0x1a961f38a29178a 0x1c1a550c17b1505 0x224c64288a50d4a)))))) (q (q (q (q (q (w 0x46c54184851542 0x794512899b0212 0x23dc27746a584b2 0x1a9409189430626) (w 0x12dc52f44ef8646 0x23dc0a146a583a2 0x1a924cdc3231286 0x21bc03688b30722)) (q (w 0xc8c4c346a589de 0x2a861c888b29507 0x174c25d83f51971 0x1b427485790baa) (w 0x22f225dc259144a 0x12ec27782590632 0x22741bb43198d4a 0x1be41c8885b076e))) (q (q (w 0x15045ea86ed10e6 0x1f94512850b0646 0x12ec27783190ffe 0x47c49b85d10d4a) (w 0x96401982091336 0x2f8443943198d4a 0x216e35284bb09de 0x273c056839118bd)) (q (w 0x90c18c885b0d8a 0x1a9425d84ef0646 0x2b42e9886c815b 0x2b635284bb09de) (w 0x2b2152c9430549 0x17942bd40ad952e 0x266a18cc0ad144a 0xc62079c11b01e6)))) (q (q (q (w 0x53218cc259040e 0x15ea25dc1d107b6 0x179412c84ef8422 0x42352ca25015a) (w 0x3ce07986a50632 0xc6608d8b271119 0x28d438246a58646 0x96405685e5144a)) (q (w 0x289407986a509de 0x3ce12c80ad0bca 0x13be01981d1130d 0x10542208bb91119) (w 0x3cc27483f5096e 0x15dc27783e3144a 0xf8e191825901e6 0xc8c0e8846309b9))) (q (q (w 0x13be16d89f088c7 0x102e259840b08c5 0x2a2a152c3230549 0x12cc20a81d10882) (w 0x102c51284e907ea 0x26e2079c0f307c6 0x24dc04e826b0612 0xc8c1528bb707c7)) (q (w 0x102e1ed893b11ee 0x24dc231c38f0b71 0x96419181df12ea 0x266c08f83e283bf) (w 0x24ec12c83230066 0xc8c1de43e381e6 0xc6438244b384a6 0x3cc0ef840b07c6))))) (q (q (q (q (w 0x23dc25940f38646 0x239a0efc2590466 0x23dc05683230e9a 0x17641bb43198466) (w 0x24cc463825905ea 0x94c12b822f0632 0xe141c880330646 0x9644cd82f503be)) (q (w 0x77e11988f7000a 0x23dc0ef83090779 0x964191823304a6 0x441088a4483bf) (w 0x2b451285e504b2 0xc8c231893704d6 0x329c408421183be 0x28942f28a4484a7))) (q (q (w 0x118c49b826b015a 0x96410381df0646 0xbd4617821085eb 0xbba108c1df0646) (w 0x28a416d86df0d1a 0x1b141c383e7122e 0x83c2bb870b148e 0x24dc135844b144a)) (q (w 0x4240ef832308c6 0x122412c80330236 0x2702107c0ad01e6 0x11c436284150882) (w 0x28cc37e820f0dd2 0x118c49b80f303ca 0x46c51283f503be 0x7440a68033054a)))) (q (q (q (w 0x83e12c82110646 0x14536817913bd 0xc8c0e8814d14be 0x112c1078205148e) (w 0x534152811b01e6 0xc8c12c821103a2 0x289410782070af6 0x9ac05685e504b2)) (q (w 0x77c1918463126e 0x48c25282a4800b 0x4fc4a74005800a 0x1412e83230626) (w 0x73c0a1400584b2 0x4fe164897081e7 0x21220efc3db0291 0x192102c0050c1a))) (q (q (w 0x1062032cb5b017e 0x73c0a5420f896e 0x174430588948423 0x96644980051092) (w 0x96212ec08100bd 0x3ec12e4205840a 0x9764ec820484b3 0x29ba108c0670421)) (q (w 0x27453581a707e6 0x8cc11b8211127e 0x48c19184a51392 0xd220d3c25d040a) (w 0xd1a102c3430b8e 0x1d0a12ec5cb0b86 0x1834406426b82a2 0xb2632e8b46854b))))))) (q (q (q (q (q (q (w 0x11042bd42ef8c36 0x1744305880e85eb 0xbd406042a5854a 0x180217acb3d0102) (w 0x21cc5428309035e 0x24c10180950d8a 0x106a189c11b0646 0x20b218cc4410af2)) (q (w 0xd0e2388b9503ca 0x18d2082c5d50209 0x66c08280fd0ba2 0x24c10182d10686) (w 0xc6418980cd0236 0x8440a6846907ea 0x1bfa07ec1a70646 0x87418486010b52))) (q (q (w 0x17b454288870a7e 0x3f445486e90baa 0x24c10183190626 0xc8c108811b0212) (w 0x3f60d3846907ea 0x44082c2d105e9 0x46c049820301fa 0x4207ec3230422)) (q (w 0x80c07e8237150a 0xc8c108811b0126 0x186c316805681fb 0x10e435a86cb0806) (w 0x121c2d580c1053a 0x1bfc009808107ce 0x2224388886f088a 0x15d4306885f1956)))) (q (q (q (w 0x9b410e853f0aee 0x3f4105812904c6 0x534084811b019a 0x69c09682430422) (w 0x24c10182d1013e 0xf2464c40578646 0x1c44040805f0182 0x80c168811b027a)) (q (w 0x17e24283230126 0xf3c35681530189 0x20ec3da845d0c36 0x50c4bf8c83019a) (w 0x14b42e5851300be 0x16ac35a86cb0c9a 0x1bfc14e86df0db6 0x121404982031452))) (q (q (w 0xf9c222876f10be 0x98c10e854b034e 0x17e19182d10416 0x1454040c4cd1431) (w 0x45c0008200818b 0x191430c864f0cd2 0x14bc4c785130b5a 0x1b5437c868d0a5a)) (q (w 0x2bac11f81930d96 0x33441d87b5018a 0x4240a1897f1906 0x98c2a5821d00be) (w 0xbe412185150416 0xb4404f8283025a 0x121419180930406 0x22cc1ed88890ede))))) (q (q (q (q (w 0x5ec43781a707ce 0x3345ca4001896e 0x46c6178143043a 0x408288a50e22) (w 0xc8c0498203034e 0x12dc43783db1112 0x30bc4c4400182f6 0x5ec1918001046e)) (q (w 0x615280570c1a 0x4fc1048bb90dc9 0x46c08f809d0406 0x16dc18540578646) (w 0x52c0bd88b30e26 0xc8c000860d00ae 0x1c4c61786e48003 0x8cc10180570616))) (q (q (w 0xc8c04e813f0412 0x600081cf037a 0x14140a583e519ad 0x15e04e8c7f039e) (w 0x137202fc5310bfd 0x139a062c14d0172 0x45e21a80fd84fe 0x3c11789891771)) (q (w 0x1840328104827f 0x82446c83f50646 0x22cc5dc81a708d2 0x213c030800080cb) (w 0x178c1ef4105815a 0x2ee408285e104b2 0x1c4403287111166 0xc8c515813e80cb)))) (q (q (q (w 0x3c400041059166 0x46c5dc80670286 0x213c459832300ca 0x2ee2000c105015a) (w 0x4032c8b3039e 0xd40a640018faa 0x2ee40e78505006b 0xc8c46c83f5096e)) (q (w 0x18445981a708d2 0x8fc26389b2820b 0x42451486d91196 0x121c0e783e70422) (w 0x16b46928618827f 0x14bc0c9851304ba 0x1a6437c829d0a5a 0x111422d8aeb0d96))) (q (q (w 0xde410e84ef0102 0x25fc18783111076 0x1ed4243813f027a 0x3ec6408a5d054a) (w 0xc8c3b7885f019a 0x1fc4056884f1166 0xf9c04f80130012 0x45a040c54b034e)) (q (w 0xf2445880390166 0x3ac11f845d099a 0x10ec31640fb888a 0x1fc1e483fd0802) (w 0x2f5445280fb0f6a 0xf9c00987d510be 0x302420b407f8a96 0x69c2f085dd114a)))))) (q (q (q (q (q (w 0x3ec03f82a481f7 0x24d4325864d0a52 0x28a436c86db1196 0x12141ed81091112) (w 0x4b4040814d0286 0x2b442788b30646 0x69c1f380610fe2 0x4082886f0a96)) (q (w 0x17203fc1cf0faa 0x258202ec88907b6 0x206056884f0bba 0x354a02ec32300b9) (w 0x20401c82a5019a 0x2c402e844b07be 0x2bd413188a50176 0x213c191807f046e))) (q (q (w 0x21bc03087f1015a 0x11a4000810507e2 0x256201cc7d5034e 0x22942bd85950bd2) (w 0xe45dc405d90de 0x77a01cc7d51166 0x8bc3888a5d0236 0x22cc5dc80670646)) (q (w 0x78c38840619112 0x18461781db00ff 0x1864598323176a 0xf4c2178c391819) (w 0x3b407586e70f6a 0x27c42f84ef019a 0x1a0414486f511c6 0x16540fd8bd50dee)))) (q (q (q (w 0x298c67a81da8103 0xdd207dc8b30646 0x328c0e082f70bba 0x2b445983230e22) (w 0x2ec541410581f6 0x22ba05dcbb919ba 0x337405f80bb027a 0x2044068105127a)) (q (w 0xb0c191851500ba 0x112c4598bb900ce 0x3ec41d8061088a 0xfd43f880ad109e) (w 0x286202ec1a708d2 0x213c02e80618c16 0x30bc03f405d815a 0x2ed407d805d046e))) (q (q (w 0x1f5445983230072 0x176c52b40398002 0x10e42cd89e680bb 0x107c2ed84e71112) (w 0x165442782c3039e 0x229443785570fe2 0x182c45881e500ba 0x291c4c3405d909e)) (q (w 0x136c273407f8bb6 0x15c44a08c4900fe 0xc8c4e785fd00ba 0x2ee4642899f0b52) (w 0x22cc11781a708d2 0x2b44278961015a 0x165420b870680bb 0x1114040407f890a))))) (q (q (q (q (w 0xb0c03f886f123a 0x2060e7814c80ff 0x17427780cd00fe 0xc8c0d3893d0212) (w 0x22cc5dc80671076 0x2294056884f054a 0x134a02ec7f1190a 0xa2422c8275085e)) (q (w 0x1a0447185f5050a 0x130437b86f506e6 0x11144f383cd02ce 0xf6c437888914ae) (w 0x1940a68485130e 0x174388802f0066 0x83464288a50b2a 0x69c234832310be))) (q (q (w 0x20ec01c81e50586 0x2ee403380010fe2 0x1f54056884f1166 0x86465180f2805f) (w 0x3c08d80070a2a 0x2ee4033802f00c2 0x213c01c88b30646 0x1e00087d5015a)) (q (w 0x1654398820f10dd 0x95c01b88a507ea 0x321410e823704aa 0x1c53181db01f6) (w 0x11a4191803903ca 0x1fc43ea88b3034e 0x2a8418640018002 0x2cea003c31d046e)))) (q (q (q (w 0x1a2c34488e3119e 0x1e00387d4801f 0xe3c53689371445 0x8dc2b8891f063a) (w 0x213a019c31d005f 0x43cb80070d0a 0x43428796800f 0x27544594001909e)) (q (w 0x1c3ea8001059a 0x122c2cf8bc6800f 0xedc0b08376806f 0x74c1de4039877a) (w 0x45508c7880bb 0x7541de40618faa 0x22cc1c8805d80ba 0x40308233063a))) (q (q (w 0x25fa000c7d5000e 0x10c427040079522 0x362030c1c507b6 0x10ec37c868d0a52) (w 0x1bdc23880ed03ae 0x28244ac8b8d0dda 0x142c2c88d4502f6 0x19624383e70a8a)) (q (w 0x32cc19b87e30e8a 0x25bc3f285d50fd2 0x17443f985d30fde 0x1faa03fc5d70fb6) (w 0x25bc1f9807f1176 0x1fc43fa8337034a 0x2ee2ea87f080ff 0x1f6a06cc5d30fe1)))))))) (q (q (q (q (q (q (q (w 0x16443f885d71a6e 0xe4444e884481e7 0x1fd40bd85d7066a 0x1f6c4d086ed0df2) (w 0x1fc407987dd0bae 0x1dfc03f87bb0ab2 0x3643f7850b0fe6 0x3ee30587f281e7)) (q (w 0x1f741c8828d1299 0x17b403f87bb16ea 0x5ec19a85d70fb6 0x1bdc34687f50fe2) (w 0x175c65987db1756 0xcd407985ed0ada 0x15642c880fb0fc2 0x1fcc0bd80d90fde))) (q (q (w 0x1dfc03f87bb0fe2 0x1fc42e880bb0fd2 0x4b428188ac80ff 0x1fa205dc7f100fe) (w 0x6343ed40d9831a 0x17543f480f38bae 0x3ee3f787f100fe 0x87436b8a1f0a75)) (q (w 0x4444fd8ac50d06 0x1fac222848b01ca 0x1143f487ef14b6 0x4b43f885d50ba6) (w 0x4163ee87bb00fe 0x1fbc52d829f1159 0x1f743dd807f0e8a 0xcb43ed87e5020a)))) (q (q (q (w 0x1fc405d83330642 0x3ea082c7f10ba6 0x175406c40fb8ba6 0x1fc08285d30fde) (w 0xcb43ed83330f76 0x1fc42f580bb0fe2 0x3662eb87da8177 0x72c3f480f300fd)) (q (w 0x1fbc3f8828f0fca 0x256c62e80d881e7 0xa3c3f2882f00fe 0x1fac0e587e9088a) (w 0x30ea06cc7f10516 0x175c3ed8105811e 0x3cc3dd80d90fba 0x1fc3a287ef0b22))) (q (q (w 0x111414787e5090a 0xa2c3f581cb0fd2 0x3663f885d30fe2 0x1fd2079c0fb0fe1) (w 0x39418d87eb1176 0x175c2ea87db0fd2 0x1fbc2b789e900fe 0x17b407987bb0aea)) (q (w 0x3ce3f880bb01b2 0x1fa452d8b7715c5 0x16442eb85d50fb6 0x15cc2b687bb0fde) (w 0x17b407987e50af2 0x1fc403f80bb01b2 0x1fc2e887f280ff 0x894507407f8fe2))))) (q (q (q (q (w 0x366306807e8177 0x180a079c5710461 0x8421440fb886a 0x2ec456f82dd05be) (w 0x2a3411b402185d2 0x18343f0413d843a 0x24dc02e413f80fe 0x66e21a89a88327)) (q (w 0x1fa09fc7f5027e 0x7063f981a58c0e 0x13720ccc199076d 0x29b405f89f7097e) (w 0x74425b83b9077e 0x15c475814c839f 0x111425b809500d2 0x7562b38b1080af))) (q (q (w 0x24140ebc5511205 0x6441c141df8aa2 0x5c00f824c8323 0x111c67381e8802f) (w 0x17bc360401f8b92 0x80630a85f903c7 0x1fca101c4d509c1 0x82106c1a50bb6)) (q (w 0x1c8c38d868d126a 0x83e1be83008043 0x27f210cc5d90fdd 0x219427084dd0946) (w 0x8c625b88d4845f 0x1b720e0c5dd0381 0x12842198c510376 0x95e06c87e104ab)))) (q (q (q (w 0x7043ed8a510431 0x1fa4249813f0fba 0x1dfa10cc07f041a 0x17645d287ef0676) (w 0x8343f480d90fc2 0x1eec03f81c10fb6 0x1c6c68742598432 0x1e7c12eccb7117e)) (q (w 0x31441ca893704b2 0x1f9424982190f76 0x1f840d287f304ae 0x1f6c10687e901b2) (w 0x4fc3ee807f0382 0x9743ed42578fea 0x122409f87dd0382 0x97610687e900fe))) (q (q (w 0x1e7c12c89b7126d 0x1fcc10c87bb04ba 0x1fd412b87eb034a 0x1dfa10cc0d90fc2) (w 0x179c1988723189a 0xb542aa88f106a2 0x1eec1b682d9059a 0x1fd42ec87ef14a2)) (q (w 0x6943f980d90fc2 0x1fac244813f0fba 0x1fc10687e904ae 0x212a12cc1c10fb6) (w 0x2e943bf8c3506f2 0x1fbc52887bb04b2 0x4fc3ee85d906da 0x6943f981c10fb6)))))) (q (q (q (q (q (w 0x1fc12b87eb0912 0x3643f0820d0fd2 0x219422084e6834b 0x15244d784f3086a) (w 0x22fc263871b0bce 0x1e7c0758cb7142a 0x111410c87e5034a 0x1fd412b87eb0912)) (q (w 0x8343f480d90fc2 0x1fc0e087db05b2 0x2a3a03fc13f0fba 0x185c18140d9930a) (w 0x69624e8a30827f 0x232c24c80e51185 0x1e340e0ca650e36 0x7ec292420d8932))) (q (q (w 0x95e00088248433 0x72212cc21d141d 0xf1422841c98372 0x1634465855b079a) (w 0xdac41e425d8b42 0x94c454428d86ae 0xa7606e8cae84a7 0x1d9a152cab71949)) (q (w 0x1a34691807f06d6 0x1d9a168c9a70e46 0xe9416887a106de 0x286c3f683be85a3) (w 0x1e84691807f059e 0x1eb217ac3310bba 0x1ea439e820d0bb6 0x1c6c46587230d1a)))) (q (q (q (w 0x9543d74309934e 0xc243d581350222 0x269c39184970c56 0x15c4035430981ca) (w 0xbfc04f821d044e 0x1eac1dd83790dba 0x794184820d0352 0xb3c2ed87ad0bee)) (q (w 0x1cf469180e100fe 0x235c17085550f52 0xbd43bd871b1196 0x1c8c34687190f72) (w 0x38616887a3134e 0xee41df8395126d 0x3842ee87a0844f 0x348c03f40e18f66))) (q (q (w 0x3841b7836b0f42 0xe944d387230d1a 0x89a070c9b10f66 0xccc3dc891910f2) (w 0x13ac60e886485a3 0x11345af42f58f72 0x233c397851d0bf2 0x1a0c34488c50e1e)) (q (w 0xc262f8859105b6 0x5ec0328c551779 0x1eb466a83cd0ef6 0x223c3d583f30baa) (w 0xc2e19987a90e7a 0x142c1e683d30481 0x142c184830a8623 0xde461a430985a2))))) (q (q (q (q (w 0xa2c02e877b177a 0x17543aa87ad033e 0x1e8c184856f0bda 0x1ee4168833305ea) (w 0x155c44787aa85eb 0xddc14182cf05ea 0xccc1a085f505a2 0xdac03f42d18f42)) (q (w 0xc262e887b685eb 0x3843da87b305a2 0x38607087b50bae 0xd9c19581d10771) (w 0xe4c16683b685a3 0x89e198822711ee 0x6ba166c3210bd9 0xe444a6830d056a))) (q (q (w 0xb3440583211022 0x16a446d807e859b 0x954408430b86ae 0x1bec5b543138ffe) (w 0x17c417086430d22 0xc2c30043198a16 0xc6441d838b0562 0x196c2c884451022)) (q (w 0x1ef429f85e51302 0x17b42b988090af2 0x17b44058313100a 0xac616687f70ffe) (w 0x2152185c1bb159d 0x20ec20e838b016e 0x11643d087b10792 0x232c5ff84791572)))) (q (q (q (w 0x1b7c36c809f0d2e 0x128c2578a89013a 0x8bc263830b09c6 0x122c22281110ab2) (w 0x196c4028809135e 0x2a9c40880450ba6 0x1ffc3fe85e51016 0xcd43c082cd0fee)) (q (w 0xc4e15883330f7a 0x1ff43a38ab90401 0x2c645ff872b1196 0x142c49a851d07a6) (w 0x1baa100c54d0b22 0x2cc404a809b02c2 0x131c266822f0f42 0x12458e431980fe))) (q (q (w 0x22e449889490b52 0x1a4437d86731976 0x126285854d044a 0x80424582551009) (w 0xc6440842019022 0x80402488108633 0x1ffc3fe87470632 0x1fdc5b883350f02)) (q (w 0xccc3de8313059a 0x126553865b0562 0x342a100c6b10c31 0xd5c4c140498092) (w 0xb362f289a48563 0x12602483138ff6 0x24bc20c80bd0069 0x643c240358836))))))) (q (q (q (q (q (q (w 0x11242028d450a4a 0x1b4436b864b119e 0x2f62c885570d96 0xc664bb89270f41) (w 0x111440288bb1021 0xc643fc82e10e1e 0xc662858591066a 0x180c1de84a3126d)) (q (w 0x17c4408883b0716 0x1bb4378872f0632 0x17941f9857f13d6 0x16440e8833507ee) (w 0x121c25543199012 0xe2c4718c51100a 0x3514408883b0dea 0xf342e185c50be2))) (q (q (w 0xd0626384e08677 0x2e405e8cd30299 0x10e4402809d090e 0x137427184330946) (w 0x17e426384c909c2 0x1d1c3978811135e 0x2f62c881d1079a 0x1e8425186f30711)) (q (w 0xd2626384cd09c2 0x201445d843300bd 0x26bc1a48b61090e 0x17b429f8049079a) (w 0x1bc4490807f1022 0x15bc3de833b017a 0x7442f685910632 0x196c16687fb066a)))) (q (q (q (w 0x1242f287f71302 0x22044a6405f9012 0x2b44088391017b 0x17b402483f70bca) (w 0x17e189805f064e 0x17a056c35700fd 0x1c4c301405f82f6 0xb3621a84d509be)) (q (w 0x1fe2189cc230ff5 0xb843fc4319966e 0xcee1bc838b0602 0x240c47c85130ce9) (w 0xd2611288d70df2 0x1014271843909cd 0x1bd436b86b908de 0x131c26481e90dda))) (q (q (w 0x7a61e6844508b2 0x62c21e85cb027d 0x11bc09c84051a8a 0x1b5c315864b119e) (w 0x7a436586d50da2 0x34c06f87a102c2 0x1d1c02a865301c6 0x155c08884450ffa)) (q (w 0x128c0c9413f879a 0x15bc19986030eaa 0x174c09f88088317 0x200c242818b0f7a) (w 0xcec14787ff0396 0xc4c14588050222 0x24d466288088317 0x62c5cb86d90ba6))))) (q (q (q (q (w 0xa3c3ff81cb1006 0x1e120c5c28b100a 0x351407180d30992 0x232c49a8cd108b2) (w 0x62a0c9c3cd088a 0x202455381930d22 0x200c24287470ba6 0x201414787ff0396)) (q (w 0x66c3fb418b8516 0x14ca0c5c3130316 0x20242c8821d12b2 0x26042f6830d129a) (w 0x179419083910ba6 0x7a60c580490626 0x174c40481931301 0x17943a38b970db2))) (q (q (w 0x1fdc0c58049091e 0x1a4409f433b83d2 0x15bc0c987bd027f 0x17943a385ed1302) (w 0x7a43fb8049091e 0xc4c19d85d31012 0x64c09f433b8316 0x1ef4553848f0e8e)) (q (w 0x174c404833b0666 0x12418981e90fee 0x13f209fc65b0316 0xf942ab83cd0b22) (w 0x174c4c088bb1012 0x137c00e84c70872 0x125430186dd03a6 0x179421985d51006)))) (q (q (q (w 0x20140c580490626 0x17c3c04049827e 0x46461940498092 0x17e1f386d70df2) (w 0x1162024c5d30091 0x2ffc00f4119803e 0x2d6420286b7126a 0x1542af8495079a)) (q (w 0x24d45ff8118803f 0x157c24a83cd1196 0x4fe02488108233 0x203a0c5c74d00fd) (w 0x181c40741e98c12 0xcee520805c8627 0x141411880c714e1 0x74404e8c7f0296))) (q (q (w 0x82c03f4357896e 0x1cec4c6853a8417 0xdbe25383ef0ada 0x153a1b9c1310f29) (w 0x14ec09f83e51836 0x224424581110bae 0x30140ba8795008a 0x182c42685d5110e)) (q (w 0x14fc10e82f90486 0x28644528225048e 0x394245854e86eb 0x15641ba437d8222) (w 0x244514888886eb 0x1a5435d830b090a 0xe2c41d82e10602 0x21bc30181110bfa)))))) (q (q (q (q (q (w 0xf9428a85651156 0x14fc10e85390a76 0x24621a822506ea 0x2e7430c809f09e5) (w 0x38c06986df0c2a 0x2224245854f1452 0x44404882fb0bbe 0x91c10f82210082)) (q (w 0x14e42d8853b07ca 0x22ac427885f0a7e 0xdd428a82250aca 0x10d41854091843a) (w 0x21bc0488797096e 0xdd42e9884f0aca 0x91e2e983748123 0x1e5c50884b709c1))) (q (q (w 0x10d413f88890262 0x159443789610bbe 0x14fc10e85390b62 0x91c0488375044a) (w 0x27d42458aa88123 0x22ca17dc4450222 0x156445440918122 0x91c048430b8ba6)) (q (w 0x91e250801c8123 0x13821bac5630121 0x2c846604383890a 0x19940da43878222) (w 0xf945b441b58c8a 0xe3e25b81ba8713 0x224c40f8a510f99 0x8121e2c891100a)))) (q (q (q (w 0x235c34c87250542 0x17c376420586fe 0x2344691405f93d6 0x142c02f43cf89da) (w 0xf7e2b0855280bf 0xae403f836b0775 0xad45c58aaf10ca 0x2cd40848315043a)) (q (w 0x1c6439186d70cf2 0x1e542aa877d0bce 0x138c1c8894d0bb2 0x31b453a87911352) (w 0x1e3c2e887970f36 0x2ed419d43158bb6 0x1e6c1c88315063a 0xc543068786862b))) (q (q (w 0xc562e887970f02 0xf8e2e8860d0f2d 0x137c200c4410979 0x1744234827f022e) (w 0xadc43286dd0bb6 0x1e1c21a86030bfe 0x10e407e411787c6 0x12141f283cd07fa)) (q (w 0x95423e84830f16 0xc0408481170f22 0x180c15b837910ca 0x235c35c84350bfe) (w 0x176c3c787190e42 0x1e5c2ec87950aaa 0xf8c3c382d90ba2 0x124c12a878a81fb))))) (q (q (q (q (w 0x1e3c07e85e714ea 0x17643ca85550bb6 0xf8c3c385d10f2e 0x45e26c84e081fb) (w 0xc543c180fd0f35 0x284a07ec5dd0f02 0x18bc02c86411852 0x3f43038798862b)) (q (w 0xff607e879887c7 0x100e6668b1312d1 0x1264080868701b5 0xeec1f487b30352) (w 0x19d41b586b11096 0xaec163807f0c32 0x1dac42e82b90582 0x44460783790a26))) (q (q (w 0x8942e58303021e 0x221c51688a88203 0x100c312871f0096 0xc0c08888910202) (w 0x2174112855105c6 0xf9428985cb0ed6 0x124451688908203 0x12c2f388871152)) (q (w 0xf9408088d70e32 0x44444841018aa2 0xde434b8c510606 0x14bc5b988a90e02) (w 0x8942a885cb0202 0x1be438c8d3e8203 0x12c2ed8886858f 0x4040eb86f90e32)))) (q (q (q (w 0x4062a888a7109a 0x220c44682550d85 0x211a205c4970bb6 0x125c20584158bb6) (w 0x214412a88e68817 0x12642058871112a 0x142c65d81df058e 0x181c30685510202)) (q (w 0x15445df410187c6 0x43c15d82008837 0x144c021840307d2 0xf0c0eb852f11f2) (w 0x24c446b86f905c6 0x402100c551044a 0x10ec3a142e38bb2 0xd24358802307da))) (q (q (w 0x144408782bb0c32 0x23e402a8ccd09ee 0x1be410086b903ae 0x24c438c872111ae) (w 0x15441f182250836 0xb8c43087730bce 0x177c44540238aa2 0x223412a886a8403)) (q (w 0x4042ef86c31106 0x181c1f18023092e 0xb1c4f788f88047 0x8942a881110922) (w 0xef2011c3e30046 0x23d403f410191ee 0x5c05342c786d6 0xb8e4038802802f))))))))) (q (q (q (q (q (q (q (q (w 0x131c20f8b450f65 0xf9c3a780988693 0xf0e40287ff0133 0x27ea1f1c9511105) (w 0x1a3434b8679002e 0x89465d81f70e02 0x283c235852e802f 0x22521f4c8d70df2)) (q (w 0x31a442843ed98f6 0x22fc1f489228807 0x107611285510d06 0x229c20e8cb70401) (w 0x225464e880f002e 0x15441b583630ee6 0x1fc3038023025a 0x1b7421a838e883b))) (q (q (w 0x221a1c7c871116a 0x5c2f383ed0912 0x2dcc46b80430e32 0x4b42a882d914b2) (w 0x77a20fc6070046 0x200c40484890a16 0x176c20f88050853 0xde4195838f0bb2)) (q (w 0x74420e83bb077e 0xb0415c86070046 0x111e00b8c688877 0x1d4c42885dd0ff6) (w 0x8c09685510876 0xf8a21dc60d0c0e 0x2641f685db03ee 0xcac1e143e38aa2)))) (q (q (q (w 0x11460e8836b077e 0x114422dc5dd0ff5 0xfdc03f855107c6 0x118e195889a88a3) (w 0x10ec22880991129 0x8942a882b90582 0x10ee30686070046 0xefc1dc82d30db9)) (q (w 0xebc25184fe88a3 0x74422882cb0de6 0x11e41c783ba88f3 0x8941418099083a) (w 0x74445a88950aa2 0x8c306860710a2 0x19c41f4841a871f 0xfa61128551155e))) (q (q (w 0x26c1ca850900b9 0x222c464887080bb 0x106a04dc3db096e 0x134445824f0912) (w 0x10ec0a3814b01fe 0xfa4407832b03a2 0x1834428838f00fe 0x8c30388950136)) (q (w 0xc0a23cc551044a 0x534170804d0dde 0x4ac3ba80f1107a 0x26c23c81091536) (w 0xfa4407832b00ba 0x22d40e8838f00fe 0x90c17c889510a2 0x181c01182250aa2))))) (q (q (q (q (w 0x177404dc43b0c1a 0x14bc23588f881e3 0x19c420d88d70df2 0x5321c7c2250aa2) (w 0x21b2063c14b018e 0xf0c04c80170bb2 0x8c0968225096e 0x26c2a8843b142e)) (q (w 0x1fec1f184468787 0x1341e180c703a2 0x894078838f049e 0x18343038023025a) (w 0x26c2a8843b142e 0xee4163880481e3 0x2e3c2e5837905a2 0x235c37c88bf03ae))) (q (q (w 0x26c2a886710ce6 0x8c306884903a2 0x144c46b800283af 0x29ec0ef87190b96) (w 0x31c24284b710d2 0x75c1278b13009a 0x3c442c884903a2 0x8c09682250186)) (q (w 0x154421d8a170c1a 0x77c28583ec8007 0xdac1a840f18c0e 0x3c202ec09300ba) (w 0x174095814b090a 0x225c0eb824f009a 0x154412182f91092 0x10ec3068023044a)))) (q (q (q (w 0xf0a078c0030136 0x174095814b0bba 0x26c011824305f2 0xe3c127804d0006) (w 0x10ec2a8822501e2 0x201c464887280bb 0x15441ed84b70786 0x14220ebc023044a)) (q (w 0x68c1de83b906d6 0x1740eb814b0256 0x26c011824305f2 0xe3c127804d0006) (w 0x10ec2a8822501e2 0x4ac0d185b680bb 0x211c46488428347 0x68c0a583db096e))) (q (q (w 0x93c026805d10a6 0x154417c80f1071e 0x10ec3068023044a 0x142c63440038006) (w 0x212404d848903be 0x1834011800303a2 0x8c00181d1082a 0xce2001c09b0c1a)) (q (w 0x90c17c85e50bba 0x26a02ec0030136 0x338440440f18bb2 0x68e1c7822507d2) (w 0x8bc165841d0775 0x22a444383790692 0x10a400b841f10da 0x26407881a300fe)))))) (q (q (q (q (q (w 0x10ec50b812d044a 0xf0c0e8809b0aa2 0x8c001805d0656 0xfb200bc09b0bb6) (w 0x32ec63d405d9716 0x201402e86710df2 0xc00b88490656 0x181c306843b0136)) (q (w 0x2dea001c023044a 0x19c446b86f909b2 0x5e0118003094a 0x3144219839310ed) (w 0x138202ec5d91152 0x17445a8433020e 0x8c20184a503a2 0x304202ec6070006))) (q (q (w 0x32ec5c586fb0b7e 0x183400b822500ba 0x14bc1f28a42802f 0xc6202ec6930c9a) (w 0x204462883790716 0x5c30687fb0006 0x124c12a87fe8133 0xf944088a2d05c6)) (q (w 0x193438c852f0bce 0x1fec04c869311ae 0xc11285510c1a 0x324a00bc8fb002e) (w 0x154402e83050212 0x28442708379044a 0x10cc62885ff056e 0x8c00184a5002e)))) (q (q (q (w 0x5e3798b668007 0x8e40a81a70f85 0x328202ec29500fd 0x3645244099832a) (w 0x36613c807e8137 0x1c3c2c5859d1215 0x7fc2f882db124e 0x1b3c39786cb03da)) (q (w 0x128c153835681e3 0xe444d484eb061a 0x15b440d83f503a2 0x41e19a817b0bda) (w 0x3c60788517124d 0x5ec0cac4430039 0x1cbc078898e8347 0x118436a86cf0d1a))) (q (q (w 0x21a078c5f1099a 0x119c26e80310166 0x21e460804a8063 0x37c48641d7956e) (w 0xdfc0b8864883bf 0x34d448081ad0356 0x111406f82e10b66 0x6b625284e08357)) (q (w 0x8be1bc88990521 0x9e634188d7141d 0xcea057c0af00fd 0x34c50e4291935e) (w 0xa5602982be81a7 0x2f744b983550331 0xd8c03f42bf870a 0xb461ae807e858f))))) (q (q (q (q (w 0x1fa182c36900fd 0x82403f42d385a6 0xc661af807e8413 0x1fa1a4c28306ed) (w 0xa0c10a42998532 0xb5e14182d6842b 0x1fa167c2cf00fd 0xa4c03f435186e2)) (q (w 0x22614180888527 0x1fa165c2cb00fd 0x264403f40838106 0xd761cb807e86af) (w 0x9f21afca2100fd 0x295403f427d8506 0xda6375807e86c7 0x1fa1b5c71d00fd))) (q (q (w 0xa0c58d43718de6 0xe3e477807e86ef 0x1fa10bc283042d 0x1a7c03f42b18562) (w 0xf0e46e807e872f 0x1fa09dc13b00fd 0xa0c28443e393a2 0x96e12d807e87d3)) (q (w 0x1d421f6c83500fd 0x86c03f44038506 0x94e14182528437 0xe2146c28d00fd) (w 0x118c03f40398506 0x106e228807e882b 0xc200bc01700fd 0xdcc42640318506)))) (q (q (q (w 0x1324069879280ff 0x2ffc32b8b19167e 0x19cc33b89350232 0xa0e1e68055092a) (w 0x38e1ea80e313c9 0x1e0a03fc07f110d 0xdce40a881d0262 0x214220eca650f0d)) (q (w 0x107e30686070bb2 0xa7a080c3350201 0x394572804303ee 0xa7e07580f08087) (w 0x41624784450209 0x222a214c17b08e1 0xea21dc7990262 0x454107403b8b3e))) (q (q (w 0x30f40528640841f 0x1c941d380910442 0x1a24312868311ae 0x2465ba88c50d46) (w 0xf4c2648a770a45 0x175c09f43a78b3a 0x22544138105088f 0x3172228c7990ee6)) (q (w 0x7ec2cf894b0b9a 0x118e072850b079a 0x2f02235c0e50fcd 0x1b4434688cf19ee) (w 0x11c60fd859f0daa 0x17342e48c771781 0x3940fd84711876 0x163a238c59f079a))))))) (q (q (q (q (q (q (w 0x23fc66a44798c3e 0x120e07284cd08c2 0x23840f7821b107d 0x341c66a44a785e2) (w 0x33e067810c8957 0x1d6a086c4e30955 0x155c3e344af85c2 0x12fe28f8c3f0967)) (q (w 0x1eb41f6859500bd 0x17543bc82ab0f5e 0xe2c19d829118a2 0x155c07087a50f72) (w 0x174c3d9888f0f56 0xa4616783ec80bf 0x15bc03288bb0f5d 0x4fc1e687b713d2))) (q (q (w 0x1eac3d685d10bda 0x223c2ea817b0bae 0x174c3d987a90e7a 0x17943dc86850ef6) (w 0x186202fc05f0f4e 0x1a143d340658a36 0x17c19b83330ef6 0x315c3d9405f8bca)) (q (w 0xb6402f879d0ba6 0x1306184833b8f46 0x1ee426085d70091 0x122c0c482ee8093) (w 0x2fbc5448af7088a 0x195c47188cf0f5e 0x1a2402288d70dae 0x27ec3d586830d16)))) (q (q (q (w 0x4fc072872d031a 0x1ea409887a7065a 0x156402487a30ef6 0x17c3ce85d30f66) (w 0x182c3db404996be 0x72c16644c18f4e 0x1e9c09887ad0f72 0x1263bd80490642)) (q (w 0x1302166c2b71421 0x12602483350ba2 0x12402f80bd033d 0x174c26087b90722) (w 0x175417381070bea 0x2f63dc85f50982 0x5d446789e70f55 0xb645ba8c210d12))) (q (q (w 0x17543d680bd0f46 0x164402f872d0f3a 0x17d42e987b30982 0x1dec0c68b5e817b) (w 0x2212083c05f0f3a 0x1eac02484d38ada 0x174c3d980bd020e 0x268c09741078676)) (q (w 0x1bdc37c868d113a 0x15644d0850b0dda 0xf3426987aa8677 0x233c2ea85250f5a) (w 0x12409789a30d12 0x41c19d85910ab2 0x1cb42fa84c10f72 0x17c3ce85d30f66))))) (q (q (q (q (w 0x17b423b8006825f 0x8ec29980ad04fa 0x4bc0ed877912f2 0x2f408383910676) (w 0x1ecc39684c10f72 0x12402f879d0ba6 0x1e18484470bea 0x23dc1c682cb076d)) (q (w 0x12618f82f50316 0x17e00386070f69 0x15c04e40bd8f6e 0x1c6c46587190dae) (w 0x1c30687b480af 0x79c16e89bc820f 0x62e2ee87b6825f 0x23a20edc5f30ec1))) (q (q (w 0x1ed44d387230d1a 0x1e7213ec2db000e 0x17643d9827d01c2 0x26b43d285dd0f42) (w 0x1eca070c0070f6a 0x1a34293427d8bb2 0x1c3da89a70e46 0x26c2ee87a105b2)) (q (w 0x41c3ce80e10f4e 0x62e2fa818a820f 0x1a340838b7504f9 0x1c3da89a70e46) (w 0x340a083c18b0f42 0x1ecc2aa84650632 0x1a343dc83990bb2 0x269c38d89350e46)))) (q (q (q (w 0x41c3d180070f6a 0x1e0c587a101c2 0xdc2070c1d106d5 0x1c05e41078946) (w 0x3cc08e8010800f 0x180c08383628023 0x2fec06c838b10ca 0x3ce0e88414817b)) (q (w 0x1e003897b0f59 0x31ca083c3230fbd 0x8b208ec4d1084a 0x17c003418b8576) (w 0xcc419787bc800f 0x33c4295405f874a 0x1f0419487f884fb 0x33bc41e42bb8a56))) (q (q (w 0x1a16ec799112a 0xaa40a3430982c2 0x1e2197c4b70462 0x147a03cc2c103de) (w 0xbb42e587690f9e 0x158c431877703ee 0xcee487881101ba 0x264a1b1c5d31165)) (q (w 0x22a21b5c4cd01d6 0x174445a438d8ba6 0xc563098314882b 0x22cc2b1804b18f9) (w 0x22fc38d85f5082a 0x243c40880dd185a 0x17b4129856c884b 0xc84232c28f0ba6)))))) (q (q (q (q (q (w 0x21cc4678425146e 0x37461685070d12 0x325c429890f1022 0x174c1b588a8884b) (w 0x17540cf888d0a7e 0x204445a8a370b32 0x11de429831f121e 0x1224439881b112d)) (q (w 0x13c463e84850926 0x20442e888b31152 0x7bc23b85d9121e 0x10943cd890f1022) (w 0x22a2212cc9710a6 0x15b42e9825317d2 0x17c42228a37033e 0x206c41f889705b6))) (q (q (w 0xc7c0e784b706b2 0x22d4487881110a6 0x33426380c484a7 0x1114243894508b2) (w 0x14d437a889711c6 0x15fc55983cd0eba 0x5ec0cf85d31152 0x21cc429831f146e)) (q (w 0x20440f7824304a6 0x10940038161121e 0x22a2062cc9710a6 0x17642c288731502) (w 0x31642fd81cf1166 0xc7c003836d0ba2 0x243c40881ef018a 0x3162128c9710a6)))) (q (q (q (w 0x18401884c302f9 0x223407c843107b6 0x325c4298161018a 0x28da018c425000e) (w 0x21ca030c5db0baa 0x18944678ac108ca 0x7bc51b84a70d12 0x316160890f1022)) (q (w 0x6040e7c4c309cd 0xefc53680b1017e 0x3141b68c590772 0x2234072885302c2) (w 0x325c212800700c2 0x243c40880310f36 0x161456c88a8818b 0x17ec2ec85cb0e36))) (q (q (w 0xdb462c85f70096 0xc844598a370ac6 0x1e6c030888d018a 0x243c40881ef0062) (w 0x10940038c9710a6 0x225c2228d208063 0x243c40884850516 0x7dc2c88992818b)) (q (w 0x17b42e9853f1152 0x25ca129c90f1022 0x304c1c280ad0332 0x133412980c5107e) (w 0x1c2ea888d01d6 0x22d460a825b0642 0xc448788110ba2 0x24d459c833a818b))))) (q (q (q (q (w 0x2234391871b0d1a 0x17642ed85e71152 0x1e6c06e8a370ac6 0xc410d80e1000e) (w 0x314459860d10a6 0x17da129c90f1022 0x22a444681f70aba 0x1242ec85db0f36)) (q (w 0xb6c473890f1022 0x22cc30688530062 0xcee4878811018a 0x1e6c248840b146d) (w 0xcec41f80e104a6 0x314459860d10a6 0x21ca018c8290062 0x223c454888d08e2))) (q (q (w 0x28dc2e982910baa 0x204418e80050f36 0xc43ec8829121e 0x31645a8c15116a) (w 0x38630685d10001 0x20a4062819710a6 0x20a2062c0310fb2 0xaca070c03101c2)) (q (w 0x20fc16d85d30806 0x3743b382f5018a 0x243c4088a3f000e 0x38442980050f36) (w 0x65e41480310fb2 0x15842a4802f10e5 0x143cd831d0096 0x31f441480310fb2)))) (q (q (q (w 0x22cc55b88bf0e36 0x14003879b032e 0x20440708853147e 0xc43ec8829121e) (w 0x1a017c0c5107e 0x39424a825b01e2 0x15041e6879b08c6 0x223443986a9000a)) (q (w 0x17544478c151152 0x181c00085d3064a 0x31441f802f116a 0x243c40888630eee) (w 0xbe01887d91052 0x18f2018c56f0bd9 0x28440a6814700ce 0x3862188006818b))) (q (q (w 0x1a078c48909e1 0x348c1678ba5196e 0x243c408809b107e 0x169c17a4197805e) (w 0x42466c812084a7 0x21cc2448a6b112e 0x235c38d83df0bce 0xcc40cb8683117e)) (q (w 0x243c408885303a2 0x17644548555005e 0x48630685db111a 0x4600883dd140d) (w 0x22d2090c12111cd 0x22d20cbc6070bb6 0x74408b860704fe 0x1224306889710a6)))))))) (q (q (q (q (q (q (w 0x35544398a51096e 0xb6417488bf0e36 0x4843ec81ef005e 0x65c446890f1022) (w 0x15a41128aae84b7 0x18944de8489112e 0x1c6c6aa88730d12 0xbc16c82e9117e)) (q (w 0x204409087d903de 0xace0cb888d121e 0x22a2174c1211a01 0x96e17482b304b6) (w 0x5c4638293055d 0x11fc0bf8181013a 0x24a427084410986 0x183442984b703a2))) (q (q (w 0x7dc2c28a8110e6 0x176426d88a90bf6 0x1f64487881106a2 0x22d40cb888d0242) (w 0x45a00bc25b0c0e 0x225c42981d104fe 0x34ac24284890c1a 0x22d409087d9005e)) (q (w 0x5c00380eb0c0e 0x65c446890f1022 0x26aa00bca791152 0x22a2090c4a109b2) (w 0x96e2f28a370bb2 0x262a0cbc1971119 0x190c44b81090622 0xde41ff89f50e4e)))) (q (q (q (w 0x1c10d884b107e 0x239c17a81ff03da 0xb3c38c86f911ae 0x4c44298d2b0fb2) (w 0x1464106887303f6 0x1c8c346878d1676 0x232c49a877710c6 0x39424b804b0e36)) (q (w 0x96c2aa81970bee 0xbc16c80170f36 0x102210dc90f1022 0xde411787250ae2) (w 0xac443285b5072e 0x834439821b054a 0x1f6446b868d1196 0x1c6c0fd81ff05ea))) (q (q (w 0x214c69587190e46 0x39424b804b0bee 0x155447381970262 0x5c3cd825b0a2a) (w 0xbe443187770bca 0x243c408802f05b2 0x1f641998290802f 0x99c0fb81fb107e)) (q (w 0x22d42c884cd06d6 0x39400b88b30ba2 0x4c4429890f1022 0x86e00b8362832f) (w 0x5c45981970719 0x225c08684e0832f 0x21cc2638045051e 0x26840fb8acd1326))))) (q (q (q (q (w 0x1f6410d88a90b22 0x22cc072812d05f2 0x4c44298161002e 0x1a2c4718197000e) (w 0x204466a8689119e 0x3a086c02f121e 0x164424a8161879a 0x174c44788a910e6)) (q (w 0xbc66a810d0666 0x214c487881101ca 0x105409880171166 0x15b2086c0171166) (w 0xbc16c8c5f1842 0x1644487881110e6 0x30520cbc0171166 0x65c00b88b3033a))) (q (q (w 0x22cc20a810d0f36 0x5c459838d002e 0x6761828006832f 0xb3c34683bf196e) (w 0x15bc6a28bd30dee 0x204401782d912ca 0x22cc4298335121e 0x2dd2117c3cd002e)) (q (w 0x164411787d90856 0x67c2e988a9079a 0x182c429833503a2 0x22cc017890f1022) (w 0x65c086879b002e 0xbe00b88b3082a 0xbe01780611119 0x5c459830b0fb1)))) (q (q (q (w 0x21cc4b7810d805e 0x22cc10d88a90aae 0x2df20cbc02f002e 0x65c6898853051e) (w 0x86c454855710e6 0xbc29f810d00c2 0x1a00bc0171166 0x174446f402f81f2)) (q (w 0xb3c17a83be80c3 0x19c0638be681f3 0x65e0e28006821b 0x19ea057c335015d) (w 0x31c5f241c58842 0x8be0758cae8437 0x5a01dc1fb0075 0x974363425b8e26))) (q (q (w 0x9c40a8847884bb 0x1cbc1a283470bf2 0x5a0a8c5f10d3a 0x2e8c3e840bd817a) (w 0x82402e42918fae 0x26fc421405d87c6 0x5a104c815109a 0x10d400b40fb81f6)) (q (w 0xabe30180168527 0x285209fc13f1019 0x39424584450016 0xace30587988017) (w 0x142c2a283cd1719 0xc2e2a18b4c85d3 0xc460fd84911a35 0xd141a3827104d5)))))) (q (w 0x14342c6851e84d7 0xd8e0e88a528677 0xe1625284ad1369 0x1b8c5bc84891379) (w 0xe363fb881d103e 0x1eec49313a5 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136351723749416),(1,544996034964021289),(2,106115154387097),(3,1277980),(5,37782916774056083151298585),(6,940937193163728710173769506836),(7,765079589112872284153543426068),(8,8449577170191120539750),(11,254),(14,122060287901856),(15,20771236185315939186819436293623324678),(16,933438225419107352476486238214),(17,7084238822330750910504),(18,129659803073003585993244677),(19,8560118005452541960325),(20,900812295524974729),(21,125357748953225),(22,4340913555048982131126227610738821),(23,117108257234972),(24,1121515066820468838),(25,905329640255856742),(26,38552236802006370351273850346902003848),(27,309521885785477477703784570905),(28,623980117481228583114309500973),(29,37782658501623551048917021),(33,255046176606004387959802241049),(34,75263565276285953167786086),(35,118211795820646),(36,1139516820878991404),(37,1693419987324805145),(40,255046176605927825665819869190),(43,62643946521309023130190055091924033621),(44,9740205143287027277828),(45,9740205152083120300036),(46,56825786176067840299278380),(47,869296443176157224),(48,16711123028),(50,2048686794073968760013257003106310),(53,70125113921492577663877265),(55,495233748711197223085636001940),(56,900812294652502148),(60,11068393250537116868637),(62,76171514163677233965932569),(63,1026937276159164516),(64,7969822186296535294088),(65,86321394720812),(66,75263602088697211659649160),(67,1391678812290981913),(68,85771370397741),(71,844301706370777174356961468422),(72,533582691800652605362970338405357566803974),(75,36573990994972750305927209),(76,1396168114978594847),(77,1139516821147558041),(78,11678236816),(83,28319894875150207070679122471971175489453024133124),(85,8782738975627823879986247888961553),(86,106115557187628),(87,1121502422637944876),(90,127554489729095),(93,11437445226701668032534),(94,106115490078764),(98,65288783485263501212197012),(99,7969822190145161552008),(101,117658147291287),(103,84628054391810127288229896),(104,169328347652115),(105,84628054382817221684649992),(108,102816082649132),(109,84628054184646193965113349),(112,14832803868),(113,7221379649562506678158899602989061),(120,4464566977234536407085),(121,1148524019999514668),(124,9334921797191528087596),(125,190),(126,16979787800),(128,9187347847900856434841),(129,36573991003988744445796397),(130,250090185208498719257721511942),(131,8006711179641628074133),(134,534854781291855228594036088977),(139,120960776331424),(140,69288544831580892699687180014222254086),(142,54500498020119176809791464665912983580),(144,93700311277768389920481333),(146,7932969247590541803664),(147,819742003801809042),(148,8449433037409784758374),(149,963870386419851410),(151,4464580488581026750499),(152,5704785945),(155,46524764862987405681015556848033628166),(157,7121289990349184565292),(158,108205613125040442461454437),(159,12080578612),(168,571695147480755868290649956702293539815430),(169,2150123604822501335320604474130436),(170,3501320452976240419227020895364778458119012358),(173,1044953324540182630),(176,765079589112872284153543467028),(177,136902688121001),(182,841883854731547916005938503693),(184,26599504347338682325344261),(185,10478746006902391676948),(186,1121506821087109222),(189,16711884953),(195,84628054148616846921859080),(196,10330573032681254363156),(197,88859811120687601754103842),(198,3726625148993387438105),(199,37782141979266044318375961),(200,2324550989006577524742),(201,8458074320261191875940989834305542),(202,999917877955133584),(203,10805780508),(204,7121298999747529728151),(205,17114341559),(206,106115556016156),(207,136904768422041),(209,9187478457786534404240),(210,14430150806),(211,100616656592982),(213,14623272733741161817499998948916699161),(214,999920077985022105),(215,16040444007),(216,13903864545800483934175238),(218,19344510362924130062434310),(220,10805829789),(221,999917878022512785),(222,10805829785),(223,12953329823),(224,36573990994972750305992729),(226,164384102514754),(228,11678261405),(229,16711885013),(230,7674714822310257369228),(231,120960239009947),(232,12953329817),(233,12953329809),(234,89464975092333711976595481),(235,36573843348948271598116889),(237,15237492545575058890802),(238,1022569000003632902621381337123),(239,36573843380488864299982873),(240,94019519832167),(241,1783494180170465346),(244,1135006070264569908),(245,269901456376331069369736019972),(248,10920940890739064381445),(256,138553834045524),(257,122060287942816),(258,15237276347502231412762),(260,4624884623683449429020913153941526),(261,125905424130092),(262,462835196744735681193451219504519966826502),(263,11437373174605322534943),(264,7969822195092963901585),(265,11400583292892121530416),(266,1026919682362613805),(267,1026913085091373101),(268,107598382910851808959569965),(269,4381530368342878068671140659863688),(273,15384967403578830790681),(275,1148524020469407897),(277,10847144907794593128457),(278,10847144912193109418018),(279,11363649259700249534493),(280,7416460413524660879496),(282,96218610196582),(283,100616656707686),(284,855785096552505507),(285,100616522457190),(286,100617059360870),(287,12544200349122673844244),(288,3991974965117418985082538755479856008296185860),(290,10920940890739064471560),(291,999917328736526496),(297,1139541013155029181),(298,140202162593985),(299,136347495350312),(300,1396207697397194774),(301,12819292304),(302,38094356418386121391266464008839323399808302161926),(306,11400556236655512813576),(307,4612172457768638652436),(308,60755311598653848641806438),(309,3501383071578177821898116451357111458084290566),(316,1391642524984328214),(317,118761685852262),(318,11364032074464669016093),(319,2072797),(321,3311830821111945569534510211553012371570237446),(325,16711885015),(326,869298640253304876),(327,16711885001),(328,107603696131628227092611108),(329,223),(330,89464347776934416151158801),(331,70126146975193350909665413),(332,8707709976288884260908),(334,11363649242107526488089),(335,20771236175412418429783007280524140550),(338,11364221272378262659097),(340,7121289990347640987785),(342,57430913249740898260287591),(343,1818814),(344,106115422871596),(345,138548666179608),(349,58337533818422737926160413),(351,869297544769233077),(355,106115557138476),(356,477433792404406302),(357,106114751782956),(358,131404458631321),(359,106114751733804),(360,103916399468588),(361,106114751537196),(363,797232802831663149),(366,767598994579615708725048229943),(369,14227767348),(372,267426182052135882470611034182),(375,6896281737245131670415812564598804),(378,139101174472748),(381,26297272838396777641426969),(386,106115556941868),(387,3456909541808766084312813706835200330976124978),(388,12953329692),(389,4464598511229095051300),(392,299614134341569300239569231897),(393,138550545686580),(394,1814552551650929006536694997817559473934467972803221045252),(396,139100906020908),(397,31133566489239492302675988),(407,60755643725625463669989524),(413,13134563722822712401956),(416,122060287508573),(417,2408730958509805123336892253019947327749169172),(420,9298010295745849294893),(424,139100905775148),(427,58337459959424590225145900),(430,846779546565206060),(431,66497856761725583470239788),(433,869298093988061337),(436,77076142290409763254698028),(437,309517654655852341339250524189),(439,93700938467066896045236277),(440,106114751643692),(441,954868686333870134),(442,57728051781671),(443,105556404969513),(445,2398342472200383283220),(446,26297272838392929216307208),(449,122060555944025),(450,14429708441),(451,3813566278777713033836862957217107513436184582),(452,13208945226495367635042),(454,35561149218651181134845181369965264941),(455,9187347846801814454316),(459,5030515483991691649145728937426988),(467,114861087508175737261236260),(474,36573732614440633812492313),(481,869299193835233324),(482,614087176153292867860114899030),(483,15938473325626191806500),(485,32040260790891270690193414),(487,3726625148993790189613),(491,11953868503918762827780),(492,11953940561512800755716),(493,14564368537),(494,36573142318626976370630697),(495,206716306890825),(496,125357748953229),(497,97318121750572),(500,97318054649901),(501,179227241021511),(502,869297544769175596),(503,118210990497894),(504,14362935495),(505,13423403111),(506,14362927207),(510,10201563160),(512,74961407666921881294012561),(515,1071974373085733030),(517,9334597485785984270361),(520,1697903792454279197),(523,267426182052135883570458206230),(525,9408708775686396182572),(526,113646111278113117482590272),(527,15369502841),(529,3099417835540070924292),(531,13134550210374026240036),(532,5050775599488936039954175373156388),(534,14499591243684718878724),(537,17114587351),(539,7464832938897479922142870482845742),(541,1135023664531472449),(543,881516071277998931781018525716),(544,14027399313),(547,2039860),(548,12617996333166656675859),(552,5111783778944031715052418071437385),(557,139101106339892),(565,1764780104669363918892026678157318),(568,37782658488106155097038873),(569,1540282755513507847),(575,1826975),(577,309511609325629358112036331545),(590,14564384981),(591,131403519107230),(592,14564384969),(594,14564384921),(596,7969862727489610219665),(597,3468379745757912539161),(598,14967038111),(599,6287710403957730669167905689698308),(600,14966988961),(601,900812291498090536),(602,14832836817),(603,14564270233),(604,14967054545),(605,7859182271293690118280),(607,107601777399995598174437412),(617,136902688047206),(618,1810645),(619,1810589),(620,1827031),(622,120960776274080),(623,122060556402833),(624,122060556402848),(626,299612924825390811113144598553),(627,122060556337312),(630,13134536690777708732461),(631,3800484175185682210836),(632,544991086155046957),(634,140202497794205),(636,37782769240638636752740393),(637,990906280721260697),(640,16040583271),(642,7969898772232433442952),(643,2693463350283608498201),(661,837725059920863261),(664,131407277514854),(665,131407277252710),(666,9187528005630316191846),(667,130857454583910),(668,130857454321766),(669,127556637737062),(670,130855172620390),(675,210471871530302691900901326873),(693,128108473950310),(694,136904835670118),(695,136904835407974),(696,128106594902118),(702,1117020815994716263),(703,1049464070926041191),(705,12618577305764924923977),(721,14610105065593773359110),(723,15906668589),(727,8449514108801221181593),(728,140203772993638),(733,32644797613786118465593414),(734,36573843362473366077866004),(743,9150539907251877355541),(763,36573843348944972861964313),(775,7969961814929762885780),(776,213862125764674),(777,14499438098204019703812),(778,14647012050793696116740),(779,163424709428498568361369796612),(780,1783450743219552262),(781,12544182333624451440660),(782,15089733908562725355524),(783,1841997538375368710),(784,36573843421020160629440532),(785,93394131737694472273362980),(786,3481897),(787,188180789725234124029280960516),(788,3514653),(789,3547417),(792,3252489),(793,3318025),(795,14315015690164528848900),(796,3166831053069703132748883200831401373210902534),(799,124824616366432827151122451),(800,1765436344710070278),(803,302088503152099492075334344726),(808,391859898503299079),(811,3514649),(812,37783433332437439970910249),(814,216061149020226),(815,3547421),(816,6308044813994540255788253755678740),(819,3481969),(821,3186983),(826,163424709612943488351884935172),(828,3547433),(831,3481901),(832,3547437),(834,8053596185),(838,3547445),(839,217894071489092187435565219848),(843,3547447),(844,3383611),(845,3416379),(848,954846687443263509),(852,1121506270660337766),(853,3252549),(857,56494238589367620699950238495420882950),(860,3514697),(861,3514711),(862,855784545856987280),(863,36573843362455771744149545),(865,954873080286224409),(867,59157542131308132142980326755477463046),(868,51343216404663848929828644010869293062),(870,2535568626033715974157837093077012),(871,3449173),(873,396363501016621075),(875,3383639),(881,102266795630643),(883,408356786424695808316473282158346184556548),(884,1026909785281298532),(888,3449189),(892,3383655),(902,864780198695960640),(903,1860053722890649650),(904,1116981777828708472),(906,1134996176338190460),(907,118790096327347689904160804),(914,1396149973036736550),(915,1396149973036736534),(917,3416445),(923,562166743030464524734323716443822037712900),(925,972895730502123622),(927,1026913082406707240),(929,32039338422149743168847878),(932,1031442525658071142),(940,6004209801807637843031943939432484),(941,6287710403957583072697317876432900),(942,869295343665283174),(946,36573843362473364265803805),(947,106115490046121),(948,14647012061241271173124),(950,732932442902969873816969617444),(952,1010261835289832953430967541780),(956,140203706032315),(962,3726688201035088969732),(969,32039338422143145293692932),(984,51508923621792879963710693824400588804),(996,32039338422151393174601734),(1001,125355600715879),(1011,14457078617451429223563482547464863750),(1024,163421989087109479419942584324),(1027,14228562004),(1033,32039633615105215064195076),(1040,7896161293195117494297),(1048,36573843421021808689061933),(1052,207261498900500),(1053,12483231802),(1074,12953436321),(1082,995414279334731878),(1085,869299194305093801),(1086,761200156045508710),(1087,7121298997547499782302),(1095,136902688047273),(1103,15237573608719084118071),(1104,136904097587398),(1105,37782658434051964116738073),(1115,846844682090604492249562013718),(1119,3416373),(1120,3088693),(1121,841835800705053561331783376916),(1122,3449141),(1125,3416405),(1126,169328482099220),(1127,3481957),(1129,4538385488073688784932),(1131,3383607),(1136,169328750534676),(1137,3514709),(1138,37782916774040687840886804),(1142,169882667515992),(1145,1387164214124494893),(1150,7896107249999589056584),(1155,1071982616738316390),(1156,128106528039079),(1160,12147720276),(1161,36573991008492346287743012),(1162,1026909235994984512),(1165,833258850064728128),(1168,13134536690777708666921),(1170,32642952709671524061315084),(1171,14020088513050138288157),(1173,12544177830023884120084),(1174,12544330953511867547668),(1178,3416421),(1179,106114751733918),(1180,126035128777207018860814356),(1187,250090487513794652300986621972),(1188,89464348029135995418124293),(1193,1387138925356941332),(1194,2535568626940742411777438338326564),(1195,7221379649562506696173298448048133),(1196,32644797613785568709779494),(1197,1121505171148709990),(1198,11806208973589176516640),(1199,3088681),(1200,138555109081153),(1201,869297544702009446),(1203,196266382622740),(1205,103366643630143),(1206,30528623955077411402825733),(1207,136902687924377),(1210,8560118009301034098824),(1214,7121271974842505527324),(1216,8322482228),(1219,7416419872882147139732),(1221,118210990096486),(1223,1387141124380196884),(1226,9150611980239077974053),(1227,196266382737444),(1228,32644797613767974376046633),(1230,12617996333166656921622),(1232,13134644787066249322537),(1233,169328750534692),(1245,1387155418031357977),(1246,4464580488581026824228),(1249,69217792367483099657945190),(1250,4624864813620432626024280010244137),(1251,1031433177661751398),(1253,1387141124380270633),(1254,126035128867289459990429732),(1259,102761941677051505598177305),(1261,84627943648301887787311124),(1262,3136225745947647483926),(1263,990910678767501457),(1264,1121500773102174361),(1265,30528587061584316315639828),(1267,13134568224771998818340),(1268,136904835653801),(1270,8191327264457543041126),(1273,13208413752811003355206),(1274,11437373172956055093273),(1275,999917878022185105),(1276,101167350997015),(1277,11363649243207575085076),(1279,169328482099236),(1280,534855083523274103454310801556),(1281,136351589531732),(1282,139103523274797),(1285,37782916828106975730884644),(1286,1121524407165583400),(1287,1396146124611698710),(1288,11678261401),(1292,8322482276),(1299,614075690251206369365896134758),(1300,12617969311019002544150),(1302,140202162692294),(1303,881516070503235680685217390612),(1308,1387138925357015081),(1309,1026913077574344741),(1310,37782916828106975730901028),(1317,12544200349122673451028),(1318,257507548283359593711190442004),(1319,250090185208498718157673103389),(1320,4464566977782278955049),(1324,11437445230550093045801),(1326,9150314727822211350612),(1328,869299193969320086),(1330,1693419987123380249),(1331,7121289990349184696464),(1332,8412471985915394564120),(1333,7416419872882147139734),(1337,10920801279150615986201),(1342,6789194545579406163977),(1343,455615435660289574526656888980),(1344,4464598510128509558820),(1347,119997251088368065889599494),(1348,12617996332616766644249),(1353,2548021),(1354,279253417023684628),(1356,1396220897979195445),(1357,117659959255191),(1358,1396148323769245737),(1359,89464237222574612355031048),(1361,109959485259848),(1365,102762089264516543759458309),(1367,10920940895137379459110),(1370,1387155418031472665),(1371,1387141124380139545),(1373,90673421170501635002310673),(1374,124824727087445609443172371),(1376,10920801280799883427865),(1377,139102986403949),(1378,25691703047370651400871958),(1380,16979525732),(1381,9335169495721661759640),(1386,1531272257522393108),(1387,59155351866307656331000883736912609316),(1390,36573991003988746660323369),(1391,107605761626497342771732516),(1393,13134568225872584024105),(1395,1261056275853246471),(1396,1603406818917769252),(1397,28413151358217949832331284),(1401,7121289990348245041297),(1402,1031433178601300070),(1403,1603340298196131876),(1404,7822230220408129495172),(1405,1387155418434150425),(1406,732917934022602852660830085156),(1407,1387164214258737197),(1410,92367299215400),(1412,227057338966066),(1414,14647165196274395291652),(1418,102262634897459),(1419,463926290916220973),(1420,13134568226422339739683),(1426,84628054184644544429195281),(1428,1396148323769114649),(1429,138550612820068),(1431,89464348029139843910148101),(1434,12618117933655130808342),(1437,7221379650771543236786418746949652),(1440,15052993565896005427204),(1444,13134563722822712401961),(1447,855784545856962662),(1448,14056833363716612964420),(1451,85837127659277656353087508),(1457,13134644787066249257001),(1463,680077632284827668),(1464,463926290647719977),(1466,1387164214258737193),(1467,1607831799772512281),(1471,49185817300126573193436243843571064870),(1472,12617996333166656921670),(1473,4381530368342877992108847482986632),(1474,4612140911130032021512),(1476,7969822186295729070103),(1480,136900472963112),(1484,13134644787616005259300),(1489,1603350193733672996),(1493,107598382910851808959569961),(1495,1387138925356883993),(1497,31133566489239492302708761),(1499,65288746528717261757423752),(1507,309521886043736399437541646361),(1511,101167352037535),(1512,7121204404911619604625),(1513,463926290513543213),(1514,1603338098971156525),(1515,7121294491744822140980),(1521,107598235323386771469148165),(1526,302086991478316143573624832025),(1527,11437373172956055117849),(1528,37782658519623655907237908),(1530,84628054184644544429211665),(1531,11363649245406598373396),(1532,7221379654700699738004498948890644),(1534,2068969203979851894350259825983492),(1536,6247281772059056059876542721064980),(1538,125357748199465),(1539,75263602228335191608819848),(1540,1135043460841013357),(1547,495231025565569714135125794841),(1548,13134644785965663854597),(1549,8412670144302153113621),(1551,463926290647785517),(1552,3984960646211776692265),(1554,90673421260580225223573545),(1558,1387137825308483604),(1561,12618036868861838139465),(1562,3210116308882340356121),(1563,3813566279774654318039936206666412908846563332),(1566,89464348029142593159110664),(1567,13134568224772870971428),(1568,564565343267803087557919940633),(1570,11400839995867630174216),(1575,16980353052),(1576,17114521790),(1581,869299193969549478),(1584,623990696393527666154492207129),(1588,139101106634816),(1589,13909313461468149473316),(1592,125357748330601),(1599,905319193217540233),(1603,17114710231),(1604,99139628415845147576139784),(1614,9298028311789867204636),(1617,9150400301163202388088),(1620,90170892574759),(1622,36573732614437335076208665),(1624,982954919705807997295122317321),(1626,107598235323386772274356229),(1627,1387155418165714973),(1630,11363649259700249575429),(1631,15237560100670256332850),(1633,13134568225872583958569),(1635,102762421305909871135793181),(1639,1603340847951945795),(1640,12544240881519320178708),(1641,12544457061998149673033),(1642,1387155418165714969),(1643,12618253038345417039942),(1647,534852968530387177594783252633),(1648,1333121018059104294),(1649,136352327770176),(1652,30528587061584316315639837),(1654,2287643992258494275606),(1657,14295760960),(1661,1387155418031357981),(1662,99513856237609),(1675,139102583193686),(1676,614076294935477124259111960726),(1677,36573991008492346287759396),(1681,1387164214527172653),(1684,1693419987123503145),(1685,36573732681992429199761428),(1687,13577880057941779415088),(1690,3210012722242485723161),(1692,136352327770232),(1693,138555109671032),(1694,138552760860792),(1697,7951551346449181425285271998636051),(1700,37887379405293939354674200972111290504),(1706,1693419986049638441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28021ffc8ed0549 0x7aa201ca11094a 0x24d412e41eb83fa 0x1e4a12ec4931196) (w 0x5bc143827304ea 0x331c22c80e901ae 0x1bd434088e3125a 0xf3424985250dee)) (q (w 0x2d3c68c40e9888a 0x21e04389ba82df 0xa1e06f80dd1005 0x1ffa204c4971041) (w 0x26ea20ac80917f2 0x1f2a210c4151476 0x24d42108803185a 0x1c8c38d868d1196))) (q (q (w 0x108636182870bce 0x1096264859d0bf1 0x9da0d6c4d90359 0xee20e2c345038a) (w 0xdaa13bc32b06aa 0x174c3c787950ab2 0xccc43f43558efa 0x10c62b186be8857)) (q (w 0x10d62aa85df114d 0x5a21dc43b10a1 0x176c3614463945a 0x1194303887088cb) (w 0x11de26b800688cb 0x1a3a14ec29d027d 0x4442458ac50492 0x92616c837501ca)))) (q (q (q (w 0xc16003830502fd 0x1e5223cc31f0461 0x1a404044a38ab2 0x60e0c180068103) (w 0x5a040c4b70101 0x3cc00b43998732 0x22c4305884f01e7 0x95444844a78bba)) (q (w 0xf7c426886d0912 0x22fc38d860d0bce 0x106a12ac809196e 0x10c419e807f06a2) (w 0x7242708485094a 0x31446438433056e 0xb6417c82430bca 0x954003827f1012))) (q (q (w 0x213203fc563110e 0xd7c48a84f506d2 0xbac0668c1b0c1a 0x10c439183510d1a) (w 0x1fc44884890bce 0xb642b18255000e 0x5c443827f1012 0x9563bc801680ff)) (q (w 0x5a1afc0dd1859 0xb6c5844227844e 0x182c03043698be2 0x2a52030c60d1112) (w 0x67a20dc109019a 0xb440034431866e 0x104507874a85a3 0x66c00b403f807e))))) (q (q (q (q (w 0x316c0cc830e8083 0x3543c94199862e 0x181c45340d581ce 0xc3e30686848337) (w 0xfc20e4c1c9000d 0x10ce0d38af508d2 0x2122051c0a30361 0x211a0d8c7fb0622)) (q (w 0x2cc221406180c2 0x119624c84648887 0x3272253c5d7094d 0x125455544c185ea) (w 0x135e25b89f689a3 0x24e215fc317057d 0xb940ee44db81d6 0xb96243841683bb))) (q (q (w 0x204a021c18d0085 0xc8c06244178782 0xb6002802c818b 0x2f1a047c48b011d) (w 0x124427244e98916 0x13ae24988c289cb 0xd2028c13100a1 0x1244205403580d2)) (q (w 0x102e098846a80d3 0x4fa0c9c4870325 0x4c43304415882a 0x13ce09887e688d7) (w 0xbba09bcae7026d 0x172412042ef95aa 0x11ce2398c368483 0xc1a053c1f7014d)))) (q (q (q (w 0x122c0d543078752 0x15e50880568357 0x5a1c8c391002d 0x16c400b438b8716) (w 0xe861d0801689eb 0x5a1cfc39f002d 0xe5400b43938726 0xe761ce8016872b)) (q (w 0x5a1cdc39b002d 0x180400b44f78c0a 0x5e2ff801689fb 0x1a0bbc177000d) (w 0x55c003415d82ba 0x5660ac800682af 0x1a0afc15f000d 0x3bc00340f781ee))) (q (q (w 0xd961b2800681df 0x1a1b6c36d000d 0xd84003435986b2 0x70e0e1800686c3) (w 0x1a0e3c1c7000d 0x3d4003417982f2 0x20e041800681eb 0x1a0dbc1b7000d)) (q (w 0xd4400341b98372 0x5fe0bf800686a3 0x1a0bec17d000d 0x59c0b240078302) (w 0x2260b3808882cb 0x60a0b3c1670691 0x6e404e41818886 0xaba0dcc4e109be)))))) (q (q (q (q (q (w 0xe7c04e43498742 0x136445044ff8d7a 0x5c28082ae8a07 0xde427182ae8a03) (w 0x11dc14984c48a13 0x15041c4450d82be 0x170c1b78503002e 0x2c493884909b2)) (q (w 0x1e1c46b86f90e5e 0x13344b78683118a 0x175c3fd80eb119a 0x21342e888510b22) (w 0x136428043898ba6 0x1a0c42488d706de 0x1e1c0728cd509e6 0x1434415875312de))) (q (q (w 0xe262eb87fb0712 0xe2440a8325111d 0x17b44f4847a8713 0xc9423dc28b09b2) (w 0xfc418d895a89e7 0x1fec07284f31092 0x21341c488430bae 0x27e44ac431b8ba6)) (q (w 0xc942c8895b05ca 0x14362e8885089e7 0x8c23483f109e6 0x90c40a831b0f0e) (w 0xe2442185d3109a 0x8a421e80648637 0x25641748113022a 0x121c21483e705ca)))) (q (q (q (w 0x16440bd803100cb 0x4143c385d110a2 0x1fec42087531092 0x210c2e9884d0bae) (w 0x17b2018c31b0712 0x8a6018856f0516 0xc411483f30a05 0x27a428140318712)) (q (w 0x1c9c0c481368453 0x3c66a41898cea 0x12542e888510b22 0xc448d878701ca) (w 0x210c1e685570636 0x17942e9884d0712 0x2eaa007c5d70ff6 0x1fec0fb80e512ce))) (q (q (w 0x175c00787c30ab2 0x1fec0fb8b768063 0xb962eb800f0f86 0x14ec176804d1889) (w 0x15b41f785cb0832 0x15641728ae3187e 0x210c14780e503ee 0x3c3fd87c3031a)) (q (w 0xb9601883c90bae 0x30fc38b8d430f09 0x1a2436b88cf15c6 0x6340fb85590d06) (w 0x212417882e98916 0xc41ea83d305ca 0x3940fb88410ea6 0x3c3e185d70ff6))))) (q (q (q (q (w 0xc42c8850c8063 0x210c4cb89e68063 0xb64428859103ee 0x1e14229844885cb) (w 0x2e6460c84e31092 0x233c270836f187e 0x131c26488d70dae 0x2dd431186830d12)) (q (w 0x1d4c193881505ca 0x7dc1b5819702f6 0x21442c885d70ff6 0x3c3e185590ba2) (w 0x2052176c0310f0e 0x3222172c7fb05ca 0x131c0a684dd009a 0x121c6688459019a))) (q (q (w 0xb9429a8849088a 0x279c37a86b911c6 0x17b42b68843079a 0xdac0cb817b05da) (w 0x16442eb87fb03ee 0x1f0c2ac85d110a2 0xb960188787001e 0x271410481911331)) (q (w 0x17b419389a3102a 0x7dc28a87530afe 0x1644018878702f6 0xb944d086f70d1a) (w 0x3c3e185d70ff6 0x29a0c8c5d110a2 0x1d4c40a82d9197a 0x3d40a642098ff6)))) (q (q (q (w 0xe7c11c406380c6 0x46c08f8cdf0e1a 0x51c1fa8413081e 0xd4a11cc60f029a) (w 0xab4186817703c2 0x3344c7882b0732 0xc9c2f680630472 0x19e40c883f70412)) (q (w 0x1bb437b88d70d1a 0xdac0cb82e51342 0x15642e888510b22 0x1f0c2eb87fb03ee) (w 0xc43c3817b001e 0x3c2e9884c801f 0x1540c389da801f 0x177c0304031892a))) (q (q (w 0xbc070846682ef 0x6461cc84fc830f 0x25520f0c2930a01 0x265c5d5420983ee) (w 0x87413c423983ee 0x17540304279919a 0x176c030400f801e 0x179c4288489055b)) (q (w 0xbc445f871b0c0e 0xb96007884f0ac6 0x2134007841f109d 0xb9617282ed83ee) (w 0x11f218dc1f718d1 0x1c6c2f384d9090a 0x48c17682f1117e 0x213c2b182e51092))))))) (q (q (q (q (q (q (w 0xde45b74123801e 0x210c26c82af13da 0x1c6c2448d551092 0x3c42788cd117e) (w 0x21442f382ad090a 0x233445f86070e36 0x213c2b18123102a 0xa4c1c14123801e)) (q (w 0xd442fd85851a36 0xb96627800f109e 0x122427084d91091 0xbb6007884f090a) (w 0x107c42684f105c9 0x2144627831b05da 0x18407581970c0e 0x213c2b1812319e6))) (q (q (w 0x11c4244123801e 0x213c24b8176808f 0x2d020bbc787001e 0x173430e845d0c36) (w 0x3944dd8ab503ea 0x158c42740d181a2 0x136c42841f5801e 0xc405585d90366)) (q (w 0x34440a866313b6 0x18ac4658cd5150e 0x179c391871b0d1a 0x18407281f5025e) (w 0x1e1c42788410ea6 0x145400782e7067e 0x177c121812302ee 0x2f8c14d8bfc8157)))) (q (q (q (w 0x19e449a8c3d03aa 0x294409785cb05be 0x32b402a87230e36 0x21043a9841d0932) (w 0x213c2ae81230f0e 0x2ac42681f7001e 0x179c248804681a3 0x213c3a9844b0042)) (q (w 0x182010c843001e 0x7dc0688021010e 0x1e1c055884d0aba 0x86007884f0246) (w 0x338a023c083000d 0x70c1df4087801e 0x313c2fd40ab8662 0xe4415740d186da))) (q (q (w 0x4be23e83f08247 0x4aa0bbc41505c5 0x4ae0a68143094a 0x50e1ca83930139) (w 0x6ce1848365077d 0xa7a0eac0670285 0x25c43841f5879a 0x25e45887d7114e)) (q (w 0x37c38d88cb09d5 0x22c445388710bce 0xb84272429b8f32 0xb7e0fd8a3c853f) (w 0x2132172c4d9002d 0x843e1431b8c1a 0xcfe3788ade8043 0xd4e39a872f0d1a))))) (q (q (q (q (w 0x27ca19fc8c5067d 0x136400e436f8b52 0x61c1f081828707 0x20f44b188268713) (w 0x8aa1f0c2db05b2 0xc0c35382a30cd6 0x1a3434b83d912a6 0x28a41be86df02e2)) (q (w 0x394222811105f6 0x23c30d892d016a 0x804248844501ca 0x214401983e1104e) (w 0x1e642f0880f061e 0x22542b187d70ee6 0x14fc2b0887102b6 0x5c62a48555114e))) (q (q (w 0x9a401382070e29 0x31c066810904f2 0xcc40e8823114d6 0x1b40948827096e) (w 0x31e3068850804f 0x14fc013c80f004e 0x229c2b187d70a92 0x17842b088710aaa)) (q (w 0x2caa103c555114e 0x186c216422b8aaa 0x222c317844513ae 0x6405285df00b6) (w 0x229c3478953026a 0x1a4446588bf05b2 0x44450786950cae 0x39421a888a8033)))) (q (q (q (w 0x8ac40782070f32 0x66248801880b7 0x6444a84a104f5 0x209c115880f00b6) (w 0x1e640b8821d046e 0x15843eb8871040e 0x662aa85490ac6 0x235c50785e1101d)) (q (w 0x42402dc04b0e32 0x8742ef873b1116 0x8dc41380110f32 0x4645380190942) (w 0x9a02dc05b0f31 0x802013c5770bc2 0x9c3cc811100b6 0x8dc4138011112a))) (q (q (w 0x1f5c4388019043a 0x2d45144011914e 0x4442f387190dae 0x222c21d8033104e) (w 0x643cc84910bbe 0x21c42bb815b112a 0x335c0a240278fae 0x65c4e380cd07ca)) (q (w 0x1a3425b8cb7119a 0x179c38c87230dae 0x222c413880f0912 0x177c03681290b5e) (w 0x440ad8895004e 0x21c445385770032 0x3641a640118fae 0xce1c883bc804f)))))) (q (q (q (q (q (w 0x13f41de84f505ad 0x29944af8a9e80b7 0x155c43740a580aa 0x49a05acc71114a) (w 0x136415740d9830a 0x4d623f8936824f 0xd3a0adc39109f9 0x9a0abc2d102ae)) (q (w 0xe740ab40278736 0x5c6252838282af 0x22920c2c39f0619 0x74c57942018636) (w 0x8ae30388a4840f 0xb2c43242318bae 0x50a134c3b70772 0x9ee1df827985a6))) (q (q (w 0x6dc0e3837114cd 0xe440cc413b8276 0xa8e26c81ba8333 0xdc404e81c70775) (w 0xb2e1b2802702ae 0xdc416bc47f055d 0x74419742fb8776 0xa605b80288637)) (q (w 0x8c611885dd114d 0x11042428c710bcd 0xeb40a184e709c2 0x22fc38d8293055e) (w 0x104411432f996e 0x221c50c832f06fb 0x202413f85db0bf6 0xcbe06885f50462)))) (q (q (q (w 0xaba047c08f1495 0xa4c27043838716 0xaba1cec4b70737 0x7440d643d98286) (w 0x1fc56441ad84fe 0x176c3e880491046 0x23341be40498462 0x158c02587230d1a)) (q (w 0x1243ca8c1b1592 0x8c440485db110e 0x101c29e40498fa2 0x1242d3832e8097) (w 0x1fe072808e8093 0x26004828100b9 0x43c30f8771068d 0x27c102869911c6))) (q (q (w 0x1a0c3458a95106e 0xde41c58143029e 0xa4c15784c5119a 0x9fc4438c1b092e) (w 0x1e5442e876b0bb6 0x208c16c8ac9044e 0x8c440480490ece 0x17627a88648093)) (q (w 0x1260248253065d 0x124426860d1591 0xd842d385fa8093 0xe2c17d408f989e) (w 0xb444268309040b 0x12430588a684a7 0x1202129c2530503 0x136452c89ed025e))))) (q (q (q (q (w 0x224408488d70516 0x2bec20589dd0d06 0xcd419987950fa2 0x1dac1ca8371077e) (w 0xe3c41182311012 0x221c1bc819d0612 0x224425682ae825f 0xcd41b887950816)) (q (w 0x1dac09782690776 0xe3c41182311012 0x1754443819d0612 0xa04426412f906e) (w 0x2294129812f065f 0x66e024819a825f 0x3841ed802f0711 0x4be0cd812e84a7))) (q (q (w 0x3841bec3db0735 0xefc13c83b88713 0x9e60ce81c3066a 0xe3e0ce83210275) (w 0x1f4451d82651471 0xe2132c2311012 0x99425482610286 0x14fc02682a906b2)) (q (w 0x5ec0cf814d028e 0x70c09780490462 0x229c115884d066a 0xa120a3c8230092) (w 0x8541608aaf1952 0x8c440487d11476 0x53602488a70b32 0x140c27085831121)))) (q (q (q (w 0x15bc4f4817910da 0x14fc0a6822712de 0x4bc19a817b033e 0x3d407786e90386) (w 0x1a0c36b822b109a 0x2334344867f0c4a 0x202402488a7019a 0x221c41181470462)) (q (w 0x70c1c441478502 0x5342ea8200829b 0xd641a64147828e 0x45c448414d8716) (w 0x20dc133840b098e 0x21b4137828f029a 0x28ec1608547050a 0x2134184876b0fa2))) (q (q (w 0x1a2433f8c1b061e 0x202416c8887156a 0x4bc2cc87950462 0xee2100c049114e) (w 0x856184838b06b2 0x102c448828b022d 0x342638215106e 0xccc447886d092a)) (q (w 0xc243b585990402 0x238c60d830f109a 0x2ad4462872f0d16 0x229c09782d9110e) (w 0x1e5411888090092 0x45e02488a70456 0x12445385d50455 0x66e0cd88a48403)))))))) (q (q (q (q (q (q (q (w 0x208c0a38201022d 0xc240bd839a822f 0x17b429f8afc828f 0x1e54560886d051e) (w 0x1cbc2fc84c7028e 0x272c34488c50c4a 0x85416088370be2 0x12445383210b32)) (q (w 0x8c44048a3b0fa2 0x45c1978391025e 0x4be02488a70456 0x51e1de82d7126d) (w 0x8061848391063a 0x45e08b812f065e 0x15fc26e817908f1 0x27429980bf016e))) (q (q (w 0xfa41dc830d0556 0x70c019839102b6 0x812097c17b0bda 0x176056825500ba) (w 0x140a0e1c4d90705 0x67c2bf82e50a62 0x16fc1274227866a 0x34c592800d0c2e)) (q (w 0x15424a803109a2 0x8fc44882270f2a 0x1f4442e886d180a 0x195c07584cd065e) (w 0x1a24312868b11c6 0x229c65b88c50e5e 0x202441181170092 0x16fc5bf400d8462)))) (q (q (q (w 0x89405d82670212 0x2bc0ba88370a9a 0x1244538915066a 0xa3c1d282311012) (w 0x2ee0dd83d88063 0x1e5403f889109b2 0x1894006828f0062 0x3ac341868911ae)) (q (w 0x45c3b584cd196e 0x1f4402488a71012 0xc61188823065e 0x1dc0f18b0d08bd) (w 0x249c14480790b8a 0xb04471867f0e5e 0x23141fb8a3b0b32 0x34018868b0d12))) (q (q (w 0x221c2668cb701d6 0x202408b885d0baa 0x208c3e88049114e 0x124453822b0462) (w 0xc626c8122801b 0x3619780410019 0x28a40d181090421 0x15bc61983e709c6)) (q (w 0x24540bd819f0dae 0x8fc24387950d96 0x21b423d889100fe 0x221c44784cd01d6) (w 0xa0442685d50666 0x202402488a70ed6 0x66c00681170462 0x138c091407f9046))))) (q (q (q (q (w 0x224424a83e715d6 0xcbc00280310f2a 0x21b435484cd01d6 0xc942ea888f110e) (w 0x8c44048049114e 0x66c03f800d022e 0x2194119830c801b 0x48a024c391063a)) (q (w 0xcc49b807f88fe 0x12618e804901a7 0x12ca08bc47709c1 0x3a0cdc00d180a) (w 0x78e3038d390c16 0x13840a284d91535 0x896007884e828b 0x27404184770305))) (q (q (w 0x9c0ab80cd0457 0x1a3441d82f105a2 0x279c11c86f705b6 0x8c62ac81f7079a) (w 0x20ec01381570455 0x7dc17889a3019a 0x60c669889482af 0x1374270844309b2)) (q (w 0x11dc2fd88b102f6 0x16140ab868b11c6 0x129c09f8aa30462 0x11dc1cd4157832e) (w 0xd44458817b0457 0x55e006819702ae 0x13642e085a90095 0x11dc26e84e10872)))) (q (q (q (w 0x8aa025c55915c6 0x55e0cb8157096e 0x8ae2ea85db1161 0x2c140f1815700c2) (w 0x2784413415783c6 0x5f41b0834b1162 0x33441d821d0306 0x2bfc17889a319c2)) (q (w 0x8c60f9868d0cf2 0x8c437b84ed1545 0xcfc33e828900e6 0x11dc15e81f30b2a) (w 0x1340424073832e 0xbc41288827019a 0x7cc346867915fe 0x65c1cd4085857a))) (q (q (w 0x12a118c4b708ee 0x8c4039404b8b2a 0x32039c00d1302 0x16541e342318ab2) (w 0x176c0f988b1010a 0x1841ed81870792 0x55c0cb823100e6 0x8940f18981001a)) (q (w 0x210a039c1e3160a 0x7dc2708a81096e 0x161403087fb0526 0xd442fd85db0bba) (w 0x2160cb8851189e 0x124c6aa8c6b1379 0x55e0fb855d079a 0x78c039860d0109)))))) (q (q (q (q (q (w 0x18343e14085801a 0x2160398085047f 0x1cc063c1e3018d 0xbb4278800c83c7) (w 0x17743fd8197189e 0x78c156860d049f 0x10ea039c08500e6 0x89422580858c16)) (q (w 0x89418782b283c7 0x95418780fc84ab 0x181c12ac073044a 0xc2c58c847284c3) (w 0x98442842658aba 0xaa648985f68503 0x1fec2c2806103ee 0x1a42ee85fb0bb6))) (q (q (w 0x1e1c1408c4f06a2 0x3412a855d00e6 0x6e2034c2550c1a 0x210c15784a1056e) (w 0x6c405284d905ca 0x313c2ee83770b2a 0x1cc3c3826110a2 0x3412a855d00d2)) (q (w 0x1a4306825480d3 0x1f0c187877c80d3 0xaba034c07300d2 0x136417284e1059a) (w 0x7dc41c8d2880e7 0x122403988488363 0x188442181b1096e 0x7dc112855d01d6)))) (q (q (q (w 0x21443fd82ad04fe 0x125c0d84255810e 0x95407e80dd055a 0x8943fd808710a2) (w 0x23405484368363 0x236317870300b2 0x149400d80a98e2e 0x24d433382511692)) (q (w 0x1c8c38d871f0cf2 0x12242f38a8115ba 0x6e2ca81f30aba 0x1294128c27f00e5) (w 0x2142130c84904ab 0x1a40d880870bba 0x9fc27041b1801a 0x21bc07589468503))) (q (q (w 0x2252155c13f1126 0xde404842ad9a2e 0x27423f82af0e2e 0x83c2b6853909ea) (w 0x7dc413805105b2 0x11042e882c5007e 0x117c1e483c1180e 0x111434588e301d6)) (q (w 0x134467868311ae 0xb14125821d187a 0x7dc67d86890c4a 0xfac17e84748567) (w 0x83c35780910592 0x209c38b805105b2 0xb1401f844510c2 0x132c2e881f715ee))))) (q (q (q (q (w 0x1a0c36b88d70566 0x238c0758cd1119e 0x1894162824b0d16 0x1460fb8cfb0d12) (w 0x42454d896b0e4d 0xc640138a110296 0xdec5c4895c804f 0x209419c80270a56)) (q (w 0x30f402680511162 0x2a8c46286a3058a 0xab4668868311ae 0x189434588e301d6) (w 0x4fc0fb8cfb0d12 0xe7c282809c804f 0x14841868bcf0792 0x142c1fa804d043a))) (q (q (w 0xb142b68c3d0496 0x2460fb83270bda 0x135c27a83a10139 0x52e1498017055e) (w 0x142c1fa857d15ad 0xb1461e804d0296 0x33440138aa30122 0x1a2431288cf055a)) (q (w 0x1a2c47180eb0462 0x4fc00681f719f6 0x1862013c1b100d2 0x88411c8abb1962) (w 0x1362ca82d9041e 0x1a0c46b81311032 0x238c0758cd10cfe 0x30f401e824b0d16)))) (q (q (q (w 0x33ec3448625057a 0x134412409183ee 0x235c098809100a2 0x3ac668867f0d06) (w 0xf4125868b11c6 0x1a2431282bd187a 0x16201ec1f719f6 0x8b41ea866f0c66)) (q (w 0x2aec58c8bab0542 0xbe45ea8595184a 0xaf461e824b007a 0x334433f8131004e) (w 0x1a2431288cf055a 0x1a2c47180eb0462 0x4fc00681f719f6 0xaaa013c1b100d2))) (q (q (w 0x9c242817b096e 0x33ea013c069001a 0x1834013403d83ee 0x9e0d880610c16) (w 0x172422f84c700e5 0x3ac25283cd0a42 0x233c0fb868b11c6 0x21c201ec03d0d12)) (q (w 0x4fc252803d04a2 0xadc1c2809c807b 0x136426b82e5055e 0x1a40068231007a) (w 0x6c4013860b0c1a 0x182c0d8402780c2 0x13621c801c807b 0x284404e827f13bd))))))) (q (q (q (q (q (q (w 0x2602028c4b709ea 0x183401e802705ce 0x18240f140278362 0x9c09883fd01fa) (w 0x8aa013c1b100c2 0x6c2013c027007a 0x2e42013c0270c1a 0xf601387c30c16)) (q (w 0x9c01e823f0fa9 0xd3c26c80ca804f 0xe640d7816f055e 0x61201ec19106ba) (w 0x8dc08340698466 0x12dc22183a30306 0x139c0af81a109ea 0x140400b82af09c2))) (q (q (w 0x313c0cb8293098a 0x12243b2407386a2 0x1fec112800d0aaa 0x24604388510bba) (w 0x2144013807304c2 0x25402b40cb810e 0x2eda02bc32309fe 0x12dc0368057037a)) (q (w 0x16f42f383cd1086 0x205401184450912 0x90c03980eb0196 0x89400680270aaa) (w 0x21c42885dd0ff6 0x1ac09e83a28047 0x13d42d483e3013a 0xabc0af81a10ae2)))) (q (q (q (w 0x140442181e5002e 0x7046008293098a 0xd4462785fb0b0a 0x39411284970aaa) (w 0x11f202bc5dd0ff6 0x136425082af1532 0x24410688491086 0xc6401e837305b2)) (q (w 0x1a344658057054a 0x1c8c38d88d70df2 0x1e1c24b85e70e32 0x21043a980610046) (w 0x340138555001e 0x21442ee87fb044a 0x21c42885db010e 0xabc26b825a801f))) (q (q (w 0x3c12782248047 0x232c49a86c6807b 0x212202bc3df0e36 0x12242b888d70242) (w 0x8bc41881030d06 0x12c46a4406b844a 0xf940848a6b0292 0x12dc2718b8108de)) (q (w 0x116a039c44500da 0xf402b884300d6 0x21c42885950aaa 0x3411288410ea6) (w 0x20540308027001e 0x1fec039802280d7 0x1c8c36b868d045e 0x15c2f388430e32))))) (q (q (q (q (w 0x214401e85950aaa 0xc8c0d38489010e 0x894420875300d6 0x184013800f001a) (w 0xf60fd8a4e8047 0x1ae24983e70b75 0x2142011ccf30045 0x7ec1544073810e)) (q (w 0x17742ca85550ff6 0x34030849700e6 0x8c3c3800f044a 0x164c3c9400f99e6) (w 0x1b4c4b681ed0b0e 0xf34243842900ca 0x25bc2f68aa30ade 0x111416c833702f6))) (q (q (w 0x218444a88271162 0x129c09f860b0ee6 0x11fc1a440238c1a 0x182c1a18aa280cb) (w 0x1941f1809d00ce 0x1aa403480c5019a 0x90c000817b12de 0x1834034c1a70646)) (q (w 0xff2011c0610046 0x1ce03081310c16 0x8a421840238046 0x21c3068d3a810f) (w 0x34013800f0046 0x2462d282988047 0x8e0118073001d 0x307c40f84291031)))) (q (q (q (w 0xcdc4b784310ade 0x29aa039c1fb1a76 0x25603684b71706 0x17e2062c60b001d) (w 0x1cc22340cb96a2 0x9c00680c51162 0x10a43058aa280e7 0x25bc22386a903f6)) (q (w 0x1cc19181a70002 0x3c0138243001a 0x3a039c00f0c1a 0x1cc013808712c2) (w 0x3a011c0610046 0x183401140738c1a 0x8e0078085001e 0xabc28084f50745))) (q (q (w 0x13140af8159002e 0xa02042cc4f0526 0xa4c00b8051037a 0x278c43781e1096e) (w 0x174441280eb1126 0x1a404284a7027e 0x3f412a813101fa 0x184006860d0262)) (q (w 0x1a60138023001e 0x20ec4ae82710145 0x2bfc46286a3011e 0x11fc0284085801a) (w 0x2002028c2af09fa 0xc0415081d90226 0x1d4028837905fe 0x13b4437808500ee)))))) (q (q (q (q (q (w 0x233c10782850512 0x1a0c34488d70cfe 0x7ec60f8aff05b2 0x342ca813101fa) (w 0x1463b7885f0586 0x224c02885f51301 0x90c0348001104a 0x9c00780610ba2)) (q (w 0x4c407e82550046 0x1cc011800f00c2 0x9e2f1813e8047 0x8c2ed8d3d0045) (w 0x1122007c00f0c1a 0x11b4449402389c6 0x13841f584e309b2 0x21bc38b84b70d5e))) (q (q (w 0xf3422686d7119e 0x1a0c34484c708a6 0x268c51e8c210472 0x30242ac82051076) (w 0x217c16c800f001a 0x1f5444489951162 0x3c0ce830904f2 0x8c3c84051827e)) (q (w 0x1cdc147875909c2 0x1b5c312878b03b6 0xf241e683d5089a 0x1a2421284c708a6) (w 0x28f411c8c210d06 0x20ec2f889a306a6 0x1e3c2ac8591040a 0x29a43cc87970e72)))) (q (q (q (w 0x4fc16c80510efa 0x3c0ce8309001a 0x175c253879680a3 0x209418f813a80c3) (w 0x1e0a034c19d04f2 0x1440348797071e 0x219a028c00f00c2 0x2dd2034c48b091e)) (q (w 0x30d434887cb117e 0x1944205407397de 0x228c3e5407581ca 0xeec15c807510ce) (w 0x34620807306f2 0x4dc085879280ef 0x306458c8af708a6 0x156411c8a9d1652))) (q (q (w 0x235c32b88cf03ee 0x1f3442c87630992 0x99c341868b0d12 0xb640728afb00ea) (w 0x11fc27040758b22 0x131c1bc83bb06e2 0xa3c2ac820900e6 0x1d444487cb1106)) (q (w 0x81441d83a500ee 0x4fc0078309033a 0x21ba039c00d0b22 0x12141458b3b079a) (w 0x131c47188cf09c2 0x2bec133868b0d12 0xd04104407581ca 0x1d444487cb0516))))) (q (q (q (q (w 0x2ea03ac00d0336 0x136403a80778942 0x4fc006859100e6 0xc240ce82051076) (w 0x2a7409b4073801e 0x195c088848b1652 0x1a0c345889511ae 0x39443889fb008a)) (q (w 0x22c4445804318c2 0x81441d80730fae 0xc241d2800d027e 0x144096800f033a) (w 0x138c026407385f2 0x1b6435b8a89080a 0x12f402a83cd0326 0x122c3b7812d10de))) (q (q (w 0xb2a026c5591126 0x1aec1c340758716 0x2fb434a846b0a1e 0x444323848b13ea) (w 0xde417d4085888a 0x67418483f7010a 0x224c026876f10be 0x1f540078309001a)) (q (w 0x10e4263801e809b 0x1d6a00fc01d09c2 0x30434880710026 0x4b426384b50232) (w 0xbcc0484013813e 0x20c0d980130306 0xde41ca814306e2 0x201c0ce8309001a)))) (q (q (q (w 0x21bc00f82af001e 0x13643b7885f0612 0x20ec17085f1009a 0x144007880700ea) (w 0x175c3ea800d1162 0x128408b401380e6 0x4c00fc4d90612 0x20ec17085f1009a)) (q (w 0x175c40388b100ea 0x4e028800f00e6 0x21ba026cc170f7d 0x1341c787d5031a) (w 0x20741c78888809b 0x1ce174881e80e3 0x8e461083d5008a 0x1b8c4d188e50992))) (q (q (w 0x16440fb85591076 0x1efc3a58817040a 0x4b40ce8309071e 0x13609f804d01ca) (w 0xeec03ac07f06e1 0x134412807f8722 0x4c038819d0612 0x136006800f00a2)) (q (w 0x146458838f104d 0x1342eb81991049 0x3c0ce801300a2 0x5fc20681448027) (w 0xbc129818709ba 0x384007830907b6 0xcf413d8396809b 0x6742f185d5009a))))))))) (q (q (q (q (q (q (q (q (w 0x4c03f800f0612 0x4e0078309033a 0x50c026c0b70435 0x5ec11383b9077e) (w 0x8e2028c00f066a 0x1e3c3c58071879a 0x1e1203fc2d90efa 0x13843ab88690046)) (q (w 0x113422986d7113e 0x131c26483cd07aa 0x28e410482390d06 0x2832011c59f05b2) (w 0x472011c023079e 0x233c1fd83f91692 0x1a2c3448b850d72 0x28e410482c10472))) (q (q (w 0x8c42b87cb10ce 0x8540cf883b0afe 0x1fc19a817b044e 0xb6400783090336) (w 0x8e006859f027e 0x2fdc2fc844f0f95 0x1c3c346872f16ea 0x17c437686f70de2)) (q (w 0x142c3e9883b0a3e 0x3c19a8175042a 0x167c09f82d903f6 0x2d24046407f801a) (w 0xf5438488cf0e2e 0x8e419f8689170a 0x28e425182c116e2 0x1fc3be87890f1e)))) (q (q (q (w 0x7ec2cf802307ee 0x8e09f82d9001a 0x5d441d83cf10e1 0xff419a8b71042a) (w 0x3401187d71116 0x8e09f8013001e 0x184414a86371249 0x39423883d50f8e)) (q (w 0x109c19d82190c4a 0x1a24467859f05be 0x219a03fc1fb11e6 0x66c03f87cb14e6) (w 0x1a244678ae90c4a 0x342cf81fb11e6 0x884229818880ff 0xb7c10c8b19052a))) (q (q (w 0x7ec2ac8ce103e2 0x195c34188d70b3e 0x1a2446786250d16 0x21607282d911e6) (w 0x21e19d809905dd 0x1f34255850913e9 0xe940428291008a 0x235c09682f9001e)) (q (w 0x1a244678ae90d06 0x167c0fd82d911e6 0x34ba042c00d0026 0x86414a876d0846) (w 0x156416081f10ada 0xfdc04287cb1842 0x1894467866700fe 0x7ec2cf88f30d12))))) (q (q (q (q (w 0x8c16c800d0026 0x199c0254085827e 0xa3c344821d119e 0xb0443889fb149a) (w 0x222c1188c6101ca 0xc2401180850fae 0x3400981fb001e 0x1c2011c13f05b2)) (q (w 0x12e006886f180a 0x306419d80a91709 0x30840fd85590582 0x199c46782d90b3e) (w 0xfdc42f8a390d12 0x12ac072808680e3 0x111403882490916 0x233c025801f1126))) (q (q (w 0x1a2c34488d711c6 0x222451c859f0d06 0xb6401187d51162 0x3c006813f03f6) (w 0xb9c22340238026 0x1bc014812a80e3 0x6cc18d83b9042e 0xc2407b832b05ee)) (q (w 0xa0c122402986ca 0x217c4378c0500aa 0x22c42cf81f30ede 0xe2c07d406f801a) (w 0xe1c1778a88810b 0x1b5c0ee81db11c6 0x122c22286ed0dea 0x273436c408785c2)))) (q (q (q (w 0x2362458457070e 0x19543a186250529 0x2c641e9808d026e 0xe04043833b0a4a) (w 0x21441d818f06fe 0x217c1d2855916e2 0x22c42cf81f30ede 0x201c449848b0222)) (q (w 0x1e5c03783f7003e 0x201c03887d50052 0x3c00682f90046 0x53441d40238026) (w 0x18ec3188059079e 0x28400a826f00f6 0x109433e8289050a 0xd4c5c2833f11a6))) (q (q (w 0x56160859f03f6 0x1b9c387808b0d65 0x17e4076844f08aa 0x238c3978bf7084a) (w 0x1bc41b4868d0d02 0x248437686f70dea 0xb042cf81fb079a 0x4ba014c5f105b6)) (q (w 0xff44138059863e 0x16440e406f801e 0x1efa038c00f0f1e 0x166007877d00b2) (w 0x1c402c85590029 0x4c007800d00de 0x12fa00ac13f0046 0x167c0fd807f0b96)))))) (q (q (q (q (q (w 0x30640394059801a 0x17b4190874b008a 0xe9c02c828f0ada 0x233c3978ae916c6) (w 0x167c4dd8689118a 0x166096800d03f6 0x17b441d8b170ad9 0x21c4190828f042a)) (q (w 0x340c68059104e 0x540118013001e 0x2c5c2694059827e 0x85402a883b10ce) (w 0x20741608321170a 0x3c00680591116 0x5409f80230026 0x17b42778a0c80b3))) (q (q (w 0x1f1c10a828f1076 0x1efc07284710642 0x5402c87d70f96 0x8c009800f001a) (w 0xa44374015827e 0xc7c10a883b001a 0xfd401a4029801e 0xa9c513809d0afa)) (q (w 0x2984186811f0236 0xa400f84b700c6 0x1f54184831f0066 0xa600783911112) (w 0xe9c49583d505d1 0x238c467872f1126 0x1a2c34488c5003e 0x173c0c689bb10de)))) (q (q (q (w 0x20942cf80290f2e 0x217c3b788b11112 0x4fc0fd80150faa 0x8c009800f001a) (w 0x25f41968824802b 0x5417383650332 0xe6a00ac00f0046 0x5418480e10396)) (q (w 0xdf43cb4023801e 0x189c144402981c2 0xb0414a81f1084e 0x2a7459485f90ab2) (w 0xcf410a883b0be2 0x233c3978029025a 0x231446b86250cfe 0xbe451c86830d12))) (q (q (w 0x1f540fd800f0612 0x342cf813f0ede 0x12ec206802a8053 0xbc18f818709ba) (w 0xae070830907b6 0x1aac3b483d70471 0xa24217807b0c76 0x19f40298055009e)) (q (w 0xb0416f833f170a 0x1e5c2cf81fb0ab2 0x22c401488250056 0x8c3ea885f0ede) (w 0x4c007800d027e 0x542f180150896 0x54c089863e8027 0x3541e883cb1106))))) (q (q (q (q (w 0x172441d8867044e 0xdac02e835502ea 0x333c57b8b19084e 0x2e8c61f8a3d0472) (w 0xb6400785590b22 0xfc34488cf03ee 0x345ba868311ae 0x2e1200ac13f05f2)) (q (w 0x2ca432087c900a6 0x17441d865d153a 0x28f46678af7084e 0x7dc2ac85911746) (w 0x235c01f8689119e 0x5417c8b750d06 0x5609f800f001a 0x28bc5068241197d))) (q (q (w 0x1be436786f1087e 0x7b40ff87290e5e 0x14fc2f888e5124e 0xcd4057819f1076) (w 0x20ea011c0eb099a 0x2c13387cd0386 0x133407580230efa 0x1f143a087cb0e7e)) (q (w 0x3c00682d9002a 0x1d40194015827e 0xae0e88029863e 0xdaa017c78f103a) (w 0xce0fb85590b22 0x33c1e5402f805e 0x1d7c433806900aa 0xc4190888309a6)))) (q (q (q (w 0x2e6457b8b19103a 0x15642c880331342 0x1a2432b88cf03ee 0xa1c17880358d16) (w 0xbe09f81f7005e 0x239401184e914d1 0x2b441d82db0be2 0xc419082690f9a)) (q (w 0x1cfc26680eb0722 0x1f143a087cb0f7e 0x3c0068015005e 0x278c44a4015827e) (w 0x3c0068871044e 0x142c65a80a68047 0x1e6401183f702ea 0x235c1188773001e))) (q (q (w 0x1a2446786250d06 0x1f5c00980eb13f6 0x122c364402f801a 0x20ec0228895088a) (w 0x10c0c6805d10e2 0xbe44fd802f025a 0x1dcc3eb800f001a 0x402017c01301d6)) (q (w 0x56c1b88799056a 0x17b4032807d061a 0x238c6688871051e 0x2254146898f0d16) (w 0xe44018832104d2 0x7dc075802f104e 0x3400a87d71116 0x5609f8013001e))))))) (q (q (q (q (q (q (w 0x137402d80bf0779 0x13e40b384c70716 0x67c0ba853f00a2 0xd540e8833502f6) (w 0x167c0fd800f1842 0xbe16c82f9001a 0xdac19a853f033d 0x3c01787cb0efa)) (q (w 0xbe006859f03f6 0x105a01fc0330019 0x7c403c8b990676 0x7ec01f85070ab2) (w 0x1143e6403f801a 0x13341b5800b0336 0x233c01f87cb0522 0x2ebc34486250cfe))) (q (q (w 0x7ec17c802f025a 0x2072005c00d0b3e 0x5d43be402f8082 0xdac01987d30336) (w 0x167c0fd800f005e 0x4fc00a800b001a 0xd41af402f8026 0xc424587cc806b)) (q (w 0xd43e587bf0076 0x3c006800b005e 0x2e00a813f0026 0x34011899902e9) (w 0x209a011c7d7001e 0x3c011802f8082 0xb04006859501d6 0x5b444a40238fae)))) (q (q (q (w 0x330c1908045104e 0x19fc46785ed0512 0x1a24147865711c6 0x31841af88710d16) (w 0xb0401183fd00fa 0x2c3eb888b0b2a 0x3409f801503f6 0x2e2eb8013001e)) (q (w 0x1f540068033027d 0x8e1c58276802b 0x6d430a80d70c71 0x7741c085a306fe) (w 0x8ec65180808063 0xc44128c5b0eba 0xf34135886f06f2 0x255c19d852507a6))) (q (q (w 0x1a0436786f11576 0x1cd439786990cbe 0x17c42fc86590e52 0x33f450580231076) (w 0x7cc2cf81d10656 0xe9400680610f2e 0x13343b7885f001e 0xc616380bc8047)) (q (w 0x136421f807710dd 0x1cbc36786f11126 0x37c26684e90bf2 0xeea019c5f11112) (w 0x3024019403590ca 0x3c00680311076 0x22c444480150046 0xc6009800b0faa))))) (q (q (q (q (w 0x273444986d91511 0xabc2ac84e309b2 0x1334019883b0716 0xce2cf81f31112) (w 0x136425081bb0249 0xdc32c8893047a 0xafc62d883b0be2 0xcc41283170722)) (q (w 0x7cc2cf86cd10de 0x5401180df0062 0x1f544588889099a 0x4c007800d0016) (w 0x141c0f884168017 0x8e2ea800a802b 0xf2c29d811304b1 0x34437858107e2))) (q (q (w 0x11b2018c8930ede 0xc41fb83eb0936 0x136435786e11126 0x133c270865d09c6) (w 0x82458c85c9098e 0x15645cc8c3f15ee 0x3c3cb81d110be 0x2b8c34186d711ae)) (q (w 0x345ba8689119e 0x4fc4ca80338faa 0x112c60487d500c2 0x22c4005879707b6) (w 0x209201dc0130046 0x1e5c0e8803b0052 0x362014c023001e 0xf2c0d287c90186)))) (q (q (q (w 0x217c43780311582 0x7dc17c812d0ede 0x20ea018c00d0faa 0xae43e483ed1652) (w 0xc41fb8417165e 0x2bdc1048b19099e 0x112c00785591732 0xcf40fb876f10be)) (q (w 0x235c09682f905ce 0x1a2446786250d06 0x3416c8c21175e 0x2c0098c090faa) (w 0xc601180291162 0xb840e283810e85 0x4440d288928077 0xc4013403f8212))) (q (q (w 0x62c12640318016 0x2cba021c0551582 0x10c20b89490316 0x2c6457b865d0cda) (w 0x1a2431288cf1756 0x37451e82f1099e 0x156442f813f132a 0x662021c7d5001a)) (q (w 0x2b8c0214045858e 0x1a24467800d0087 0x265409f80dd05e2 0x1f540078825008a) (w 0x4c01480311812 0x8c458800b0896 0x1f540f980328053 0x112c013800d0b3e)))))) (q (q (q (q (q (w 0x2092013c79707b6 0x4c00780270082 0xa401188b10016 0x2d242678014804f) (w 0xc0c1ba82190412 0x1a2446b8625119e 0x4fc14e82d90d06 0x27d200ac7d50b3e)) (q (w 0xc61bc838b162a 0x112c01f85e30029 0x233c0214015801a 0x112c09f829d0d12) (w 0x54006859f0faa 0x2c4588029004e 0x2c2f180230026 0x50426181b88017))) (q (q (w 0x4e0418183008e 0x50c1c98371077e 0x560ce8309072a 0x13ea011c6070015) (w 0xa4c10140278882 0x52019c3db0053 0x7440ce82fb08ee 0xa8c44a4015801e)) (q (w 0x12140ab848910e2 0x13ec0b980c08087 0x6d42208c7f01ce 0x4540898871062a) (w 0x222c0d28895091a 0x1c9c10f81090086 0x18a43128a9d0e4a 0x1a2c3448a5111ae)))) (q (q (q (w 0x9f41b8809f0d06 0xe540a18393107a 0x1dcc1d283790716 0x7dc0e8855d10c2) (w 0x10e1fe80f3101e 0x1224027c1271129 0x222a028c0eb1a56 0x5402180510066)) (q (w 0xff40e880f3101e 0x3c00680230fae 0x7441ce40158016 0x1e413a826a8087) (w 0x234c34e867d068a 0x1462ca81f3067e 0x12dc02188751129 0x179444580970036))) (q (q (w 0x165416083fd10c2 0x1f5c006801516e2 0xcc007800b0046 0x8c1fe800f03a2) (w 0xc240ce83ba802b 0x1efc015877c8067 0x54011802e8057 0x6ec2324015801e)) (q (w 0xd7401a402f890a 0xeec163833c806b 0xac44324053877a 0x12840dd405580a6) (w 0x20f406d87b080b3 0x14c02a8bf50352 0x22dc22483790066 0x1c8c46b86d70c56))))) (q (q (q (q (w 0x124408885e70e32 0x11fc26c8371112a 0x218409685e509c6 0x222a029c8270fae) (w 0x38c02ac109034a 0x24d43ad830103f2 0x1c6c44a88d71196 0xb842f384e50e32)) (q (w 0x50c41e809f005e 0x157443083790716 0x125c014888a80b7 0x16c1574029890a) (w 0x3c413805300b7 0x8c3eb800d0aba 0xd2029c0150016 0x1a3455b82a5051a))) (q (q (w 0xcc24885e70e46 0x11fc26c8371112a 0x2c3eb800d0aba 0x1144078391002a) (w 0x48c011800f00a6 0x99201ac00f00a6 0x7c40528c3f0b92 0x1b5c0f982c10b2a)) (q (w 0x24d439186790e32 0x157424885e70e36 0x218427184d9112a 0x2c01187d7001a) (w 0x209a01ac035002a 0xd409187d700b6 0x3400580150046 0x131c182400b801e)))) (q (q (q (w 0x17e4066814f02d6 0x1a6c39588e1068e 0x1e2a00ac5f1117e 0x17540b1878f090e) (w 0x74c242810d0f2e 0x1dbc0fa886e8047 0xf6c0bd888910be 0x43201ac095021a)) (q (w 0xccc01140458662 0x121402287970f22 0x1254434402383a6 0x224c2ea81631106) (w 0xf34241819c80a7 0x220c1038869027e 0x175419981630bae 0x207202dc893103e))) (q (q (w 0x54274869113ea 0x81c09f819d0dc6 0x175419985d70b22 0x17c40a181d306f2) (w 0x206200ac38b1076 0xdc0c7897d079e 0x2a4c4ff405d8be2 0x2074171803103f6)) (q (w 0x1754199816300ba 0x1761c5883b06f2 0x18618483590775 0x10c43c783cf0f15) (w 0x6cc09f8b170ade 0x18e0b18333033a 0x1e3c3c589e30f05 0x19601a86a10f22)))))))) (q (q (q (q (q (w 0x194034c5d7027d 0x58c2ea802300c6 0x74c1ca893708f6 0x20ec1998143040e) (w 0x11c443440638716 0x6cc02e813f1106 0x11ec0b185d5033a 0x50c1038395126e)) (q (w 0x16a02ec0630666 0xccc23d801500a6 0x59a00ac0630286 0x81c02e80150bae) (w 0x561c583330286 0x14e0e9817b0089 0x560918015055d 0x118c0b3890906ad))) (q (q (w 0x2974444897501fe 0x1cbc36786f1087e 0x302426381790bf2 0x129420184df019a) (w 0xe2c41d85f10726 0x24dc1b180670662 0x50c26b886f072a 0x3c0058293002a)) (q (w 0xf3c09f405b801a 0xe5449b819d0366 0x21bc007838b1076 0x167c163405d801a) (w 0xd4266813f0196 0x222422283cd00ba 0x224c011804507b6 0xd8c26b886f00b6)))) (q (q (q (w 0x5400087970662 0x24dc121800d0526 0x50c0e9800b072a 0x3c1c5883b0be2) (w 0x109415081548003 0x1a6439782ff068a 0x1a0c462810f0d22 0x2bec4ee82230da6)) (q (w 0x217c4448495079a 0x8e17085f10ede 0x8c24e80e109bd 0x7e04f801f10de) (w 0x764150858b0389 0x249c2128bf10047 0x1cbc26682ff068a 0x231444488d70d32))) (q (q (w 0x33b45d7803f0d06 0xca409f801f01ba 0x95c17085f110be 0x7c09f40358486) (w 0x1094011401f8366 0x1cbc17f8345124e 0x231444488d70d32 0x33b45d7803f0d06)) (q (w 0x17c442f813f02ce 0x92011c83b05c2 0x184c23081fd0266 0x9ac320816907a6) (w 0x9cc13a82710c72 0x197c1a2834716ae 0x1cd43998699157a 0x5442fc86cf0e52))))) (q (w 0xb842f880df099a 0x8c1638a030b3e 0x217c01a8207003e 0x90c00a82570ede) (w 0xfc09f1076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298185938876404531224),(1,544996034964021289),(2,106115154387097),(3,8117414157133414498332),(4,465521676242143196477459046444),(5,16913301672),(6,1867876),(7,1867968),(8,76166901973243554691612712),(9,4462595634177378141026070357704732),(10,623997043623326325587529629797),(11,1949918),(12,138546787590249),(13,2454421652227060588487828908089368),(14,122060287901856),(15,23021126463353664811246128509450838490700556255257),(16,864783494277496885),(17,2810231486529628461090370380288893318284419097),(19,990902431893364881),(20,9297879657267835117593),(21,7121199846879052234776),(22,529896673720650313291829190789),(23,8191223643177837338649),(24,93698872323599718291005465),(25,869299193498664988),(27,309521885785477477703784570905),(28,623980117481228583114309500973),(29,3501383071578177821897209609400432948597096454),(30,30528587061584316181356573),(32,1581239),(33,120959769518233),(34,534854781623896621920808018065),(35,66497856775236931906011164),(36,12953510057),(37,5030602142814247084288913904648233),(38,534854781291855232992082600081),(39,138551216799830),(40,1159776235367217083213023656203668380343992326),(41,75263528346769008796835985),(42,1135025311919538199),(43,299614134230816770507564883974),(44,999917328266698897),(47,869296443176157224),(48,869299194237943836),(52,16711090228),(53,36573991003988746593542217),(65,79724055724060),(68,77524428496925),(72,76170739197792747537924140),(74,529899092125799959949621837977),(77,1139516821147558041),(85,7121289985950198472732),(90,136354744303721),(99,16913006713),(104,139104060186652),(105,869295895434567840),(112,14832803868),(116,11053810514129921879902302229568146055396182958086),(119,84122639949852),(120,4464566977234536407085),(122,84122639835164),(124,9334921797191528087596),(125,190),(126,16979787800),(130,250090185208498719257721511942),(147,1761470),(148,8449433037409784758374),(154,122608499957929),(159,12080578612),(161,12953575568),(163,869299194036560032),(171,4464566976134219472937),(174,10403078172),(176,765079589112872284153543467028),(177,136902688121001),(178,837756402512576541),(179,9298010295745848385565),(184,118211459940505),(187,59157542396258736274244873745527635988),(188,121508719665180),(190,8117288053044910587932),(191,8117414157133414563868),(192,66498631718650705507155996),(193,8117414157133011845148),(199,37782141979266044318375961),(202,999917877955133584),(206,106115556016156),(209,9187478457786534404240),(210,14430150806),(213,1764780107087215558121285832908825),(214,139102650900633),(217,869295895300407324),(219,106113677910044),(220,999920078052245532),(223,12953329823),(227,106113677795356),(228,11678261276),(230,7674714822310257369228),(231,120960239009947),(232,12953329817),(233,12953329809),(234,869299742785609865),(235,36573843348948271598116889),(237,15237492545575058890802),(239,36573843380488864299982873),(240,103),(244,1135006070264569908),(245,32946955124063851241422854),(248,10920940890739064381445),(256,106115154386972),(259,869298094524932241),(261,125905424130092),(262,462835196744735681193451219504519966826502),(264,7969822195092963901585),(265,11400583292892121530416),(266,106115422945308),(280,15301681193),(282,96218610196582),(291,999917328736526496),(299,136347495350312),(302,69288463701942478093005484225485578246),(307,4612172457768638652436),(319,2072797),(323,954862078995406869),(329,223),(331,70126146975193350909665413),(333,343045836549059915155193055412152865300509),(335,36573843357957120523165721),(338,11364221272378262659097),(343,1818814),(349,58337533818422737926160413),(355,106115557138476),(359,106114751733804),(361,106114751537196),(366,767598994579615708725048229943),(369,14227767348),(375,841831266753556112111304949780),(378,139101174472748),(387,421986028052827891151355782431221270110258),(388,12953329692),(389,4464598511229095051300),(392,299614134341569300239569231897),(393,138550545686580),(433,869298093988061337),(434,106115557138460),(438,139101174472732),(439,13208945183614347026502),(440,106114751643692),(453,12953575611),(454,35561149218651181134845181369965264941),(456,12953575607),(457,12953575599),(458,12953575583),(462,120959769247897),(474,36573732614440633812492313),(481,869299193835233324),(482,614087176153292867860114899030),(487,3726625148993790189613),(492,14899749008),(493,14564368537),(494,36573142318626976370630697),(495,206716306890825),(502,869297544769175596),(503,118210990497894),(504,14362935495),(510,10201563160),(511,564556877429325974191651135513),(512,74961407666921881294012561),(513,7932928709695397634196),(516,963886876610732057),(517,215427258686286506518579978246),(520,1697903792454279197),(525,680125461510414389),(528,310372747230711808873055436879484409847833),(533,9187347847900386558110),(537,8449509606301105332326),(541,1135023667216056444),(544,14027399313),(545,14027391117),(552,5111783778944031715052418071437385),(561,14430150854),(571,1810460),(573,136903627571369),(575,1826975),(591,131403519107230),(592,14564384969),(594,14564384921),(599,6287710403957730669167905689698308),(602,14832836817),(603,14564270233),(604,14967054545),(608,869298640253190172),(616,12544200348022356516869),(618,1810645),(619,122059280818321),(620,1827031),(623,122060556402833),(624,122060556402848),(626,36573843357957120254689305),(627,122060556337312),(632,544991086155046957),(634,16040452198),(635,15973728446),(638,1949886),(661,837725059920863261),(665,131407277252710),(667,130857454583910),(669,127556637737062),(693,128108473950310),(723,15906668589),(763,36573843348944972861964313),(784,36573843421020160629440532),(786,3481897),(789,3547417),(819,3481969),(826,163424709612943488351884935172),(828,3547433),(838,3547445),(844,3383611),(845,3416379),(852,1121506270660337766),(875,3383639),(881,102266795630643),(892,3383655),(904,1116981777828708472),(914,1396149973036736550),(932,1031442525658071142),(1048,36573843421021808689061933),(1053,12483231802),(1074,12953436321),(1085,869299194305093801),(1086,761200156045508710),(1119,3416373),(1120,3088693),(1125,3416405),(1126,169328482099220),(1131,3383607),(1137,3514709),(1150,7896107249999589056584),(1155,1071982616738316390),(1160,12147720276),(1178,3416421),(1179,106114751733918),(1210,8560118009301034098824),(1219,7416419872882147139732),(1221,118210990096486),(1230,12617996333166656921622),(1246,4464580488581026824228),(1249,69217792367483099657945190),(1251,1031433177661751398),(1262,3136225745947647483926),(1281,136351589531732),(1282,139103523274797),(1287,1396146124611698710),(1308,1387138925357015081),(1330,1693419987123380249),(1342,6789194545579406163977),(1343,455615435660289574526656888980),(1353,2548021),(1354,279253417023684628),(1357,117659959255191),(1358,1396148323769245737),(1371,1387141124380139545),(1377,139102986403949),(1381,9335169495721661759640),(1404,7822230220408129495172),(1405,1387155418434150425),(1419,463926290916220973),(1434,12618117933655130808342),(1464,463926290647719977),(1497,31133566489239492302708761),(1512,7121204404911619604625),(1513,463926290513543213),(1515,7121294491744822140980),(1527,11437373172956055117849),(1562,3210116308882340356121),(1575,16980353052),(1622,36573732614437335076208665),(1627,1387155418165714973),(1652,30528587061584316315639837),(1681,1387164214527172653),(1690,3210012722242485723161),(1692,136352327770232),(1693,138555109671032),(1706,1693419986049638441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd1c070814f02fd 0x2a5434d8889019a 0x4fc3488d35186a 0xde419483a90062) (w 0xb842f8814303a6 0x95c088838b1076 0x2a4c69140258486 0x6740d9813f17de)) (q (w 0xb1c01b8a028063 0x9410380310046 0x17c4000801f1126 0xe540a1883b126e) (w 0x5412b83790716 0x90c006800f0526 0x5e427040018016 0x3ea00ac987096e))) (q (q (w 0x6fc24f40018002 0x11a00fc3b9076e 0xf6c02240238986 0x97c048402583a6) (w 0x6e2018c0830182 0xd6252840302f2 0x1fe2000c6070001 0x14c22840378a56)) (q (w 0x175444583910286 0xccc23d816310e2 0x744228403f9162 0x21c419982cf077a) (w 0x102c3cc405382c6 0x11fc1b281a3027e 0x10ac1dc883b0126 0x58c3b98309042a)))) (q (q (q (w 0x11ec44a85d51116 0x1a202dc8b10666 0x209c029805b007a 0x58c43885d51116) (w 0x22c4199847b112a 0x2ecc3cc403d807e 0xf410080050d52 0x222c23d8871112a)) (q (w 0x22c42ea833302c6 0xc041068054807b 0x1c6c46b868d1196 0x179c43887190e46) (w 0x1364018802f0882 0x1dcc2aa84e5112a 0x1e64006803d10c2 0xca440782d90662))) (q (q (w 0x50c1bc80010016 0x3c1d783a90762 0xb7426c82468063 0x1a0c43888d70882) (w 0x20f43cc8d23076a 0x136402c8870807f 0x34d438d889514ca 0xfc01882a5117e)) (q (w 0xde41c581430762 0xca4407800d007a 0x3c00583310f32 0xb3c01940318002) (w 0x14e407803d09e2 0xa601e83090052 0xf941f7836f09ed 0x15644a846309b2))))) (q (q (q (q (w 0x4413803101f5 0x118c5e983ee8063 0x125c248888b112a 0x7ec656887109e2) (w 0x11426c803480b7 0x203c418803f090a 0xde441381b30982 0x15540e983930716)) (q (w 0x81c01e8395126e 0x33a444540358286 0xff404a802510e2 0x74c41388951a6a) (w 0x100c20d8210807f 0xbc1ff405d894a 0xfc26c805d0f32 0xe2c1bc8827101e))) (q (q (w 0xf41ca85550726 0x401880350286 0xfe006800f0016 0x734016c02d0111) (w 0x98c299826c80bb 0x1ac00b80e903ca 0x225443087730b2a 0x94438888b0526)) (q (w 0x13941fe8067012a 0xb840e98379112a 0x1554413838b107a 0xd401e8395126e) (w 0x960a18207058e 0x1a44263825d1115 0xc1c27085e310e2 0x3403384a509ae)))) (q (q (q (w 0x74c41388610ee6 0x7ac3104063858e 0x1dcc00688710536 0x222c06f85e510c2) (w 0x42c0d280590f32 0x1c6446b83010212 0x18c3cc802f0bce 0xfc163802509b2)) (q (w 0x81c1708555006a 0xde41c58143107a 0x2c000803d104e 0x96018800d001e) (w 0x179c438849100a9 0x222c37c871b14ca 0xa940eb8683117e 0x203c41e81d10f32))) (q (q (w 0xcc1f683bd0aaa 0x401e82cf0786 0xc4006800f0016 0x540ca4035804a) (w 0x14c014848507fa 0xb5449b836508fe 0x5618483bd0772 0x16a014c1d1028d)) (q (w 0x244201fc03d05b2 0x179c38c86d7133a 0xf424884e30aaa 0x77c26a888a80a7) (w 0x170421c84e7098e 0x16542f3871f0cce 0x12441de82b90aaa 0x44402984f70b52)))))) (q (q (q (q (q (w 0x15601e803f101e 0x18ac0f28a7d0271 0x179c2ca87230616 0xecc27a82b50aaa) (w 0x13dc02a81a910ca 0xf4248811100a6 0x13c01f880f10f6 0xd400a80290f32)) (q (w 0x44138031004a 0x124006800f0016 0x2b0a000c00f0016 0xa4c26b804b04fe) (w 0x2094444813f05c2 0x50c2e8832b0faa 0xe2c41d83a90bb6 0xcf2005c00f0002))) (q (q (w 0x400585dd0ba2 0x5662780128017 0x14ea012c5550019 0x32dc10e87bd0006) (w 0x1c8c46b868d05fe 0x23f2001c2e10e32 0xfc400185e707be 0x7dc24689bc8007)) (q (w 0x1f2c171888310ce 0xe17080030053 0x20743fb81571031 0x16a4001402b8056) (w 0xac0d685db002e 0xdc14984d70b02 0xe2c1bc800d002a 0x176c1d883930286)))) (q (q (q (w 0x2c01285e50752 0x3c195812d0002 0xae5b887c0802b 0xac5b88b1700bd) (w 0xc62d380d08057 0x16a40188003006d 0xde4006802b0a6e 0xcac01285db0716)) (q (w 0x2c2f28581002a 0xa4c26b83f10002 0xe2c1c6800f0286 0x400580250bb6) (w 0x6b400a800f0656 0x17945658001001e 0x10407d80010016 0x10042734003801e))) (q (q (w 0xec4149827f09be 0x176c19883330286 0x2be40c1400b81f6 0x58465b4015808e) (w 0x4fc412888910de 0x24d455b81768057 0x1c8c38d868d1196 0xaec143802b0bce)) (q (w 0x2cc05a8009002a 0x139c2c284850942 0xec413f85fb09be 0xe2c1ca81430726) (w 0x176c00584d9024e 0xca4121800d05ea 0xcc407e831d0666 0x26000800f0006))))) (q (q (q (q (w 0x2e3fb829f1009 0x5669183111065 0x1a3400a800b0ff1 0x155420485e70e46) (w 0x30d4444400b8b2a 0x2c449813f104a 0x450280088017 0xabc09a8060802b)) (q (w 0x222408281aa8057 0x1dbc449813f104a 0x2cd40ed82ee8063 0xb841c08111088a) (w 0x201417186d71196 0x13c438c871b0fee 0xc401284090bce 0xccc19482870016))) (q (q (w 0x2419880fd063a 0xc121836d0576 0xea4093835b001a 0x176c0078001002a) (w 0x174400040038002 0x313c0e780068013 0x8c43718050800f 0x1f5442f876f027e)) (q (w 0x6a00ac00d006e 0xf1401487bd0ffa 0x13424284b71062 0x74c001838d05c2) (w 0xb4c00680370572 0x407e8025001e 0x74c00080fd02e2 0xf1200dc0bf001e)))) (q (q (q (w 0xc6204838d053e 0x7425085950841 0x9400d803109b2 0xe441bc85db002a) (w 0x3401b8009013e 0x2fc058800705a6 0x50c0e98003077e 0x1e00780010716)) (q (w 0x1a00dc01f09f9 0x4007801b0bba 0x2400a40078006 0xd6c1b682f506ce) (w 0xe441bc8001000e 0x260078143013e 0x564de815711f9 0x1d1c5eb80570ffd))) (q (q (w 0x9c01480150ffa 0xb8407e81f304fe 0xdb401b82f5071a 0x1f3200ac35b06ce) (w 0x543de87cb01e2 0x6b42ed836705ea 0x176c018401581fa 0x12ba00ec0250bca)) (q (w 0x1ef43fe87f703e2 0x235c3468679156e 0xbc2f387190e46 0x9400a801d09b2) (w 0xe440a1809f0012 0xdb401b82f506f2 0x3c003835b06ce 0x1e07d800d0002))))))) (q (q (q (q (q (q (w 0x2610381430035 0x74402284b500b9 0xb40604015800a 0x74402280670972) (w 0x3245e8401b800a 0x6c26281651536 0xdb40e880f9002a 0xe5407e80050136)) (q (w 0x1c00483ab0286 0x6b400780010006 0x51c000800f01fa 0x407e800303a2) (w 0x1382002c00f000e 0xf3c13f886f0942 0x1744005888909b2 0xd6c01b82f5027e))) (q (q (w 0x241bc836706da 0x15c02c87fe802b 0x13c43fe874705c6 0x179400584d9005e) (w 0xd9c1bc8143002a 0xbd42ca835b06da 0x1400681470012 0x4001800701a6)) (q (w 0x600085db001e 0x2400083ad01f5 0x60078003000e 0xe07a80ef0e21) (w 0xedc1df81c70285 0x50c0db83b8800b 0x67416780aa800f 0xb4c00383708013)))) (q (q (q (w 0x2002c19d000a 0xe2c01540078a2a 0x362ef80008017 0xcc413681d50779) (w 0x42b5820b059e 0x562e98000801f 0x200dc5d90001 0x270c000401d8bc2)) (q (w 0x963a48000803f 0x2013c9c70001 0x15ac0004029920e 0xb614b80008057) (w 0x2017c1290001 0x1c00840018866 0x460ae817c800f 0x7a014c2350051))) (q (q (w 0x7e015802d10fa 0x1a014c4f50051 0x4244c5402d8486 0x96012821d141e) (w 0xc61fb86070059 0x10ea01ac1e90ff5 0x230457d40378c0e 0xff4016883d07be)) (q (w 0x3418986071116 0x29fc01c403d8016 0xbfc18183790212 0x100c1f88027043a) (w 0x235c34682eb019a 0xb41ef87190e46 0x1b8c303888b104e 0xf419880090626))))) (q (q (q (q (w 0x724018800d0016 0x92a004c0c70052 0xca005c21f03ce 0x11fc01183710286) (w 0x602011c19d0612 0x8c27084e70282 0x1419e8477073a 0x10a011c309033a)) (q (w 0x17dc3cc802788ee 0x1f5c00c82d903de 0x34303888b104e 0x1f5c16c83dc8053) (w 0x181c445882710e2 0x2400680230052 0x183401040098626 0x2600480c68043))) (q (q (w 0x90c003841107bd 0x181c413800d1116 0x21c2003c3130012 0x12246aa8895004a) (w 0x22fc46b871b0bce 0x344458cb70d06 0x181c00c87d7104e 0x740048313000e)) (q (w 0x131c26840078036 0x7640a78675098a 0xd141a3886f0542 0x1a64471898b0e4a) (w 0x1a0c345810911ae 0x63c57d89dd1126 0x50c41d809f0be2 0xa4c15783790716)))) (q (q (q (w 0xb64006888910be 0x4fc3cb8007104a 0x660138009800e 0x25d400f80030021) (w 0x2fc003802b0662 0x139c15781430172 0xe0e8829308ee 0x744002819d0025)) (q (w 0xb041098a38800b 0x1f542b280050b32 0x50c21c84430006 0xabc27385a909ea) (w 0x20941498477002e 0x21bc00481d1027e 0xf62001c0070032 0x22c4004829309ae))) (q (q (w 0x59c1b14005800e 0xe2c0e8800f126e 0x2c01d400f872a 0x235c34c8625153a) (w 0x16fc2cc85890b2e 0x233413386830d12 0x17c400787d50aca 0xe2c0a1883b013e)) (q (w 0x217c3b78293055e 0x3ac2668009104a 0x4fc001800d1112 0x1c002886f1162) (w 0x6c0038d3b003a 0xdc002c0410007 0x1b40174007801a 0x8401a40018002)))))) (q (w 0xc0038001000a 0x34e2000c01b003a 0x6c00088b1000a 0x1e1002a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h28 h30 h48 h56 h58 h59 h63 h64 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z887,Z1842,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z285,(R Z4130 u63 63),Z285,Z285⟩,(R (R Z1075 u69 69) u117 117),(R Z2221 u123 123),Z3534⟩,⟨Z489,(R (R Z1364 u28 28) u59 59),(R Z2482 u128 128),Z3792⟩,⟨Z702,Z1565,(R Z2699 u120 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4043 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3331⟩,⟨⟨(R u7 Z335 7),(R (R Z4152 u48 48) u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1141 7),Z2254,Z3613⟩,⟨Z526,Z1427,(R Z2565 u58 58),Z3863⟩,⟨(R u71 Z745 71),Z1598,Z2772,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4065,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,Z2055,Z3384⟩,⟨Z386,(R u56 Z1195 56),(R u109 (R u101 Z2311 101) 109),Z3665⟩,⟨Z588,Z1447,(R u56 Z2648 56),Z3899⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),(R u56 Z2882 56),Z3983⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,Z1015,(R Z2143 u58 58),Z3469⟩,⟨Z454,(R u57 Z1248 57),Z2371,Z3726⟩,⟨(R u109 Z641 109),Z1536,(R u56 Z2664 56),Z3922⟩,⟨(R u65 Z849 65),(R (R Z1761 u97 97) u102 102),(R u122 (R u121 Z2981 121) 122),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,Z1853,(R u64 Z3277 64)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4137,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1102 u30 30),Z2226,Z3568⟩,⟨Z493,Z1384,(R Z2487 u128 128),Z3828⟩,⟨(R u7 Z713 7),Z1582,(R u56 Z2755 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4049 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u37 Z1911 37),Z3337⟩,⟨⟨(R u7 Z341 7),(R Z4157 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),Z2258,Z3633⟩,⟨Z541,Z1431,(R Z2615 u59 59),Z3873⟩,⟨Z758,Z1633,Z2806,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z986,(R u57 Z2080 57),Z3390⟩,⟨(R u65 Z418 65),Z1209,Z2346,Z3691⟩,⟨Z596,(R Z1471 u30 30),(R u56 Z2652 56),Z3904⟩,⟨Z799,Z1712,(R u57 Z2926 57),Z3988⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z1020,Z2170,Z3491⟩,⟨Z458,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u109 Z2411 109),Z3756⟩,⟨Z654,Z1540,Z2676,(R Z3926 u48 48)⟩,⟨Z868,Z1787,(R u122 Z3092 122),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4033 u63 63),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z906,Z1861,Z3318⟩,⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1118,Z2233,Z3574⟩,⟨Z503,(R (R Z1391 u89 89) u123 123),(R u57 Z2499 57),Z3835⟩,⟨(R u7 Z722 7),Z1586,(R u56 Z2764 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨⟨(R u71 Z363 71),Z4165,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1171 71),Z2262,Z3645⟩,⟨Z551,Z1437,Z2626,Z3877⟩,⟨(R Z780 u48 48),Z1638,Z2850,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,(R Z996 u28 28),Z2126,Z3432⟩,⟨Z443,Z1220,(R (R Z2351 u45 45) u48 48),Z3712⟩,⟨Z602,(R Z1497 u125 125),Z2656,Z3908⟩,⟨Z803,Z1728,(R u122 (R u121 Z2973 121) 122),Z3993⟩⟩,⟨⟨⟨Z191,Z4112,Z191,Z191⟩,Z1025,(R Z2194 u59 59),Z3508⟩,⟨Z469,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2418,Z3778⟩,⟨(R Z675 u30 30),Z1546,Z2683,Z3934⟩,⟨Z876,(R (R Z1813 u97 97) u103 103),(R u57 Z3112 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,Z1868,Z3323⟩,⟨⟨(R u71 Z328 71),(R Z4147 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1128,Z2243,Z3589⟩,⟨Z515,Z1423,Z2551,Z3858⟩,⟨(R u71 Z736 71),Z1592,(R u56 Z2768 56),Z3958⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,Z954,Z2011,Z3373⟩,⟨(R u71 Z367 71),Z1182,Z2268,Z3656⟩,⟨(R Z571 u28 28),Z1442,(R (R Z2642 u113 113) u123 123),Z3895⟩,⟨Z788,(R Z1655 u128 128),(R u56 Z2863 56),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,Z1002,(R Z2138 u58 58),Z3439⟩,⟨Z450,(R u57 Z1239 57),(R u109 Z2359 109),Z3718⟩,⟨(R u109 Z629 109),Z1529,(R u56 Z2660 56),Z3916⟩,⟨(R u1 Z823 1),Z1735,(R u122 (R u121 Z2977 121) 122),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z267,(R Z4118 u48 48),Z267,Z267⟩,Z1051,Z2205,Z3515⟩,⟨Z479,Z1341,Z2463,Z3784⟩,⟨Z697,Z1553,Z2693,(R Z3938 u63 63)⟩,⟨Z880,Z1822,(R (R Z3183 u30 30) u58 58),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,Z1843,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z287,Z4132,Z287,Z287⟩,Z1076,(R (R Z2222 u105 105) u123 123),Z3563⟩,⟨Z490,(R (R Z1365 u28 28) u59 59),(R Z2484 u128 128),Z3820⟩,⟨Z704,(R Z1577 u63 63),(R u37 Z2719 37),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u37 Z1906 37),Z3333⟩,⟨⟨(R u7 Z336 7),Z4153,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1146 7),Z2255,Z3616⟩,⟨Z529,Z1428,(R Z2566 u58 58),Z3864⟩,⟨(R u71 Z748 71),Z1600,Z2773,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3385⟩,⟨Z387,(R u56 Z1197 56),(R u109 (R u101 Z2317 101) 109),Z3666⟩,⟨Z593,(R Z1468 u30 30),Z2649,Z3900⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨Z182,(R Z4101 u63 63),Z182,Z182⟩,Z1017,Z2154,Z3471⟩,⟨Z455,(R u57 Z1251 57),Z2382,Z3746⟩,⟨(R u109 Z644 109),Z1537,(R u56 Z2665 56),Z3923⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1763 u97 97) u102 102),(R u122 (R u121 Z2982 121) 122),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1856,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u7 Z303 7),Z4138,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1103,Z2227,Z3569⟩,⟨Z496,(R Z1388 u89 89),(R u57 Z2490 57),Z3829⟩,⟨(R u7 Z714 7),Z1583,Z2758,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,(R u37 Z1912 37),Z3339⟩,⟨⟨(R u7 Z342 7),Z4159,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2259,Z3635⟩,⟨Z545,Z1432,(R Z2616 u59 59),Z3874⟩,⟨Z759,Z1634,(R u56 Z2807 56),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4072 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z992 u28 28),Z2117,Z3401⟩,⟨(R u65 Z424 65),Z1210,Z2347,Z3707⟩,⟨Z597,Z1476,(R u56 Z2653 56),Z3905⟩,⟨Z800,Z1724,(R u57 Z2927 57),Z3990⟩⟩,⟨⟨⟨Z186,(R Z4107 u48 48),Z186,Z186⟩,Z1021,Z2179,Z3498⟩,⟨Z459,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u109 Z2412 109),Z3763⟩,⟨Z659,Z1541,Z2677,Z3927⟩,⟨Z871,Z1788,(R u122 Z3093 122),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z909,Z1863,Z3319⟩,⟨⟨(R u71 Z320 71),Z4144,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,Z2237,Z3577⟩,⟨Z509,(R Z1392 u123 123),(R u57 Z2503 57),Z3839⟩,⟨(R u7 Z723 7),Z1588,(R u56 Z2765 56),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u37 (R u7 Z1971 7) 37),Z3357⟩,⟨⟨(R u71 Z364 71),(R Z4166 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),Z2264,Z3651⟩,⟨Z564,Z1438,Z2627,Z3878⟩,⟨(R Z782 u48 48),Z1646,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3974⟩⟩,⟨⟨⟨Z158,(R Z4078 u63 63),Z158,Z158⟩,Z997,Z2128,Z3433⟩,⟨Z444,Z1222,(R (R Z2353 u45 45) u48 48),Z3713⟩,⟨Z605,(R (R Z1499 u89 89) u125 125),Z2657,Z3909⟩,⟨Z804,Z1729,(R u122 (R u121 Z2974 121) 122),Z3994⟩⟩,⟨⟨⟨Z247,(R Z4113 u63 63),Z247,Z247⟩,Z1028,(R Z2195 u59 59),Z3509⟩,⟨Z470,Z1328,(R u109 Z2420 109),Z3780⟩,⟨(R Z678 u30 30),Z1548,Z2687,Z3935⟩,⟨Z877,(R (R Z1814 u97 97) u103 103),(R u57 Z3123 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,Z916,Z1869,Z3324⟩,⟨⟨(R u71 Z330 71),(R Z4148 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),(R Z2249 u48 48),Z3591⟩,⟨Z522,Z1424,Z2560,Z3859⟩,⟨(R u71 Z739 71),Z1594,(R u56 Z2769 56),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z958,(R u56 Z2023 56),Z3375⟩,⟨(R u71 Z368 71),(R u56 Z1189 56),Z2269,Z3658⟩,⟨(R Z572 u28 28),Z1443,(R (R Z2644 u113 113) u123 123),Z3896⟩,⟨Z790,(R Z1656 u128 128),(R u64 (R u56 Z2867 56) 64),Z3980⟩⟩,⟨⟨⟨Z164,(R Z4089 u48 48),Z164,Z164⟩,Z1006,(R Z2140 u58 58),Z3446⟩,⟨Z451,(R u57 Z1242 57),(R u109 Z2365 109),Z3721⟩,⟨Z631,Z1530,Z2661,Z3917⟩,⟨(R u1 Z830 1),Z1737,(R u122 (R u121 Z2978 121) 122),Z3999⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4120,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1054,(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨Z480,Z1352,Z2466,Z3786⟩,⟨Z699,Z1554,(R Z2694 u120 120),Z3939⟩,⟨Z882,Z1833,(R (R Z3208 u125 125) u128 128),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1844,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z290,(R Z4133 u48 48),Z290,Z290⟩,(R Z1098 u30 30),Z2223,Z3564⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),(R Z2485 u128 128),Z3823⟩,⟨Z705,Z1580,Z2753,Z3944⟩⟩,⟨⟨⟨Z61,Z4047,Z61,Z61⟩,Z926,(R u37 Z1907 37),Z3335⟩,⟨⟨(R u7 Z339 7),Z4155,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2256,Z3620⟩,⟨Z538,Z1429,(R Z2567 u58 58),Z3866⟩,⟨(R u71 Z749 71),Z1606,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,(R u57 Z2067 57),Z3386⟩,⟨Z410,(R u56 Z1200 56),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3668⟩,⟨Z594,(R Z1469 u30 30),Z2650,Z3901⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),Z3985⟩⟩,⟨⟨⟨Z183,Z4103,Z183,Z183⟩,Z1018,Z2161,Z3472⟩,⟨Z456,(R u57 Z1253 57),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3750⟩,⟨(R Z646 u69 69),Z1538,(R u56 Z2666 56),Z3924⟩,⟨Z864,Z1765,Z3052,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z904,Z1857,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u7 Z305 7),(R Z4139 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1106,Z2231,Z3570⟩,⟨Z497,(R (R Z1389 u89 89) u123 123),(R u57 Z2493 57),Z3830⟩,⟨(R u7 Z719 7),Z1584,Z2760,Z3949⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u37 Z1913 37),Z3351⟩,⟨⟨(R u71 Z361 71),Z4160,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),Z2260,Z3641⟩,⟨Z546,Z1433,(R Z2618 u59 59),Z3875⟩,⟨Z769,Z1635,(R u56 Z2813 56),Z3971⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R Z994 u28 28),Z2122,Z3410⟩,⟨Z440,Z1213,Z2348,Z3708⟩,⟨Z598,(R (R Z1495 u89 89) u125 125),(R u56 Z2654 56),Z3906⟩,⟨Z801,Z1726,(R u57 Z2928 57),Z3991⟩⟩,⟨⟨⟨Z187,Z4108,Z187,Z187⟩,Z1022,(R Z2191 u59 59),Z3500⟩,⟨Z460,(R (R Z1312 u28 28) u58 58),Z2414,Z3775⟩,⟨Z667,Z1542,Z2681,Z3928⟩,⟨Z873,Z1791,(R (R Z3103 u123 123) u128 128),(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,Z912,Z1866,Z3321⟩,⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,Z2238,Z3578⟩,⟨Z512,(R (R Z1393 u89 89) u123 123),Z2541,Z3841⟩,⟨(R u7 Z725 7),Z1589,(R u56 Z2766 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u37 (R u7 Z1973 7) 37),Z3359⟩,⟨⟨(R u71 Z365 71),(R Z4167 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2266,Z3652⟩,⟨(R Z569 u28 28),Z1439,Z2630,Z3879⟩,⟨(R Z783 u48 48),Z1653,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3977⟩⟩,⟨⟨⟨Z161,Z4081,Z161,Z161⟩,Z999,Z2130,Z3436⟩,⟨Z446,Z1225,(R u109 Z2356 109),Z3715⟩,⟨(R (R Z621 u5 5) u45 45),Z1527,(R u56 Z2658 56),Z3910⟩,⟨Z806,Z1732,(R u122 (R u121 Z2975 121) 122),Z3996⟩⟩,⟨⟨⟨Z261,Z4114,Z261,Z261⟩,Z1032,(R Z2196 u59 59),Z3512⟩,⟨Z477,Z1331,(R u109 Z2424 109),Z3782⟩,⟨Z680,Z1550,Z2688,Z3936⟩,⟨Z878,(R (R Z1817 u97 97) u103 103),Z3158,(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4041,(R u1 Z42 1),(R u1 Z42 1)⟩,Z917,Z1870,Z3327⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4150 u48 48),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u7 Z1137 7),Z2250,Z3593⟩,⟨Z523,Z1425,(R Z2562 u58 58),Z3861⟩,⟨(R u71 Z740 71),Z1595,Z2770,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u56 Z2030 56),Z3380⟩,⟨(R u71 Z369 71),Z1193,Z2273,Z3661⟩,⟨Z576,Z1444,(R (R Z2646 u113 113) u123 123),Z3897⟩,⟨Z791,(R Z1657 u128 128),(R u64 (R u56 Z2868 56) 64),Z3981⟩⟩,⟨⟨⟨Z178,Z4091,Z178,Z178⟩,Z1008,(R Z2141 u58 58),Z3456⟩,⟨Z452,(R u57 Z1244 57),Z2367,Z3722⟩,⟨(R u109 Z632 109),Z1534,Z2662,Z3919⟩,⟨Z833,Z1754,(R u122 (R u121 Z2979 121) 122),Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4126,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1072 u69 69) u117 117),(R (R Z2219 u105 105) u123 123),Z3530⟩,⟨Z481,Z1358,Z2470,Z3789⟩,⟨Z700,Z1559,(R Z2695 u120 120),Z3940⟩,⟨Z883,Z1839,Z3257,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1850,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4134,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R Z1101 u30 30),Z2225,Z3566⟩,⟨Z492,(R Z1367 u59 59),(R Z2486 u128 128),Z3827⟩,⟨(R u7 Z710 7),Z1581,(R u56 Z2754 56),Z3945⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u37 Z1910 37),Z3336⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2257,Z3632⟩,⟨Z540,Z1430,Z2594,Z3868⟩,⟨(R u71 Z751 71),(R (R Z1627 u28 28) u30 30),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4070,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z980,(R u57 Z2074 57),Z3388⟩,⟨(R u65 Z415 65),(R u56 Z1201 56),Z2329,Z3670⟩,⟨Z595,(R Z1470 u30 30),Z2651,Z3903⟩,⟨Z798,(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z3987⟩⟩,⟨⟨⟨Z184,Z4105,Z184,Z184⟩,Z1019,(R Z2165 u105 105),Z3477⟩,⟨Z457,Z1288,(R u109 Z2409 109),Z3752⟩,⟨Z652,Z1539,Z2667,(R Z3925 u48 48)⟩,⟨Z866,Z1773,(R (R (R Z3076 u28 28) u58 58) u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1860,Z3317⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4140 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,Z2232,Z3572⟩,⟨Z499,(R (R Z1390 u89 89) u123 123),(R u57 Z2497 57),Z3833⟩,⟨(R u7 Z720 7),Z1585,Z2762,Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u37 Z1914 37),Z3352⟩,⟨⟨(R u71 Z362 71),(R Z4161 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2261,Z3644⟩,⟨Z548,Z1434,(R Z2619 u59 59),Z3876⟩,⟨Z770,Z1637,(R Z2832 u63 63),Z3972⟩⟩,⟨⟨⟨Z155,Z4076,Z155,Z155⟩,(R Z995 u28 28),Z2124,Z3427⟩,⟨Z441,Z1219,Z2349,Z3710⟩,⟨Z599,(R (R Z1496 u89 89) u125 125),Z2655,Z3907⟩,⟨Z802,Z1727,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z190,Z4111,Z190,Z190⟩,Z1023,(R Z2193 u59 59),Z3505⟩,⟨Z467,(R (R Z1313 u30 30) u58 58),Z2415,Z3776⟩,⟨Z670,Z1545,Z2682,Z3933⟩,⟨Z875,Z1799,(R u57 Z3110 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z913,Z1867,Z3322⟩,⟨⟨(R u71 Z327 71),(R Z4146 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,Z2239,Z3579⟩,⟨Z514,Z1421,Z2548,Z3854⟩,⟨(R u71 Z733 71),Z1590,(R u56 Z2767 56),Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u37 (R u7 Z1974 7) 37),Z3372⟩,⟨(R u71 Z366 71),(R u71 Z1175 71),Z2267,Z3653⟩,⟨(R Z570 u28 28),Z1440,(R (R Z2641 u113 113) u123 123),Z3881⟩,⟨Z787,(R Z1654 u128 128),(R u56 Z2862 56),Z3978⟩⟩,⟨⟨⟨Z162,Z4085,Z162,Z162⟩,Z1000,Z2135,Z3437⟩,⟨Z447,(R Z1231 u120 120),(R u109 Z2358 109),Z3716⟩,⟨Z628,Z1528,(R u56 Z2659 56),Z3915⟩,⟨(R u1 Z814 1),Z1734,(R u122 (R u121 Z2976 121) 122),Z3997⟩⟩,⟨⟨⟨Z264,Z4116,Z264,Z264⟩,(R Z1046 u5 5),Z2203,Z3514⟩,⟨Z478,(R Z1335 u89 89),Z2427,Z3783⟩,⟨Z684,Z1551,Z2689,(R Z3937 u63 63)⟩,⟨Z879,Z1818,(R u64 Z3161 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u37 Z1873 37),Z3328⟩,⟨⟨Z334,(R Z4151 u48 48),Z334,Z334⟩,(R u7 Z1139 7),Z2251,Z3610⟩,⟨Z525,Z1426,(R Z2563 u58 58),Z3862⟩,⟨(R u71 Z742 71),Z1597,Z2771,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4064 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R Z2033 u48 48),Z3382⟩,⟨(R u71 Z370 71),Z1194,(R u109 (R u101 Z2304 101) 109),Z3663⟩,⟨Z577,Z1446,Z2647,Z3898⟩,⟨Z794,(R Z1658 u128 128),(R u64 (R u56 Z2874 56) 64),Z3982⟩⟩,⟨⟨⟨Z179,Z4097,Z179,Z179⟩,Z1010,(R Z2142 u58 58),Z3458⟩,⟨Z453,(R u57 Z1245 57),Z2368,Z3724⟩,⟨(R u109 Z635 109),Z1535,Z2663,Z3921⟩,⟨(R u65 Z840 65),(R (R Z1759 u97 97) u102 102),(R u122 (R u121 Z2980 121) 122),Z4001⟩⟩,⟨⟨⟨Z284,Z4128,Z284,Z284⟩,(R (R Z1073 u69 69) u117 117),(R (R Z2220 u105 105) u123 123),Z3531⟩,⟨Z482,(R (R Z1363 u28 28) u59 59),Z2472,Z3791⟩,⟨Z701,Z1564,(R Z2696 u120 120),Z3941⟩,⟨Z884,Z1840,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
