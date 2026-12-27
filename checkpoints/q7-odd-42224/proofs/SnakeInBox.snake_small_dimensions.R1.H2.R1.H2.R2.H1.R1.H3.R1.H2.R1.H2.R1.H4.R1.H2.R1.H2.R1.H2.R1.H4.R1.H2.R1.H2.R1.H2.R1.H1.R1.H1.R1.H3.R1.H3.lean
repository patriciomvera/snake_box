import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2206298 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 5436448837) (lf 16779067602)) (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 972895731106496662) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 1032316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178115550791936065562) (lf 1827025) (lf 3408201)) (node (lf 6375858207) (lf 1859779) (lf 1925227) (lf 3391869))) (node (node (node (lf 2483134469) (lf 102265856147496) (lf 2483134469) (lf 2483134469)) (lf 8486322024707295297670) (lf 909391) (lf 8389615675)) (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 14564384921) (lf 3391779)) (node (lf 48930482233367) (lf 68723839311901) (lf 15504007331) (lf 3391829)) (node (lf 10805829789) (lf 56630687899719) (lf 7315693645) (lf 10470088732))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 1044931881915957412) (lf 14430150867) (lf 69826438225983)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 8255135771) (lf 3440941)) (node (lf 972865490711134344) (lf 69823350956079) (lf 1062977070777794724) (lf 3318163)) (node (lf 15235063971) (lf 44535120437257) (lf 8523735143) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 13893025846) (lf 110511187370117) (lf 110511187370117)) (lf 129205167022243) (lf 121510330671253) (lf 3514795)) (node (node (lf 14295408787) (lf 1032271) (lf 14295408787) (lf 14295408787)) (lf 93696104730989123407757334) (lf 14832853149) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 35738356228129) (lf 7047274569) (lf 3285391)) (node (lf 11611185315) (lf 8560262142083443769480) (lf 958547) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 6241755205) (lf 8523800679)) (node (node (lf 9961593105864873607174) (lf 1597504) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 48934106603593) (lf 3424537)) (node (lf 118208171548823) (lf 1126004373065261226) (lf 1712289) (lf 3539273)) (node (lf 12819095703) (lf 46734143692805) (lf 16040960235) (lf 3506557))) (node (node (node (lf 78582687194285503361908741) (lf 109962437656616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 22542605918217) (lf 1958095) (lf 8255266875)) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (lf 4362477613) (lf 14564368585) (lf 3375401)) (node (lf 84628054144109948558278664) (lf 12685107357) (lf 107598678076773038304280644) (lf 3539285)) (node (lf 10805780625) (lf 127008023060679) (lf 68726792429613) (lf 11543830572))) (node (node (node (lf 1630343) (lf 116559775957036) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 14430134419) (lf 14093884496544365527102)) (node (node (lf 945840594210685075) (lf 13422788680) (lf 945840594210685075) (lf 945840594210685075)) (lf 1343636) (lf 14832853147) (lf 3408183)) (node (lf 32437539397651) (lf 69823216705591) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 1017906985415508131) (lf 99135754527523827993837576) (lf 7449976937) (lf 14362402902))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 990910679573102740) (lf 3195149)) (node (node (lf 14295441557) (lf 126458065109076) (lf 14295441557) (lf 14295441557)) (lf 12282282134) (lf 995415378645057692) (lf 3350935)) (node (lf 6936696433977169445004) (lf 11806208975238779568176) (lf 7047258153) (lf 3457393)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 974931) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 14832738501) (lf 7986798647)) (node (node (lf 1433759) (lf 14227767360) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 14564384981) (lf 3195163)) (node (lf 118209782210711) (lf 35738222026797) (lf 7181475939) (lf 3260747)) (node (lf 18144022470681) (lf 125908377215173) (lf 16846250155) (lf 3408255))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 89462576903014139050622984) (lf 12396576851988690042896) (lf 14020088513050675347548)) (node (node (lf 14026940553) (lf 15435874371) (lf 14026940553) (lf 14026940553)) (lf 4362477585) (lf 1777817) (lf 3506473)) (node (lf 84628054252200188107194376) (lf 1564735) (lf 107598678076771388835266596) (lf 3473751)) (node (lf 2885984291) (lf 1646665) (lf 130307497500845) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 11543740460) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 102762974726248130400632900) (lf 3227907)) (node (node (lf 46731190509587) (lf 14362001487) (lf 46731190509587) (lf 46731190509587)) (lf 31339772796967) (lf 68725718605909) (lf 3522871)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 1071984270166999206) (lf 3539301)) (node (lf 24741763391493) (lf 128106595147913) (lf 1657385143260479568) (lf 15436144742))) (node (node (node (lf 1155085) (lf 12482797626) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 103367511405016791359471638) (lf 3244303)) (node (node (lf 14295408773) (lf 126458199326806) (lf 14295408773) (lf 14295408773)) (lf 35737953558553) (lf 69825364418591) (lf 3473729)) (node (lf 8117414157133615890572) (lf 11806208974138999439392) (lf 128108608659657) (lf 3391859)) (node (lf 125905692565637) (lf 1925325) (lf 1007667) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 10469998620) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 14832738445) (lf 2056315)) (node (node (lf 1187857) (lf 1015872) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 14564384969) (lf 3440925)) (node (lf 1253401) (lf 68723570860077) (lf 15504023779) (lf 3244369)) (node (lf 35736342732825) (lf 7822338331541218279556) (lf 8389501035) (lf 3539327))) (node (node (node (lf 1105927) (lf 11275321384) (lf 1105927) (lf 1105927)) (lf 89464347826477860678565896) (lf 5839167571) (lf 114852565098911132447113276)) (node (node (lf 3422773267) (lf 1032259) (lf 3422773267) (lf 3422773267)) (lf 97318457376912) (lf 6241869907) (lf 3309867)) (node (lf 119307280490633) (lf 69823350956091) (lf 1062977070778040516) (lf 3490139)) (node (lf 6644129827) (lf 48933703852103) (lf 130307430383788) (lf 1597575))) (node (node (node (lf 79791760533807327459983364) (lf 12214362166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 102762974726246480931749908) (lf 3326211)) (node (node (lf 10268876947) (lf 15435874383) (lf 10268876947) (lf 10268876947)) (lf 93694038668630720082395158) (lf 68725718556701) (lf 3277113)) (node (lf 981886983952621714) (lf 105015844126878) (lf 1908841) (lf 3457383)) (node (lf 10773096719422698307588) (lf 8560262142083443769540) (lf 1657384043480219696) (lf 1106046))) (node (node (node (lf 9887797112474236461060) (lf 13893058618) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707655931444491223180) (lf 118211661586583) (lf 3358995)) (node (node (lf 47830433718291) (lf 15301836900) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 14967070935) (lf 3211591)) (node (lf 4228112411) (lf 811075) (lf 15638241449) (lf 3449251)) (node (lf 30239321546787) (lf 1925315) (lf 111830139851395718072385586) (lf 10201563160))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 6241787981) (lf 8389566565)) (node (node (lf 918820095555379332) (lf 12483264570) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243499) (lf 999917878962077846) (lf 3227927)) (node (lf 100615582834835) (lf 105016045559979) (lf 1826977) (lf 3424585)) (node (lf 12819112095) (lf 1613893) (lf 7449976939) (lf 3416479))) (node (node (node (lf 4630618117) (lf 11274813480) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 1712335) (lf 8523833451)) (node (node (lf 3288473609) (lf 1695939) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 14564368585) (lf 3309861)) (node (lf 18143619751945) (lf 68723570745373) (lf 15772442787) (lf 3424597)) (node (lf 10805829785) (lf 98530627489893313900199942) (lf 7315693613) (lf 11274616839))) (node (node (node (lf 1122439) (lf 109962706092076) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 14698586323) (lf 14093884496544902529118)) (node (node (lf 14161191059) (lf 117661166649416) (lf 14161191059) (lf 14161191059)) (lf 12684927125) (lf 104576584825608357357961242) (lf 3457325)) (node (lf 972865490711117960) (lf 69823350956063) (lf 1892455) (lf 3342687)) (node (lf 11476983971) (lf 48933166948361) (lf 7449927727) (lf 14227767303))) (node (node (node (lf 110512261111941) (lf 116560447045686) (lf 110512261111941) (lf 110512261111941)) (lf 1053937981860438178) (lf 990910679573217476) (lf 3547567)) (node (node (lf 86321931657349) (lf 1695870) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730988573316399126) (lf 14832804045) (lf 3277117)) (node (lf 85837127663780156267462668) (lf 35738356162593) (lf 7047274537) (lf 3375473)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 958515) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 5167947789) (lf 8523800663)) (node (node (lf 1302673) (lf 13422362688) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 48934106603545) (lf 3473689)) (node (lf 118209782161559) (lf 1126004373065261210) (lf 999920078052524192) (lf 3162443)) (node (lf 14966579351) (lf 55531042086981) (lf 16846266603) (lf 3539325))) (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 31339370061863) (lf 1712209) (lf 16846250171)) (node (node (lf 9731940489) (lf 14362894422) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 14564368537) (lf 3408169)) (node (lf 84628054252200188107210772) (lf 103916399599773) (lf 107598678076773038304280612) (lf 3359063)) (node (lf 725166411895472272) (lf 7896134315035445444742) (lf 59930162339885) (lf 12214255623))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 8043744303020015894674) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 13422805064) (lf 1220629) (lf 1220629)) (lf 12617810068) (lf 14967070931) (lf 3424567)) (node (lf 50029725442067) (lf 69823216705583) (lf 108203214782563847118569510) (lf 3424613)) (node (lf 1351717) (lf 99135754527527676485877768) (lf 7449976913) (lf 15301640199))) (node (node (node (lf 6198790635083801870468) (lf 12214829110) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 59926403915789) (lf 1761367) (lf 3326221)) (node (node (lf 10537312389) (lf 14228095060) (lf 10537312389) (lf 10537312389)) (lf 104465886920854) (lf 1826911) (lf 3375425)) (node (lf 8117414157133615939732) (lf 11806208975238779568160) (lf 57731139051561) (lf 3482023)) (node (lf 15369314469) (lf 1695949) (lf 974899) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 15906480325) (lf 7986667575)) (node (node (lf 1695903) (lf 14362001472) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 119311441764553) (lf 3244315)) (node (lf 6715326495144419672198) (lf 35738222026781) (lf 6778806307) (lf 3342667)) (node (lf 35736342749213) (lf 125907571875973) (lf 9224444023324234498218) (lf 3441023))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582308) (lf 14027432137) (lf 14020088513050675347516)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 14564270233) (lf 3522857)) (node (lf 84122774184073) (lf 35738356244535) (lf 107598678076773038304034852) (lf 3490135)) (node (lf 2886000675) (lf 44535120453701) (lf 130307833233612) (lf 524295))) (node (node (node (lf 40133852274697) (lf 11543756844) (lf 40133852274697) (lf 40133852274697)) (lf 10994520702001000833058) (lf 102762089264516544363790356) (lf 3252619)) (node (node (lf 46731190542357) (lf 14362992726) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930791) (lf 68725718605853) (lf 3178809)) (node (lf 102814874558611) (lf 96114251527134608856825886) (lf 1044962122311188646) (lf 3359079)) (node (lf 55528357437477) (lf 119310502109321) (lf 1657385143260479536) (lf 1015815))) (node (node (node (lf 24740957921293) (lf 13087752250) (lf 24740957921293) (lf 24740957921293)) (lf 103915728511147) (lf 103367511432038389123694614) (lf 3260687)) (node (node (lf 7822122132367603810436) (lf 14362312790) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772715033) (lf 12913148743045081579550) (lf 3522881)) (node (lf 2214846491) (lf 565315) (lf 15638257865) (lf 3424627)) (node (lf 15369281669) (lf 1794255) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 10470015004) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 663631) (lf 8523849851)) (node (node (lf 1140957193) (lf 1032256) (lf 1140957193) (lf 1140957193)) (lf 35737416622121) (lf 1777879) (lf 3522845)) (node (lf 18143619768341) (lf 68723570860061) (lf 15772459235) (lf 3260753)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 59930565189677) (lf 10200743943))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 6107603027) (lf 14020088509751603462204)) (node (node (lf 5570256915) (lf 1597566) (lf 5570256915) (lf 5570256915)) (lf 3959873587) (lf 6241869851) (lf 3326251)) (node (lf 720660063086346376) (lf 35738356211759) (lf 1062977070778040484) (lf 3277149)) (node (lf 87650737709102135901454371) (lf 44535120453641) (lf 1957999) (lf 13422362631))) (node (node (node (lf 79791760605864921497911300) (lf 13087719478) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 102762974726248130400518164) (lf 3350935)) (node (node (lf 117108257235091) (lf 15436734566) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407855654) (lf 68725718491165) (lf 3326265)) (node (lf 1286173) (lf 35738356260921) (lf 7047274597) (lf 3506535)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 974965) (lf 85772107743256))) (node (node (node (lf 9887797121270329483268) (lf 116560715481146) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709974640019669132) (lf 122609976533143) (lf 3391763)) (node (node (lf 30238650343447) (lf 15301853284) (lf 30238650343447) (lf 30238650343447)) (lf 94902964506261946789871642) (lf 14967038111) (lf 3227975)) (node (lf 6375596059) (lf 1614019) (lf 128108474212521) (lf 3187075)) (node (lf 56627600613411) (lf 1925339) (lf 2056419) (lf 10201579544))))) (node (node (node (node (node (lf 1106053) (lf 10469507100) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 7315529805) (lf 8389566549)) (node (node (lf 253969) (lf 12483280954) (lf 253969) (lf 253969)) (lf 4228243495) (lf 999917328870719638) (lf 3375385)) (node (lf 118207768879251) (lf 138001528627387) (lf 1810641) (lf 3457353)) (node (lf 10671579287) (lf 46734412161093) (lf 7181459499) (lf 3441021))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 1695943) (lf 8523833435)) (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 3288703017) (lf 1777877) (lf 3227943)) (node (lf 48930482233353) (lf 11658900734477227884572) (lf 1876069) (lf 3473749)) (node (lf 10805813401) (lf 98531217785703672605851654) (lf 8389501005) (lf 11275395112))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 1044931881915957384) (lf 14295916691) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 1540260) (lf 14967087323) (lf 3522861)) (node (lf 1269787) (lf 34638576148527) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 15235080355) (lf 48933703852041) (lf 8523735087) (lf 14228185172))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 990910679573217428) (lf 3227913)) (node (node (lf 10537345173) (lf 117661971955796) (lf 10537345173) (lf 10537345173)) (lf 12752183462) (lf 14832803997) (lf 3326269)) (node (lf 85837127663781805736230924) (lf 35738222010417) (lf 57731273269289) (lf 3408241)) (node (lf 15369281699) (lf 745549) (lf 1007735) (lf 10201071640)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 7315628109) (lf 8523800631)) (node (node (lf 1433745) (lf 647232) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 48934106505241) (lf 3490073)) (node (lf 100615985488019) (lf 1126003273486385306) (lf 1859683) (lf 3195211)) (node (lf 14966841503) (lf 55531042021381) (lf 16846282987) (lf 3359103))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 5436448841) (lf 16846119099)) (node (node (lf 10805715081) (lf 15301640259) (lf 10805715081) (lf 10805715081)) (lf 4362477609) (lf 1777865) (lf 3424553)) (node (lf 84628054252196339615170568) (lf 12684992669) (lf 107598382910851810972958756) (lf 3408215)) (node (lf 1335331) (lf 8486430125394151096454) (lf 68726792233005) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 125355869110316) (lf 22541666164741) (lf 22541666164741)) (lf 32438613270563) (lf 1744981) (lf 3187075)) (node (node (lf 15944596496403) (lf 14227767375) (lf 15944596496403) (lf 15944596496403)) (lf 12617810068) (lf 16846151899) (lf 3473719)) (node (lf 50031738724379) (lf 69823216705567) (lf 128108608413863) (lf 3457381)) (node (lf 24741763391523) (lf 99135754527527676485861384) (lf 7449944113) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 12214845494) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 3162383)) (node (node (lf 117108525670533) (lf 14228111444) (lf 117108525670533) (lf 117108525670533)) (lf 104465886920854) (lf 69825364451415) (lf 3408193)) (node (lf 8117414157133615939724) (lf 11806208975238779502624) (lf 7047028777) (lf 3539313)) (node (lf 11611185285) (lf 1679555) (lf 1007715) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 13758931085) (lf 1908953)) (node (node (lf 1695919) (lf 15301640256) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14564384981) (lf 3277083)) (node (lf 7895918115861830975622) (lf 68723839311931) (lf 7181492323) (lf 3178833)) (node (lf 35736342749209) (lf 125908377247941) (lf 1941613) (lf 3473791))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 89464347790445215167578120) (lf 14027399313) (lf 14020088513050675216444)) (node (node (lf 1543675923) (lf 1015875) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 1794139) (lf 3195179)) (node (lf 88520954929289) (lf 35738356244527) (lf 130307766132933) (lf 3539287)) (node (lf 6644097059) (lf 57729259987013) (lf 130307833233580) (lf 1105984))) (node (node (node (lf 40134926016521) (lf 102266795671606) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 102762974726248130400632852) (lf 3285391)) (node (node (lf 46730922074117) (lf 15301640271) (lf 46730922074117) (lf 46730922074117)) (lf 31339772698647) (lf 68725718556749) (lf 3211577)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 3408231)) (node (lf 55528088969221) (lf 128106595131529) (lf 1657385143260282928) (lf 1106044))) (node (node (node (lf 24740957888517) (lf 109963645616186) (lf 24740957888517) (lf 24740957888517)) (lf 130304812916909) (lf 119311441748119) (lf 3293455)) (node (node (lf 1237015) (lf 14362329174) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 12913288357382577569822) (lf 3547567)) (node (lf 4228128799) (lf 581699) (lf 15638257833) (lf 3539315)) (node (lf 8412490009117514285188) (lf 1925327) (lf 811059) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 647239) (lf 8389615723)) (node (node (lf 3288473613) (lf 13422362691) (lf 3288473613) (lf 3288473613)) (lf 3288719401) (lf 14564384921) (lf 3178785)) (node (lf 18143619768329) (lf 35738221912093) (lf 15369789603) (lf 3342673)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 68726792478765) (lf 10201653272))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 5704933395) (lf 69827243663455)) (node (node (lf 82814444134824463330082835) (lf 13422420040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405347) (lf 6376087579) (lf 3375405)) (node (lf 972865490711134356) (lf 35738356211743) (lf 1044961022799544484) (lf 3211615)) (node (lf 11208532131) (lf 48933703852101) (lf 8523735147) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 129204227498147) (lf 117112149942421) (lf 3424517)) (node (node (lf 10537312403) (lf 1015887) (lf 10537312403) (lf 10537312403)) (lf 93696104730989123407855638) (lf 12839352759550854397980) (lf 3359035)) (node (lf 51129505521691) (lf 35738356260897) (lf 57731273498697) (lf 3539303)) (node (lf 11342749859) (lf 8560226109437932765320) (lf 1007733) (lf 92369177608216))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 999917878962176198) (lf 3490067)) (node (node (lf 47832447000599) (lf 15436054630) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 1004422578034032798) (lf 3342663)) (node (lf 4228112407) (lf 1630403) (lf 15638012073) (lf 3219847)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 2056403) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 5436448781) (lf 7852564565)) (node (node (lf 385041) (lf 548928) (lf 385041) (lf 385041)) (lf 7449600047) (lf 1777753) (lf 3408153)) (node (lf 100615985504407) (lf 855787295844155546) (lf 1810593) (lf 3490121)) (node (lf 12819095707) (lf 55531042054213) (lf 109412288176133265261609002) (lf 3473789))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 31338833174565) (lf 1827023) (lf 8523833403)) (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 14564368537) (lf 3309863)) (node (lf 84626873552489231146975240) (lf 12685107373) (lf 55531981545509) (lf 3490133)) (node (lf 10805813393) (lf 98531217821735768159698950) (lf 8389500973) (lf 11543085063))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 1044931881915941000) (lf 14698602707) (lf 14093884496544902398014)) (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 1540244) (lf 16846135515) (lf 3359031)) (node (lf 32437673631771) (lf 34638576148511) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 15235113123) (lf 99135754527527676485877828) (lf 131407344681134) (lf 14362001415))) (node (node (node (lf 110511187435657) (lf 125356540198966) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422562) (lf 972894631594852500) (lf 3178765)) (node (node (lf 10268876933) (lf 125358553464916) (lf 10268876933) (lf 10268876933)) (lf 12752183446) (lf 14832738461) (lf 3277119)) (node (lf 88521223397525) (lf 96716463925156082222497824) (lf 7047258185) (lf 3441009)) (node (lf 11611218085) (lf 876635) (lf 974947) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 7315496973) (lf 7986798679)) (node (node (lf 1695889) (lf 1695808) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 48933972287513) (lf 3522841)) (node (lf 118209782145171) (lf 1548349) (lf 6913040483) (lf 3244363)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 15772442795) (lf 3383707))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 31339370061861) (lf 5436416017) (lf 138004414546106)) (node (node (lf 11879456905) (lf 15302418532) (lf 11879456905) (lf 11879456905)) (lf 3288670225) (lf 14564270233) (lf 3457321)) (node (lf 84628054252200188107210760) (lf 103916332482716) (lf 107598678058756990325784612) (lf 3424599)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 130307900350637) (lf 12482723847))) (node (node (node (lf 40134925950981) (lf 126455380754476) (lf 40134925950981) (lf 40134925950981)) (lf 58826892337187) (lf 46734814781461) (lf 3195139)) (node (node (lf 46730922074131) (lf 14228774996) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 1810525) (lf 3506487)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 1071984270166999238) (lf 3506533)) (node (lf 55528088969251) (lf 114912455614661) (lf 7449747505) (lf 15435874311))) (node (node (node (lf 7379454313395251101828) (lf 12482773050) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 90673421238059478307651596) (lf 103367511432038939215151126) (lf 3211535)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 35737953558569) (lf 69825364451359) (lf 3440961)) (node (lf 8117414155484147122316) (lf 11806208975238511067168) (lf 15638257893) (lf 3359091)) (node (lf 15369347237) (lf 1794253) (lf 1007699) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 15906611405) (lf 1900760)) (node (node (lf 927837191354318982) (lf 15435874368) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 119311441764505) (lf 3391773)) (node (lf 7896026205551422750854) (lf 33539064438813) (lf 6913024035) (lf 3211601)) (node (lf 18143888220177) (lf 125908377182341) (lf 7315742821) (lf 3506559))) (node (node (node (lf 13221798021) (lf 11275305000) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678582280) (lf 1728595) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 1597564) (lf 1812127763) (lf 1812127763)) (lf 97318457409680) (lf 6376104027) (lf 3244331)) (node (lf 119307280507017) (lf 35738356244511) (lf 128108474179749) (lf 3359067)) (node (lf 3422904355) (lf 40136939708425) (lf 130307833036972) (lf 1597447))) (node (node (node (lf 40134926082057) (lf 12214337590) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318601250) (lf 102762974708232082422267924) (lf 3293443)) (node (node (lf 46731190509573) (lf 15302516836) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 51132995575837) (lf 3227961)) (node (lf 981871590655615122) (lf 105015911309487) (lf 1071983720075411622) (lf 3424615)) (node (lf 55528357404677) (lf 128107132035209) (lf 1657385142991847472) (lf 1032199))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486564) (lf 119311441649815) (lf 3326223)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 1405154423445192728) (lf 12913288357382309134366) (lf 3227973)) (node (lf 6375612447) (lf 680003) (lf 15638241481) (lf 3252619)) (node (lf 1368103) (lf 1794243) (lf 679987) (lf 126454038577176)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 778319) (lf 8389615707)) (node (node (lf 5435957261) (lf 13423370312) (lf 5435957261) (lf 5435957261)) (lf 4362477615) (lf 14564384969) (lf 3359011)) (node (lf 31338296188951) (lf 68723839311917) (lf 15772475619) (lf 3375445)) (node (lf 10625473221738958618640) (lf 1630279) (lf 8389501029) (lf 10469212167))) (node (node (node (lf 319495) (lf 11543248940) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 6107619411) (lf 69826975227967)) (node (node (lf 10134659219) (lf 13893173320) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 6107586587) (lf 3391789)) (node (lf 972861642219094152) (lf 69823350956087) (lf 1062975421309026468) (lf 3277151)) (node (lf 11476967587) (lf 57729796874309) (lf 7449960495) (lf 1695751))) (node (node (node (lf 92919001325701) (lf 12214460470) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 119311307415701) (lf 3482023)) (node (node (lf 117108525670547) (lf 1695868) (lf 117108525670547) (lf 117108525670547)) (lf 93696104703966975552176150) (lf 14832853205) (lf 3391803)) (node (lf 51129505521685) (lf 35738356228145) (lf 57731273498665) (lf 3359083)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 958563) (lf 94568200896536))) (node (node (node (lf 95118293049477) (lf 125356808634426) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 999917878962176150) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 15436071014) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124558541550665754) (lf 1827037) (lf 3375433)) (node (lf 6375596055) (lf 1728707) (lf 1049465172316979368) (lf 3375485)) (node (lf 56628003282983) (lf 1679437) (lf 1859795) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2206298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea424144e987d60fcc2744353853a0abc1a989bf011119ce3b086729493186c323439d86f60e72523c10508fd291621c8454948710a42128554933b0b9c17281071339262e2dd864487f70fc41fd47278e4e262c31d4a41887211c251fc5190a9d28f607a84eb08fd28ee12d81c88def1ddc37b46658eee199251cc8ff0c2221b251bc8f50c2621b251ac49b08fd28ce48c877e8833152448c86a88107106404147138e260fa248aca0f122a0daa518c327059528be097893306e1270e287855f138627bc2954a2d89ca128c234498985d20b9c1478988945700bc1ea806c9453180c2f885f50c72289e3a6852a944b10e4244838708ae26342944a238a2a145c4824a218bde115250fc0fb01ee24324e6c315139927b61c389ec943b0cb41624a1b935e115250cc74b0a51285e0fb8236941b15e45064a158c66284e4b085d8942308344b64a0f81fa184c16e4a0d8b3e23ea4c8c5290e9b26443a6468d93161a32505c6030d1f167c31946898ef21a22331c6630d1d19be337808894130e84503c50f0a89281607482c6940703bc1634a0187060f22357c6ef0d96274232fc65f0d5d27fe04487150ef619b24fec21305c927ee48882388d5b1de435649f983d60b12330c1f70d1a08dc33086b093ef0aec199820113a225cc11b491192221ab24fac10f05d127ce18989f28e1f1c3c1f449f383320daa4f8c2ad05ea015c11c8131126f1abc3b5868a8e4324dc39049ef8e921aaa4f6c50f0a5127ae085848093d312cc30b49e7870e159c29949e58a1e168c29549e38a5e17cc22b49e1870e26024efc10b05cd277624780570261276e10682e493b30e5429f41d183a208e239dc31106d11c4639d865587d21954388434583fa0d1416d49d78e8a1a32499c9110d11068e0d1893293ab042c17449d38a320ea42b88552936f15cc4db49d18c22080416d49cf8552169c4e6c621066618cc4e5c91d06d12726181832e938f14ac4e2c5ed0c65264e30189929387157c100823292ab17c42f589548e570c24183862d030a055a326c78f0e550a16053823304720a14044866d0c9a1a7438a819f00ae10c24e0c08906aa26fe33987610dcd13e628c83910ae214f2223c4f9088e11f24dec33f06d116362c686009377084c2a9470b8c9a1c2c1f449b98c3618ca4dbc3a9132a17fc2a9445b8c1a0cfc2e0856308b5028605180a106dd192e21c846e814b0f2405283c68c93192c2f28648936b189c17e49b38bd617c432349b18c420ccc31a891d06d926be3c287238ef21c8a4d6c60d06920b724d5c3910a7126a621d84d108b11c3638683e8934f0c9c18549a58622220a4d1c1eb059126860fb81c8933f0d2444d465b8cb61c4a4cdc30b061a060c4cd497192a21dfa3a9c9710ea52676108809684ef096c13b499b851a025a4ccc1e105951a5e3c18696932f084c121436786660d9a4cac3a90901264e30d85a90c65246e48d8548930f09c44c3863293231dac3c3498f872214f24c6c74d0ed61c924c5c7450f1126260c180968d37198c34d49878f0e1b0e3b586c2930b1d943a4c7830e91260e0ee82c48d8316a413886c10a65260621c84568d231df434846bf8f061afa4bfc0d9058d247e48f874892fb15dc30b46b58efa1ad2453c8a7002d25ee0f588c492f30e4429c85ff08c51b06360874b8ef21d2a439c8730f62005a4bbc5dd0bb625564aa836892eb1e341b6467f8ef619fa48bc333122d25ce36386a892e31e3c3b1496f81120fa4337877d0e1925b617282e9031204524b5c6f306e125a6252896589ca11924a4c91d06e124ee4648603118a1814460893b113e1ef44a480e1088a259429bc6150a6e119a4b3c4ab0c2d259630b88c90c0a129446049638882120249dc89f0f7a232430188c50c0a230416480e101e2005c28e893b12bf14f44aec45f0c2d24ee4648603118a181446082c901de202c07487eb058a0c3c2bc882912be222c0cc82f512ba169c421832710ea232c19c893a92c31e043b2495f855a222a4aec8c90c0623142bc88290ade231c2ac888b03320bd41b886f10cbe1da42e985c11195256e2e9864312b325443b1495781c20b1a4aac78d0c8924ee2ee85db0ade15e446388290b820ab4322836f0f1b24ec3c647578ef21d5a368c6630da1254e2bc853a92a31e3c3c6494f8eae1de43c9494d8b82174a4a5c19906e125260f281f3002d251e3c986cb8ef21b2a4a2c21305ca154c2aa851f0526171a4a1c7930e5f1de439749418886180249fc5df0bb624f6100854692771e3c3754939888211f249bc7830d0d1dbe2fc86350ede1e3c3bf40db81b61114232493589b218d2499c1a9012d24c63b785f8925f03bc165492d8c22151c2fa82de92571bf433bc0890cb619da494c38308ad249e0f7853a924b19843934923890e126c22a84391185248648e836a923f1e0c376491d8dda1e063c1878092371d1c48cc78f0ea5245e30882ef054208041b382db122b1bac363c78f0d8d244e003801103e924463bc86ee921f05940b080750292051c486c0030112193c3be866e8ca7000c328c6530ca1242e3b5874c8de7198c37949098f061c82483c0cb0595241600183e90ca21ddc38743fb87f613a22f0c6210c6506860d381a1012d0fe61fc801688b7080417785470bea0b6a229c4530bc2116a102c2050b86151a481c39108c5) (q (ReplayFast.packedGroup 6 0x1d741e583c908da11c42a2842d071213b407c8a2295331acc3318a94952f074c2954a95847208dc0e581f705920ba406580f502592a4e0fb8a9185ca0ba40c48a8f817e0452546c861002a002c0098770951706f410e4985930a174a544c0dd0ed52a1e17382e9150b0a3c10e4a838a3215bc29d4a818c4e29ca53fc577093e185a53ec54f0aa60a442e349d3875214644e9854f0522171c10d8589037a14ea4a1c643128611b253dc5950b76174a53cc62706721e361b4878d14e529de24f8a758ae6185a539c6090b8219120a7c14f11311d9e381876694e315ac1c389e294df034c40c48ab801622aa536c5730aa1298e02b856d04711fa617981310256014450f40bd887a03dc05e42a3854601cc1384779887a115217dc0150026002c3b5414f8cea23ac3fc88830fd22144188814f10321de417d414f82b6053c3fc48b78b46279a0a7c33305761cec37586c7141e2544480860d0c4e26b445b864701ee03ec0a747e98fd223aa4f2c49b11e51fa619982bb0ff219d44f288190332034c4f986eb0dde1b1c3448a0f13a227743f449e5865a279419682c701ba005c52bc1e10589279603f892b81d605c248bc0dd058d1b862b586e082b305c40b680dd02b122ee2ff847c829f12f40a786910e7a13ca45bc2a106220da417f86df0dd91cee150873a9167254432248af8692183415d82f3135a222416d48ab802a004c43948a7802a004c3af47e991e623f43f488c8914715cc464488983fa22221f4c4bd07d1227e125890c911307e450f485b854a1762420c6ad0ecd0e9e20e892b074d209e0e9860713c91de6150819906e21bac363848f06661de446482bb091623cc47e87e98fd2240233ac2ef05e21f7217dc2fb0666220a17dc19901a60a841b886ef0d1204c4028804d007604ac37689090dd61aec36388b511ba220c17d82bb0ce9202628c86298a7a14ec260c41307310bee07b80d30576196450f824b05f60bf426085dd0bde18a422a84d70e2519d60fc81cd049a0b6c2f386748fd318344d682db01ea07dc4db47c983a608e23e2c60d05b51ee6415882512191ede14f859912dd1ea652b80128f43146c300478f8b3e20ca3c1c63b0c66134c26d861d0e1d1326264862d06191df62fe84668ef7096412d871b012d0a160ba82848ef30aec48b47778c26298a00bc7d5002d1dce3ce87728ee31eb43b8476b8f6a1daa3bac7c5114d1da63e487688ec31f443b0475f8f421d7a3acc7cd0eb11d163ec87448e831e943a047398f521ce239bc7bd0e6d0ff63e083fc8dd300e4374437d80920df21d7c425075d0eae21283aa875b10941d6471b8f821c6a1d3c41d074d0e9620e83a4874710741d143a786ea0e9a1d2c37507490e8e1ba83a287fb1ee41fe4015802a0ff2005c00b07f9004e00983fc802f22dc00b47738fd2005a3b8c85b002d1dae44480168ed322ac00b47619166005a3afc809002d1d6645780168e8b22ec00b4741904e005a39cc841002d1cde44f80168e37228c00b46e98f6e005a1fbc3f7002d0df61be801686ff0dfc00b43ed87da005a1bdc37b002d0e061c080168cb31ba432c46e58dd21b9236dc6e90db519ae374866a81131d0404440038e82000a386c7610e351b5e3bb86d68d4b1ddc35246838eee1a0a37dc7770df51bd63be870c8c9f1df432746698efa19a232ec77b0cb91ace37a86b28d8b1bd4362467d8ef219f2014c77900511c0e3bc87028cf71e0c33d46758f0619d2336c7830cd91b7e3c186de8cf31d1433c46718e8a19c2399c7450e651c1e3a287068e0b1dac3b446a18ed61d6234fc76b0e09161e3c7858689871e3c26141bb8f1e06ea05ec78f017917e63ba85f88cfb1dcc2fc467b8ee217e22c3c75f0b0d130e39b84c28cf31ce426141bb8d3e06ea33ac6a1037502f633c80bc8ce319f405e466d8cf602f2044c6750111197633680888caf19c404440298cba00a2001c6570005196632c8002850b106c142490f862e243a1a9c2ad06a5287e01e8a1e93e315b44f849e38c0e278a4d8c31513611b0630186c0924712b44914a2386f2288a512c607144927de17789f6939f0c7c4e749178622245a531c48b14c5279e30389e6840b184410249b7893e26da4d4c605135126b615d89ac841700fc1054207807e081a07fc03d01fd082601f820889e7107c27944f5883e13d21c7c373071d016e01d805a80b300ec02c43a780820e9a1d2c04107490e8e02083a28863106c21844f7883e13da080c03d020128ae0218a2a87330dec1cc406f808601ba035c04300d501b6021806c822b011408a4117808a045a089c0450225087e023821e843b011c10e421b808e086a110c0470441112e1bf844a87370dec1cd45c78852171a27ec42709f90ebe1be83ae87570df41d543ad86fa0eb2535c4270846142a534c5c114cf143c2a34a658752153a531c43901fa11ba339c673011124c61d4887c8c9f193c00146e1870e0f2236ec6f50dc11aee3c786dc8d2714740e4465b8f1e24c2328c25b0611097612e81c887d3053c00186510d25095612a83e90cb61aea530c64314bf13ac23e4a5d808a011c1764a5b943618d252cc10b0905295e315825f0611295627884ed12dd294e1c385288d3b1a740444a518b76155a34ec66d0ef61a72527c279082e16ca084c10909f6120a526c61b0c69292e0fb82da937f) (ReplayFast.packedGroup 6 0x21fc301888296eb07a40ee887296e70bd41568a6292d325a41644b71922208da4b4c2c703e60794439844512d22dc24fdc9fb06e12dc60f7832e969b0c545a64b6f8afa185a50dc60501a6136450d8b1c96c30aa42d3836d166f24743194a8990de0c6c18c8805144b2a2441f49f1892a24e2131c28b04c5172e0a9830a89af283c59b877684c7070c13143c7870e181c287848f0c1e0e8451289810e3e1c9448c869f0a8a172c1e344b993e220dc2be88c90af223e41c386070aea23f4287848f01a6156444c89010332170425c88510b460aa44c285288973181c28788dd116a1f4c5b08b6911060ce456386270f321e4437986dd12121d241b6845708a614a414f82b10bee12e426b859705fe051c4b74b6983ce0c9c1624b61861e079c16249f18ab2185444c890113e223242b9857711fa23e417a8199055a143c2e08b6b10d6181c30489f11192034c226815b02322da45b680f5024e04ac24588f3021e2d844a5830f058a0b1c01980f296c3012c28786eb0dda1bc448c87490e0a15142eb839f08562d841c183da96d71824100833f16d52db617382e9066207dc5b5c36f0a8e1a843784b698c12170415686850d121b1c48c86ef08b6151c1b7886b16cf07dc19882e493e3066417a80d3091e0f844f8868903961bbc4a58b65861e0b12345c2ad04021844342868b0d8e246432f8205046e014450f82df05c22d6419e866e96c705840b2817900f619a43374b618a1e14bc29482290b96151a5afc6a10d992c7e2f886448b37166c58f4b5d8216258a130c26103912d6e0e982a50b46270a5acc2bd057e193a5abc3910a7a2d562ff846696a7252431d494d8fc625344374b518bfa11f24a6c94d10f52d3e4dc896192c2174a4a6cb4d055a0bd42ac8615110a186c4a6887f0aee15bc43a888100ae123c2e08609162a1bcc3598663137a2a5442a4b158eda1e642eb864308562c524a6c61b0ab218142cf8af3137221d43c385730e0a25344404b4d861e0c7c190883d10060b140f08af1058d2d2e19682c7058a078433d4b41968216a45a4c90b0f0e18ca5a3c63312c217425a2c60b0c9a25442368aa10c852d0e0f78a1c964b181406984d9164a2c725a0c5a9152d0a462a9854f04370a4410d4b3f870e15ac24cc5290be611421f0c2f501a606644ee41598c0a10ec2688b230c6902ae24c83a90a160f6422383e109f6056401780aa967b169c1528a14967715dc59cc4ad0c2d2cde39986ce966b07bc0f981e516671ffc48b87389643205c0758b20966320040758770965f03ac39b498189162602596c32d01ba0b2a544c32d1511252e156894a96570bcc17a8856948b122c5224b29828e06440b04a89858a0b1c01981e115112be6391874b0a6614a40e585f3059a032c22b4af3891e015c302859f070e18cc3c287870e061c8c3a5870507920f345518533163614a4579804106ea10b40ea85f308a2115c2688af8964f0aec1a489d1128e2a02592c7850e46114a591c7850e461142055c0ab00d52c8640b80dd0ec10a6e388829a963f144454b467b81d603743ba42c1858210f433d4b1d8c420c6c49a4b1b8a2214a21a2c2bb06890d1e15d80fb068d2c660fb82e495ab1c3c2898652869f1bd41a78ad512dd0a6e14d896f032a0d0c1b5429b85360d041b446fb8e1e1bec4b784f107452c5e35a866e962b13ac2854b13842e155a588c74912120e340ea89e28417082c11a4b0f88761142388c2ab033a0dc226ec71109b92c3626a85a50c612c2e16382c503e607bc0f2873901ba1ffa584c1ef10751c5638a843095e7106c21085d09547144c579437795460ddc4b74b0791aa22b43e5896e960b2c0c32981d1809a0742581c1cd03f208ca580c2db11120b7257fc19d0cad2bf628e853e95f701340ea823895db08e40d7823695a32bb42a84347868e0b7255dcabb15a2168437a4af9819e24124ffc9ff08612bde46f80150016004c00b4af583ee151a1a8c2a5055a20fa1a7c351069e19ba579c1cf0a552bc606e80eb10e52bbe028819d02612bb60fb81cb04650076119801d046d2bae06e80eb0ee516fe32786530cde16fc3874ae986721cea573c41b0842175a572c4030802114a571c37f07021802570c6f508131154204845695bf2b64279437786ee0dcc22b45718ae2274a56ec2ab033a0dba56dc19502fe04aa56cc43b096e115255bc62702fe2ada0bac17502ee191a56bc421083e190a1a5c62706962b562e2864495a70e343274ad1957614cc1c586f4829f053c41b4acf8b761542566c7950d421512565c1ed05992b1e19c8a80829f053c4358883158e23aa564c9ef04692b1e4808ac7055a2262563c7f911320bd419c8ac106d229e437788fd0d121ab456288c900ae123c2b68a94958b12b453a4ac1861e0c4418982c5058e214440c81ed03c22b02561c2c7037a00cc560c0dd002d2afe352820a957b170430486429577165c288852a957316f42cb85d2956f0d34323495b8ac617044ad4ab5871625ba559c52b046614340fb85508573024404582b8956325642e94aaf867227ca556c70b0ccd0bee44782fa9557222c2b988969553155c46d4aa789361202552c49b112529c62478a70914f002c4534aa3807a00ec0964aa1873e2a7e2dd854e953b0d041a1865695371c2c38a47018e921c0207cc5c10742183c21c87090e6a))) (q (ReplayFast.packedGroup 6 0x66452287290e461bcc34d878506da059431a863b052a01c430c85950c0209e42c7826680f701543f182f51042220c5a682ed14c2257c438887701ea043410682131102183c5b682c50592032c5b58af1017e21ec401832f01e613640cc82690032291438f87290e461934331869b0f0a192c094816102ca18d431d84bd00f52db602a87e305ea2084109888111062d340e581e703d620f443f85a90a1e220c4af888513721e143a58b5d8ab614aa086c05505da11ac5ae8883169a257c3d8896d05ca043405f83310592079c0f5883d10fe16a45b68b751102221430d89b917571dfc4a88a7296eb15d42aa4b6d85260d625aec7b1075e2ab656283aa896b01543f182f510422db421b8883169a0bb423580550fc629844af87b110e221dc07a80c716ea284443982c505922d7400c80cb01d621ec2258803065e12d426c819904d2115439487230cc61a6c3c2812902ca18d431d807b8136103c03d861d15592db62ff80550fc60bd44108883169a257c17482e704260cc444088850c3629cc3c88781137216542cf8b6d10fd2d762228b6b16ea0b22176c87d05da21ba58ac59f0ace2852579c49f16dd0a6e30d89b90c6a2c342cc84d105350bb617687678936185a176c88511062d344af861b174221d41768331159a20842ba8579110221fc539859f0ecd2b364418b4d00aa1f8c17a82ad06d21bbc5d586ad03962dca176cba10f620bb41d6854d05c90bb617682e48ecf25c44dc42ed80aa1f8c30a88830c362e845ae810f01ea21d42ac8b4d14c207dc176887b1272110428184ff08c61194065803510e6083410b88211102015c17a82ad0b821824096866316290bb62ac888312be0bb441085750af2220443f859f079726e43a689ec85db220c30d855912be015c17a8af3055a08dc43f86ab0d621acc2b7878113ae220431a812f0b821824267818f16290156258886f0c2e2e845d7886f0962185c5d088750ab2220c442861b169a29844af87af10e221dc30582ed11020e842e08b1310fe15e441082ad169e16645d885a500aa29544a186430be62b3202ac055085e0f2c3b385d6976317041a081ff174b29cc4a7854a9627167c5048a33946626e2176c8850c1621bc2588617174221d42ac88830c362d34530895f0f5e21c443b856f0aea21fc410859f055a26e45a78a150efe1e142e285bd085e10b432689510e9629545248331068625bc21f846d08de0ecc07a81590a660bb45d2887a816b02d407f43cb8ac20e841e54a078ab618242e08a0694d3156c5344a9f94e6191454f888094c321bc53087e3090e185c5d08875162621ec2448baf90fa042c5aecb5d090613ec17382e9051e0d625aec7b1175d2c4e43784870c2e2e8453087e30f622c4c43e810b16ba2ebe1d6854d05d12c4e43784870c2e2e8443a8883110a29843f187b108d60eac589859f0b4e21fc41e8bad81d207bc1644b138ab2220c5a6895f162621fc2bc856f104222041568b9e9627220c5a6895f13721e143a5877f1232156430d8a09110215d441082ad169e28542dd83bd0a6614a45d2850d1625282630585c114112e864418ac50aee15f4440887f1042167c5d04b9b8b3e21fa530c88314c22c665a6886e94c3121c44187b114c2167c2d3887f107a185c2ac85790ade15dc4108881075a21d42478057091a21ec43e89631272043c28184ff10de22145cd82ad05ea186c30485c117560da458a83310d662c62530c4871106257c4378bad05ea221441089b90c2e1dfc4a88a60975b121c441895f110a185c4dc85590efe1e2c4a886f30d66298441082ad06e20da4092833116332c6411b4a619106186c24387b10afa15d443a83ad1102123c24686090b8221ec530887c97571bc438286ed0f021bac4a8886f055a220c4af87af10e221dc30d89b90c6a165420685990b3e21fc54188810ac618242e08a730bae190c1a08343096e25bc2178b3b10e92ea6156888312be26f437586ed0d8e24643c0845b137222042ca859f150621fa5d3c6ad0dde252c4374ba583962dac1644ba393720cfc49043bb873e012c2ac842b077621d42bb84ad10fe0f6c1c1852897430ab42ac895f169a22145cfc5c1169d2e7618f83689737078c0f8887285db085c1764b9983960b2a5cbc48108fa062c05f8112971329cc2f685448a732a0c5c48538972b197433380789723188c5c842539546094a5c9c44108c52e46312896e971f03941634b8d8be615125c5c8810ab21ec41cf83ad0a8a15dc287887e971300dc1cc4b7f8aba143c5bf4b879706175a5c2c5a30ba52e0e3a9854496ff1cb439887490d3e1a8429783c9045215225bdc7510d66298a390c19908aa1c840954b6d8af207ac29d4969855a0cfc35789bc92bf2dec4af896916d70384078887292bf2dfc2ac88830c0621fc2b78577110221d4442895f1042181443d896901d21f8c02b886f0b82181443d896901d21f8c077880312be208406585df0bb60ab419082f50332252c5b586ef10aa1a245b68b8181ea049a5bfc8830c2e25a4302860310f621fc22f851d03ca14f25bbc4870c2d257e4af857916ed29862208a6092bf257c5bb495d92ba15024afc96903d6220c302887b01c203c4439851d12bd2dae2b182ad0b822daa5bec7330eb52a1654282e692d325a45bdc87b0c0a220a5bcc239126e04ba4b4c96916ef) (q (ReplayFast.packedGroup 6 0x186c156894711022bc417081f70aa6155428c85bb10fe167c2b48ab095e3015431488830c360334086887510aa0bcc30980fd128e220415684ad12be1ebc43888770d921b1c36587810dd61e4c56e83690c8a292454f83210b7a17142ff8521100629545788965161a21ea4a3c201128e29ca086c2ad02192d562fb8470821b15b40864a358c8a251e4a382e09403184407e870187422902086c62900ae015442a82f311060434243848f091a21ec43e8441110a183419f870103ee08044408a0106d20c844018a1f81de2592500c05510aa0cfc30688830c36033431482f30dd61bbc4a886ad0c8a2dcc2dd81cb0aa22ea4290830f16d60b2a086c05510aa106402a8855021a18344424709894a185a086c10d10f61294066862900ae043443d805510aa22143808201110228040fb88830c36287c38487990c8a16ec2aa8551073e14841e48b6b07062d5250fc05705e61bcc33186b306d204b45b9830f01962e62500c883110a186c314805510aa03d407e887d088212544b1847f073e13ac32384ff0f2e118c3838a008e0318a402a885505e6220c11b894d0d5203d407e895110fa292422084eb146904363148057019a015442a82f3110621c443b8889110a186c3068701046e253435486ab0d621ab436389511212275c38386ef05b619140868add057a171450f470180aa215430688830c3618a402b81f70402220438085950b3e169c43f883d177f07bc541470192be2ac42dd85550aa20e7c286851910fe0e1c1e487010a512ac65588644929b08dc4b982e09113015420c8854821b18a44af80d5071204b41e48457021a260407a839f086e120443e468b819e035432740cd80aa21540668419867e22121ddc4d112dd03361dd8881055a220c2b7887f0b3e18a42b9887500ae156402a885505e6257c3d7887110ee1a2c11b8b7315da2bec0e581d3107a106437686ef0de224243a487810d121c142ec842f1112253443d89c3100606641908783024e033432949c3865a24ba4a6c8830b3e18a402b805510aa0bcc08c895f089a123c59f812f099e063c4a644198c52015442a82ad05e61064441468b855a220c314805510aa0bcc35686ef08310eee314805510aa0bcc156855904020eec43a8057046e1aa4363891908b6221220ccb4d06d10eee156805510aa080430885590c520bcc441895f0f5e21c443b83b10aee21fc2cf850f1386072c0ea81cf0d160eec19d833d177e1b343c3841905be17c45ac86330cde0c3c1ae805105962f0606581268833080430882f301ee03f450f864f00a21be411b83a308310eee2bb887f0a1e220c2cf82ad00aa215410086110ab218a4179895f178217c44e886c90d9a1d2432f83ba9783220c2bb887f0b3e0ab42ac8bb911092efe2bb887f0a1e220c2cf82ad00aa215410086110ab218a4179895f0cbe242c1ddc6a10e0a08dc2a483bb0bb12ee653985c1156118a602a8855110618a443a8bb9104221bc442861b067e2efc2ac85770ae621fc44082ad14e617042cf8ab0977f1f8c31489e910e92ef62b989e897771e043554bb98c5221d43f18bb38afa27a2314c7e30c52208402a88551106257c442861b0c1a12c45dc8bbb13721dfc4a8886f067e19145d98616977712c430b8b9b9736220a5dccb1911052e6e2bc8b9a976b15e430b4bb38aea17044404ba78aea185a5d2c61f0c692dc637687810dd6254430d8a490c8a26e431a84b70b06103438946298fc618a443e84a100aa2154441886f110a2d344b4888117422e92314c223076201543d8846b07562dc44408629174b21fc437888500aa215417788830c36257c2cf8b4d055a18cc48e89bc8c5315bc28c8ba10aa60a442558009037a18a25d0c56f0c2d2e2e2e08ba496e32214441886f169a015442a8969867e0bbc4b485c1055a2552566c54914c31a843924a13819626ee0e582c889bb0e8423842ed942618ea086c95f1302126c43e407b92a2246444086091106186c2e086431716297a02ac86f00aa21d45d08055167221d202ac88310de2d3444282ed08d61ec41d883ab00aa20845db807b0ac2159c440887f0a3226ea03dc2ed110a220c4378b4d00aa20845db846b0f620ec41d584dd10f6182c30d895f10f22514086888103ee08342e083a11626152c43f875503d61e04164863515e21364401405589ba21ec441886f169a221403d80550fc629844af87af10e221dc156856d00ae2b341988a9905ca1e2c0fb8b71053513765da8875176612942268883110a186c4378b4d00f60bb402a87e314c2257c43888770c2e15645db8821055a015c566833115320b943c581f70c9618d44dc82370b4a2e9c26e4bb78ab2220c4af85750af22204589887e976b12944378ba10c2d2ece2528bb292f3186c4af86351372133c2ca859f12f221fa5d9c883110a186c4378b4d00f60bb402a87e314c2257c30b8559174221d44a188810ade21fc2cf89b90f162ecc2ba882097670ab402b8a98928710fc276860b0b820e844a14baf86820d0c4b745c38ac6170c2eb458f8afa163a325c5990c952db614f87b712de192e30e86328b1f12a430b44b58b8a16f44b7426786d624cc0974211805600cc121410d821a0ba203dc86f05da01543f1888312be2d3417a8821096a01ec17482e7041a08445b68331058a0b240658b6b15e221ec401832f09b2) (ReplayFast.packedGroup 6 0x257e2d3883a928b18c4486c609121924c619682cc921b1704459c77f12322222453c899112e180c2cf85c1058a22241878a329113143c2ad854690ff122c449418596d2015208ac185022921f630289ce90ef085c174487580de0502438c13d005605022c6c54d075911ce30d86090b8226e45a7877f06be22ca07fc9510c9a186c30584ed098611cc524817901fd147e26c8a44815f09040578242818f0b9414982e9018e11dc2c685c688ef147c2e3438192121d244f141378aea185c1098a4305d221c409b8477128904de10982e9008a15d430b896d13d204dc1d589970aa607a40ee838090e315d410982e9008a290c10982e9021e15d45568944901f203c4534821806e0dfa401c61b0c16167c2b38ab10b7a17143018633162a1dfc216842f12a2295432347af8eae1e4c3ad87330c1611b42f786428e5f18b457b462983ca0b122fbc4570b0717cc29444f38a222b5222dc5c10a8d1036085849712c50916513899281f7134c5d240ab8be218ca050c9d1040217d42a3407b859200ac036405580aa2154314807b05e221ba03dc883110a186c055882100aa215403d85750af2220443f886f169a0cfc5d5880280f7220c58c886f048a220c442861b00f618a402a885512be1ebc4388877067e03ec375877f137a02841b586350bee065420684d116d903ee442805510aa0cfc122860d1106186c03d804b015620844af887110ee1b1c4a88a490c8a160c3978295137a1bb43c08635081a12dc32a873f01f607dc12180ab1042116c44140fb80aa2154442860d0c520b8407e80fb09e51ede24a86168e5f01ec02580ab1042220c123845b83d6079c3db424580aa2154442860d1106186c03d804b01562084314895f0c661dfc363845b052a09140fb886f067e2e8c08e82e088b7220c4af88850c3618cc3c586f300aa21544de886e8833110424a8464879718742ce863280f7220c4378b4d083221f403d83cb10f501ee20c887d00f6221220cc883015620844378b4d0e5e18a402a88550832121c245848d10f621d42be8885067e0da4376878112f11066442805510aa18a407e886f11062d3420c812d1112116c43d488980aa2154309888310de2d34397862912be1ebc4388877019e0354442833f06d22dc437586590d8e0af45074419910621bc5a6872f00aa215434486ef08320da2439c55b17711cbe4418b190e5d200e441895f110a167c4dc47b7907a16a443f472f8e5e21f42fb83cb8156208457988751106257c24d8617176a15642ba8b9b10fe22141e588808f631d344dc472f90de17dc314848b00aa215407e80ab10420aa441e888903ce2874401819904cd17de4418885163221ec03d887d08b7129430b80ab104215f45db887480f7129405588211106257c220861710de15d45cd8b4d00f61dfc4dc43cf856216943db410d83fa07e448640ab815621ba066c61101fa12341d080cd08e217dc2f982df16be1522066c6110e6a1cc436886a105be17d42a440ab80aa215420c8885019a21ec055839f021a21d4314805510aa220c4af87af10e221dc30d83cf08b622041d4887d09161cba22dca73129e116a397c60d0c360bcc07e8a4105c21cd4396872f03fa1bcc3c0879315ba2c343228a490b7a29521e7c05510aa1834441861b019a21ec055810d10ea18a4179895f0f5e21c443b86c90d8e1b2c3c086eb0f262c3456e8645149229cc2de85c51102295449840cd910a2a7c02a86290f6202ac08688750952033442a82f31106186c3068af110fa0ebc07e82ad079e0b840fb88730dd61bb44a887810c8a25e42dd83210aa2200c2ff8a1e90e7015442a860d0c522bc443e80fd05e6220c066810d10ea02ac2548a9f13a60ab41e782e103fa283c27887af10e221dc56e89bd173a19bc190883d16b2200c4e1801901de07844398ba9888a25921e7c6c90d8e1e04375897906de0c840c7880309ca03bc28583cf08d12bc602a88550c1a220c30d8a9f0c5202ac086887509520bcc1d48441110211fc07a894693a7015442a860d1106186c055839f021a21d431482f30c8e1e643cb86d10e662bc443e83a913a62202578c0fd141e17dc2394a9f80aa02ac314839f10aa220c2758a9f086e110443e861301fa11cc442872f0c361e4c3234a9f89d6015431480ab021a21d4254885505e6220c4e98881075221f430988850c36191c27f879908ca1bcc15680ef137a0c8440149d3910a015442a86111106186c323829b8f321e5436886a108b502ae0868875019a18a408c805515e221f424f8885053602ac280c44113e22e5c27f84648537015442a860d1106186c31482f30d921e443228a490b7613ac23e84830bfe03d42a782e104022202055c05510aa221430688830c36088c578887d019a18a40868875093e0bcc4af8749015611f424084eb01ea191c3cc86d105c20b7410085f5110214044e983d910fe0e0c2cf85690a5102ae3c0887b00aa2154442860d1106186c1118af110fa03343148119021a21d4179895f0f5e21c443b8a9f09d6191c3cc87950de61b4435084ff0a02140c14d845b061e0c8444080ab10052a7e578887d0bfe220c442861b00aa0334314810d10ea127c42a82f3090603d43068a9f128e1e6444086d10aa607dc1704b998a1a14a2578caf111092dae5ac866e95e3015442a862901fa184c06682f31106)))) (q (q (ReplayFast.packedGroup 6 0x10fc07f40f9891203e237dc41f0df50bce1798b048b7f10842df4b0185e62c02390c6050e411266302849896d718245d84af98c0e2be255dc60715752d0601d8b6a963b183c58e434f8bbe0d3a2fbc6070bed12d621084b4962b180c58a410d807e0432050c6110141256e304895a94ab107c52a4b3f8c0e2cfa586c6031681130630784c08c77180c31d49458c062512513c31f144d250e3128942878f15841e347b98f461ee24c4cbd7131128460078a108af715ec5e445c3853a170a504c55b141128062448a0095d71814586471185ea1c4205ec2bf01792026179880893db15744f640638af6018a052c11901492a265a68a8895830c5456043a780820e9a33dc0ef0cf522ae0728aea8b1b21e44554047808e1632397c62b0e5d0ebe02483ae875b01241d64b99865605c40b5807f02a61d123d6c8e300161eb25c6c1c304392dae0288b6a95df0bc40968aef16d701345b545f9941e1b442fc472189b21c82592c50f0c0e10e41d08489070e1524530ca6108ad2c7624483a10872181c287855d070e14bc3a3874f0c9a1c1c49284710792115c07a804b019604fa57ac0e7154f07a41644a3384be0c324b6c39108cd252e499812a925307843a2480984022022453c4df09c60052404c56501991eb6471801500261d123cec6ef06dd1d561ec854f07062e62384c91713062d7c3a2453985ea252a260c64d12322e3423843ab870e115a1a7c50d0be624a429e42e397ae25b2169c5190a9e29f41f885890a710a2602483aa815f02bc036824282b3246457a82e4814b02940f4815917de15e41648261801200ac1088035048e14f41448519044105660528a33139e2f3c3ce834f00aa0b4c5e885750c2e28cc5e7834f00aa189c2b38bfb0b3e180c130877f0f0a129424d81590d8e1d2c5f18be50756215c1c3860b01fa0d2415d852905c614340fb8552869f159c0f482c505920ca40788bd117f22f8c30d859f0c0609842478be70f090b4e5f480a51466189c1698857158e1e443c0826110d50b4e519862717d20294178834914e61e443c0889904c32fec50540a59466273c5e787ad10ae18345e880a517de159c2cf860305a601541a4834f0ed6130430b857517d22a043c887930e9209840e585308983180c2cf8487094a2f8c1c38b2517f22f4c48b8bc703961e143a589e6869f186c4c1830f0c661dfc4a88a8117fa1912169c0a517de28cc5e8861b10ae18344e78bcf16d220fc1a7876b1306077418783290592264c079877f094a254430b857517d20b4c453434f96d220fc301859f0ace186c51389930f0a1d2c13081cb0c76279c5f48be30aea1c22130c2c917a603845fc8be3091e2f9a052ca3317a2186c4e78bcf0f3a15e40f584c117f22d9458e8b690592029407080bf01862f8c404848f17360eb421c8aa717c902965e8883f0b4e0b245fc8b650c36215c306888d0f66221c3b580f30a3a12943db895d0a7a2e845f2841307062fa424685b70b8215844a183a10b0209840fb854b0eaa1d6c3ab87af0f021c1c3c984f107ba029426d834e963b13045fc8bd110ae01541a4870917c620243028be9163a2ffe4b88a8089832f4c3b5851d059214f429d80ef09812ff65f485bb0aea2c6e290820f0aa11eb65198bcf0f5a2f3c5e88b6502b22fbc2bc8bfd0af20bc41628b65179e1134247860510122fa42b084730b2a169c2a0883b07062da41968055164a2fe20acc61b05e221643d5885f0ace167c30189b908e61e1443487230e9615d430b8487094a2f8c4f383870bee00940ac8b1b0a521264067851309aa24123d6c2f11466072c0f581e717de20ec2d187ad17a2264c3d8878510d21d2c2ba89e717fb185c2528be297f707a45b24bf990020bc44024a11802228425fbc3830a792fd60c3835880f702bc03d4b5d85922d945cd8b20890b1124087848482df0cac0a9816e8f5b0c3c18e8b5c8f3b1ed43d682f10f392fce44787ef05e2218203dc07b04852fc6174818905c92fbe44a82f110cd2fb63a58785178d2fae40a80eb16e12f1e1878329178d2fa644b82f110d12f9e3a58723070e034c2fb4be591260bc44324be390c60bc444844998c721e14391874b093127b630389ec97c311141648bdf83ba07a41bf4bc7978e18ca5eec781099e0f725edc46708ca0e0c267852917b31d341ee441188ce1194208839a97af011402382e897ab0c6c4024bd381ba0b22513c30f144d2f4643582f111312f3e44582f110b90ade12080af056d18ee2cf8b490a6118de05f82e687bb18ec2ee863687271d4c2e9406380c60e4c1ee4bcd84260ba208ac5a7137103160628114979718242e0859f0ab621cc2e983310ec60b9448c81f7111121ce30d859f10e52f260f5898e978f188402a4bc588722e6a5e1c1dd03d21d125afc0eb16bd2ede301859f169d1ec630187b0974b0ca416347278c0a034c26c872708a92e6e06984d914b52dc63ac80dd10292d7e0f482cc96bb200448b82c5058e07745984b19863e264a52dc60514b52bc644982a910952b7644882a910912b5644b82a9109d2ab644a82a910991ec62cf87b10a612a7e232846301c20dea519c89b05e221b2513c323058e037440245318c06167c4e9444f8c621e143a58531089e1dba4e9c50f16b90b4e1698a72939f12b45b749458b3e186c4a249978c1229a24bcc6051639) (q (ReplayFast.packedGroup 6 0x7dc1f9c4b117e61f12139cc23043e20b413989a311ad09ce164893f043e20b45b4884711c60aa42cf860300c6218410f882d183e2fcc132c575035712c430b4063843e20b41f983f507d6018c2c688e316d206ac42382c90552169c0f588d70c062c645e5878511b61d2c61b41ab8356156413288db0ac22ce445f4265843e20b41098a42835706ac61688da8357087c41683f507e60fac031858d16d2211c2d382a90b6e238c2e08bcb169e235c30281eb119e15e44ae40938552169c5a7406385f230e446b8c3b0fde087c41681eb0592032c611842507e6024c04783f508460fac132820d04e6203c0d584270e36018c07888bf119e29ac469849b09d1109e0658c23084a109c0708485119e234c26c848b0872296a139cbd31831099661d821f105a07ac16482c5012a0fd417480bf04e60cb407582650d261c6a139c21f105a07ac16482c5065e09cc2bc821084e7087c41681eb05920b14047871b01e614740e4857b04e601b411f4c3b843e20b40f582c9058a039c07280d9065e1c6c106851d03920ba41398133047d24fe49f88da9873180c611859f0c661dfc4a88c2d11b62b1c4714c37843e20b421284290426290c2ab85590a1a26ec2954c35874211b2616c21f105a084c2ba8a42984316941ee4975865a2e3a3e0c2ad06d11dee2d284db07b91856190853888eb0804534421f843e237a225c9751501087e23a88db0ac6087c187888f055a1f041f983f507d61dec46b844b06520c9c40788470b4e308429c87ef178a233c26c83dd0c2a1e1a5e2c0e91789308637886158e0a174c2e088e288971dec46b847511b6087c187888f055a1f0443c844b0c0a233c30a832f01de2f143f782f514f2238a5e2c967059214dc554c1e503e62766222837e8c2b1dec46b887908961814467847511b6087c187888f055a238c53c82f5175a1fba225c8790ef6235c23a88db0ac6087c187888f055a088c1f9809501260fd4471862f06b217044b4833914f22a045a7886105ea1e642d3844b0fde1bcc423861506da0cb45d6818f09d11dee23a88db0ac6087c187888f055a1d564ec88e28ea7032c1644475843e0c3c44783f3012a024c1fa83eb147e235c2b4877b108e0cb4193880f11be21e42cf86030ea6188431988610f161e14379874b0a721fbc3aa89c906b20b24173810308e91d5651f88d7084a108c214857309661d523bdc8df147e235c0e985a30ad2087c187888f055a10942148603184618cc5868b3d0f161e1428686b30e96155c2a7853303ee15cc11a83c1117d1d4e51f88d70c06087c187888f055a0bbc610421f911e0ab4111821f108e237c18f877b10c20bbc3a988db147e30d446b4753911e088c10f88df108e0c7c3bd88610ea6238a3bdc095058a308c55482c6843f237c4478223012a2f144308c2d147e236c10f877b12d2238a3bdc1ef0f820fcc049808f07ea0fac1908315101e01545968c2901d61c6c3bd8692985b223c5e2886105de0ab446b8c2d186b180c2cf8c21983e238a5e2c42507e60fd421383eb058a308c61682c708ea038424280d901ba233c46987ef101e122c5e24aa980662aa451f8629043a3082554c1cb084a10a446b81f50c7606f40e08aa89867039c166493f839618ea3a9c5c10ac60a942d38b4f0ba61d4c49f4a8b8ae62a2a618c605070e167c2288c2f935e18c251fc56f147d30b61f983f507d60c3c1908b65101e245c23a4c2b863e2c32614c1ef146122ee45d8556984f080416c47c585761f1223ac1e103da1c6a225ca3f07e6025430b82e705ca0874008851d037a14f430082c908be11d42254c258e9227b248dc50f0742246c4f642ab85560db2611c61b11c528fe2128429147d308617480bf0e35307e4de8c1d923a26e260dc0d901ce1c6a60cc0eb0e35254e28e8952982f07dc4ea495383be254a60ac4ad09360a22609c31f173a24744c94a658ae62992608c6050c06239a607c18f02e126164c289d2981b0cac52b49339266049a170c79314e50b6617085eb05b124de02b848f046e24dc09643e3895a15cc1f14c0b842e0b92601c9d518053026258850a980f10e407e8470957f17d42f382da94bf24644a88a07157a0e7c52f45c78c56171a38acabf15391c2e385871493b317045db45b187c60f6c2b983ae83c7078c2d889d8980b2fe42b3883297fb16bc5fe4c038512155a600c1e113852ff62d8801497f72fec2b4856311ed2fee419855b10692fe62b4856d11892fa62cf853297cf1284259828897cb176c2f286328f8b0d243e24b1181aa2c423bcc0cf0ef126162e0898497b7180c2d481d3130d055631681550615291e2248a46979f23ec19f886694d7136421c848914b513a62748a6a939312c430b8559058603a407380e501b22f5c5d089c9064e0fdc10b8521051b2fc417281c9051a0d621fbcae307f20fdc31749c9861e2f5c4e4801706fe0df43af87750e8a1cdc3ac87390c36169c4f584d9070e1da424484989393085c29082e5139207225e4c0e517491a765608a78833f1a740cf4bb1837a005a5b0c91713062d7c00b47c983c207b400b418b93de279a089c56b0f91001e2208939172e062c208800702252b3e0fb8ace81f3158407c46fb86ea1bea390c0d30e4116e618f8b60817b033c05e45b58b6a0fc42dc4b6d85622db2227c605089d2c163018bda81ff) (ReplayFast.packedGroup 6 0x2fc54289f498d7298c445492189b22482026c04d026131a637b838e8e8719643a1493181ca24c2633c32113b2039440d4c33930625fc5e18c330e892aa61c88aa909f131961c882cb15532aa42334c6381b2039c3a2420f8aea14841074b898b8224644a88b8898c3036416449d9861e0b1a09fc0e913b204fc22288d7859207ac46b40639306018c4bf801698bf0aa42d18ab0947f260c4bf8775147e30ca62ec421083e192245dc449020a185c2aa8480841f083c2a9468383ba07a43b8429b8c060bbc156859f183d0286177833f0141040634181008143028414d447988f20b2c24181ed03c20df223cc9510d8e03d423c88ba8a5b14b42ef8532947b28f4323430d888a30ec16441578612055c18649ab8aee26aa627c6c712a20b7451e8a48932b26541d48c4e95d331145748882907b214418a883c9833039c6254b918b8230620c3c4b5172219120abc18702ad18f60738aca814318f405085f113a1316e16382c501b2039c62cc1e10ebd02862e0856314e618f44a780a08c7b1b2c3c986cd0d4208042b1863d14e5315e072813c95a715a40e985a316062b4c299429b867e170414d86489467054c519801298ab0a2416988c694cf08045334b1f963e0b6a629c0d901ce1d0213bc1e104ed30fe0ea8c3e937f254436389be98a308dc00e8058937f0ea44df8c4f81ea22ee16c82dd03ee17c44d9864509d616ec45d491f83a622dc48f8c4d85420c741b44c4b83c21daa490c605064224845264a4b94961542624c1ef0589311e01e803f05b130e60f28c38806300c41cd4989859a18a448b8988988b0a845ce4c438716295210dc5530a9e06f410d4c41814e067a61fc38d0a5d30f66068736987707cc0f28740987307cc3b84855867e0ce442a4c37882200dc2334c2d84b22e32611c3d10759306e21585b097fb27645fe813e93b301a402f804301d20b240ee81eb13b2104257ac2b7027904fe074813f05922bd402281dd17be0dec2334c19923225442a385ed1579278630389e0860708344ed851d051a0c0c0e44bfd81b2040c09f4bf3864e07b40f08411088a0fda5f3c2ad17952dfe1568a78967309240e442b581ea21da159c32710a108fe08580ad827e04f405682b683b7076c11f82b3056a025a530c439070e29845044a4383ba07a43b54a3f83ba07a43ba4a3981ce0b2231ec5ed0c7a151a51bc103150d27be303838716fd268618482e5133b0a2c5c640678086019a4cdc13b059126464798769063e07b4425498983e6005a4b0c1930336195a4aec03d008229043e3413b8116060c09d802d00dd24fe0728bc905920d64016893e92a71d34299493f811601ba23bc21317ce15d423b48e38c3629aa46fc099012d0b4e2b782d291b715641698c0482d3054c0b448d7859207a420848d391da182c47244278022109a467c81b0c16204a45fc917058e03ac44748a781c203c457148a191260bd4418488f8e8a182c3b445af8b5e14fa43cc5a705d907c61cb81f10a7d2186480860d10d5211e480860911f920b60a1880f88ce00bc20847ef9202182c47947bf86760a7c1b447a98f420e52033c067012d1d564b086328e3728e4304860d10d11a8e44d860d10ad1a4e51b860d0c162192281c7fb0c1a1f8211ec4b1174e042c5798617075a120c28189d5047a05022bec387132115562ba857d075911de2a9855505ca0a4c23b465b82ba0bfa2dbc33900a915364ea854d13d5103620687b68b1b1fec30587f2881b10342a689d48af70fd4304860b11e114c63fd86090fed121626f848489d300340028760899b2e5c233448589c612441e9800b00260df449c445f89222e4c1cac397072a0ff4009801506f510a628e8600884f085c1714049808a012424044258bca176c3474423919615f441c43f587ea23fa175c0f503ee0cc417543f58c1e23d21f9c8c7091a23c21f5c9a1046d001e22080070901076622081d8804f009c5fe43d3804e229a005c0270015004e01380128733009c3d44015804e00521c2c02713390ade01389888347009c0d14275804e266a04bc027012d068601381a084e7215c309889284c300bc1cd424788c600d423242438aea15bc41942218aea15cc414421f899a18020ecc493120504e62f385db027106c62b4852a8273168c2b48a96817727bc5b94027804e237a04ac57512cd023e1c2845080db1a9454e406383d230ca013c88f1846009c42382a9090a01b446b86030b3e18cc3c586f300c6236c2ad875480c7009c42382a9090a018c4308423084a10a45ba820f04e6109c60d8bf2804f1214211806310c201b446b86030b3e10942148b6910f21884319877f0d8e009c46d8b750aea07dc30b83f311c5009e242806310c2108c5b488790666188415d806d11ae180c2cf86330efe1aec17e82ff0f0a1d2c134821f11421efc287855b0a621844294865b004e06c405d800380061a8c0ec406d8846023c2bc848500c609cc0f582610c2e0adc04a824302722ce40364095884615e430b81eb04c228fc04a83eb0442071416289530a7a09d422f824707a60e6215bca3f084615e404a83f507d616dc15b8953044112162118b4d063e2da44234427937a238a211c21f105909ce13988d7043e268c416427384e621e4310806310c2087c41684250852180c2cf86330efe1b1c4a888e3158e236c2ba8b750c2e))) (q (q (ReplayFast.packedGroup 6 0x5a62e0856102d10ed62ae8b24870b17042ad8bb68517167c4f6423b8b4e2e7a000c33f000221ac0008a1d04d20cc414587f900cb297417384b105ca042c0818617037a08ec00b80e703e600b40a1850903460864032428b800228741af83310ff2093e17384b105920b9430b80f50216040c07381f70ab223cc00b8c0b041a23f441b85c102d2232459d88f9036f181c0a8416989120e845208b7d0a9505460e980b98b462612000ca1d06b60d7c19f86050c360ed400088550f56217c42c8151103e02e40e581eb0d06219c05980d9132616a43c589870d8a01c413681b710020ca40d28168836f186c30283430682136403a807700e62a743298513049e06dc4b7843b0edd02e61ad836101720b220a8c8550c3618141ad8361067e2f2440084d90c6a1e2c3c286c50e9602e416481cb02970cfc42a8bc9100212c442f87ab06b60d7c1a183410672185c2ac85a708e62d3c151826d10d216f4337856f0d6a324443340b98c0a186c19f88551792200426c86350f161a6c258885910be1eac1a183410196039c06c816102ca1dc403a807700e606b454e8653087a052c05c896f0ede144428a8bcf174221a2000c33106720d6c30d83b50002010602a84b1051500061da861b0c0a28741ad835f06860d0419f83390662000416181510396015417384b117920bdc08180410db21ff43d1882b187619cc3c78073130d0546161861b06b60d7c1988a5d0c0a09a417382e501ea042c0818c8301ff12c430b8559037a07dc11181cb0efe1e2c32686b3046a012c0a18509034608640328b3b03e61cdc3b4876109121c02032c1f50afe00dc2d84001867201541948000808329741c280650352050a000c3b50c36181450e835b06c20d0c19f833906620b9c25882c90216040c30b80cb01ce156447184d9076e18d417b877f0f161b5436986d712a21a6c348867f15ae05940b08073153a010400087c701fe0542471c35b06621d7c60585a708e6205a1dbc3b50962185c2ac833105ca07dc173810b0c36181450e835b06be0d841a183410672136431a877f0f161e144a8869b0d661c8c56b816502c201d403b8073076e2cec5d083c3046a09ac30d8605089a113c535847318a9113e23988f087870d0c1a0833900762a7433786650d22016425f8455078611621dbc60509b218d43c2874b0f161acc36285a7076e1f2c4778677167a29ac38e8430876f074c2cd8aa3046a09b412b803b162d0ed647181cb06b6181430d83390fc6113450e8c8f06521f6c26c86350f0a1d2c19f87e106be0d8419882e503ee06f41da87dd139e07ac3f588b70fe90ed6198833f0fc20b9c07a81cb0c0a186c26c86350f0a1c8c3c586b30efe19341348223089e1dcc0fa810f16761fcc3f584390912114423883b5076e08d2227c1cb0c0a186c26c86350f0a1d2c391878b0d661b1434d87ed0fce1e6c1a18341067200640f987f517b616a4039826d153a19bc3328691124603443298513036e113a491c161124612fc30b84590ab20e1c02c823491c70d6c302861b06721f8c2268a1d191e0ca43ed84d90c6a1e143a587230f161b1434d88e2897f12fc21e815091c7136419f87ed0f3618141ad835f06c20d0c1a083390592032c0b28073153a19bc36b86b505ee238c3fa81d30b5209b449186170ab2166c648caa304ad248e2438b3f1245238e3028b3b0fd6238c3f9849b0c2e2e842ac87f70b4e11ca647c3390fc60cfc3f08331171b0b1417382c705ca02fc0198c7701e5287619c8331171a1fe463f8a1d191b0acc4414a1d92fe0b141638a1d05c92e3619f8339171a32246468855064e20ea646c33900aa0d6c1af8331064e0ca4645c7ff0c0a186c26c86350f161acc52e82e709620b94081861703ee156421a82c90396321c0de82350e72012c0f98143109a068c5e58219109d10d6085884b0872041c08184b10c0a136431a87850e46032c073813314d6116439c8843070608542d88435012d32263f183270fbd2e3630d835b067e0ce41988b8c990f321c0f381dd03d21ce2643c81d03da07843a04b8d80aa0b1c1628033190e25fc258828b0ee2078441d428b92fe0b1c07282c50066032c173861705ca042c39581bd04761da4145875f14d62e342b98736990f00cc3f087df05ce078405f8772990b06743374acf8d8e25443e28acf0c89320e2d38632990320645e982cd13062fd65fa881898ff0cfc4354b6186522d8263ec32d058a0b1c48b803303c2005a5d8c32d058a0b1c48b803303c20fda561c32915860b1250ec033176111260f38a1c81932f5c16481f303ca0fdc08789f5089203241734c49864e312263dc30f063e0c844ec8b4d058a31c40198a3498f30c9c5b482c5058e20c440f803303c20b9c08787408c6f0cc45e786370eb128d65b4898316650a0640a884d181a2dc213ec27d050228d223cc44908f1013606a804c98ef0ca416382c5037a22aa5a0c3210fb60c7c5a689d916821f7a5fac0eb002d2d0660688aa929703f44a54b118d521aac3638b1118dd252e4a5836e92e708cc11c8b0103fa2d02118c0d5019e048c08d810d05b225cc11840c981920a3c5fa4c75814a207a639c2c701820b145eb8033037e2b8a3cec6890f3931c63fe881d181a0374075874098df2d645804c6d80362e52510c5dd14411b9631386230c4a0c943728712950b) (ReplayFast.packedGroup 6 0xaa45c242f791e61b6c47742218afe185a0c3c18700020bdc0af8ab504412c5e30d867f022a205c4278c8712612ad609b8bb3118d0886000818705ee057c1108a9b8f7622762588ba08f772cec46342218002061c17b822102be23f4257cac511910886000818705ee057c110849d021608fc5eb82e905ce039c06c828f034605041e88877158a1cda1e8c10b05ce0ba4147849d118e185c03383d109f62962110c001030e0bdc0af89e103562a6c1108a60855712bc0d1813d0286041c03342218592072c4ec861b0c0a12c430b8ac50ab222743dd88c5127e0ab42cf8b4f0b7a171440586330efe1e2c3c289510de61d2c52482ab188614ca0d5c22103552a6e56280d901ce0394462828910161cdc25886170642085c29085590aae0ab42dd8bb694c32b1446149e18c36181441a87cf11b222c447b88f10962185c2ac82ad0b3e2ac42de85c513c20b244ec81cb0c6628543bf878b0f0a2544379874b14920db429984ed09e2029c55a49e1887222c43e7861b0c0a032c07288170642136433f877f0f161e144a886f30e4629241558c4308b127264c688f092e3032c07289870ff922b624e810b047e21dc629415f82be115c392c4b11769115e11e82230962185c5d3855911ee23c447e861b18f626344dd8a1c82bf25c40af84b1174223f20afc971027712c430b8bd711fa23e409d88ad11e504ee1d88769039620dc15683870c0e10e42448725058e24fc187881902be22dc42882b303da078400b810305ce0ba409d821906b1057e3a8874f0de624941b6845702be1142392c48907621da40e580cb13922784380872510a2242c45b49718486023e30d83b109622e8441a83ad011e23c411f8a5901ca13ac40b8a49034b25c433f408f89622e8445887cf0c36263416489d903ca07cc0478761102e040c0d2813c931b032c0728987102d254e58c85a903a6254a49ac60514c1090e1d884b117ae185c2bf8243115b275411f854d042e1d6a121c3b10962185c2bf87690396156430d8935058e27644c6893f143a22b41214a6189b22c8c33f48ad8c3628743e588ad011e205249fc76917ae12c45e481a518ae050c081802d00de0fdc0468217127e0b92047c61b0c0a136433f877f0f161e144a886f30e46292432282ab0b7a17140474a1d8c0a0e1c2cf8b4917d1263630288ef12460e1c2cf8bed17d124d606580e51246261c49a8814930f0c845354935891218141c389e1131a2fa2491c60511de204c1c3867f0e9a2fa23b4c2c513920b223adc0e701b20dfa3a9c8c510162c6436988428557066c155470b893a296236dc55b0b3e0d9236ac815109a1b4e0f38930822b0c7c08a467f8c0a0c8449a43658c3611cc1b28bb885ef061c167800109621b4c111823d16de2ed417b86d50cfe23e447988c90c0e2c7424481cb0ea6298233fc4b10c2e156463d867e8daf135437a467f8c0a0b8c45688d50cfe2312369c1870962185c2ac854300021b4c36d883711f217041568b3b11920eb41db85ed0c4e01545e48c4910322144340831d01691a0632487970f2a1ccc35086d70ed2151a05ac6250c4617bc2f685c111ba22d425882cf09d629644798489074213c45c48545170e1bac38f875b085610b41b687330dea063c2388681181202d42678a20876f0ab42e084b111ba22d43e98a730f221e5c3ca89090e661a8438285d7076e23cc11f89d513d6032c0fb84370a8e152c1d983b90bbe115a1dbc2ad09120e8436b84f116d60eda36dc61b0002061c36984b10c2e156416785c114e61e643c887950de61e04350870515d61b6c5dc8ae70bae16642d3892312861c2c187832116ca2e3c59a88148e17181431a836d09a2029c385494386ea0de42a249238962185c2a183b111be15fa36dcaeb0c0a0d9415686350c96209441582f709a21b6c38948df8c3629cc3ca87050b8212c430b85591772175c2d3842b11be0c3c471c321166a2d9246fc7970e661e443c087990de6186c30284b10c6a0db426784d9031e302427586d70db208fc4ea810b09f6039417387ff051e31241ac46d9902625d442546d78872122461a46d38962185c2ac85430a4a181c2bf83b10da61f4c45a88dd106e0ab40a8885112ea2064380830f0dae1b645348769982e23ca380c2c512fe1f2236cc2ad0b822f5c36b8a6903ee089c0ff82e517e226142cb85a10db22a04324805514aa0d5c46f46d98f321e54379870506da175c0c9819b13fd1b5e2e0875d12321d5c37987630f260db42e985d7157229cc0cd85a10862189454d46d38962185c303855905c51a46193805485c72f2c2cf836508e5031e1098ba7093630545ba80c705c5061e1678001030e088c4e782f70fd61b5409b87f70ff21fb43f38b410cff186c302856114e611cc3c885a50b321e0437a851589a218d20c3c7dd0ff21fb43f3879b00021134302861b168214543fb8ac50fd60ab42b6867f09362e843fa859f070e2c545db89b9085e10b42e2877f0f161e144a886f30e461d2c1b689e702ea072c0c386838592032c4d4467f8fd61fb43f3879b0fe60a2440182d30fe9023e21c8a550912023a28acb410c3618145eb8001055a29cc2b185c10a2a2d3c3c887e30b4e1e044bc87df17621f6a28acb41055a21cc2b187f508e6101662485a70fbd0ede1d085c10ac2250c2eb85d30a8a1014217851512dd)) (q (ReplayFast.packedGroup 6 0x58c190881482c70ab43c640a78002029c47e88f9002e0ab43038151037a1a7442886910589029e0fb80010c0a186c12781630f9e236447b8817055a167c5db84d90cfe28545a985c50f16029c4b086b30cca3142127c32116ca06f43af416382c60b140de875903370ab41c241638c0a00040afc2ad0b820e145bf8b4f00aa169c193884c816b0ec40b48163016a1f7441b89d50c3625c441840b585d202fc172833107620eb4000821101ce057c2b2819b002e0edc15685c10c5217b418780b50d01066e0af82ad11bd058e1d8816902c61f7441b883501ca181463d85c101a215843fe8b4f055209aa0b1c1f70196000410880e501ce03640cd82c50c5207bc3af80170ec21ce419081628337000410884b10c2e15640fb83b1075a0c3c161819b11fa0ab45bf80550566093c1988369076e1bac05a8b908337186c0cd815f13920cc44ef419b81ca00040cd826b0ffe0b865bf8c4900a909ae30d867f0efe2544539861b17ae0cc419c82e700aa312421a419b8c0a12c430b8559054208ea0b1c2a10c36181425886170ab2000433f84d90efe1e2c3c289510de61a6c359872315ae31141b88237003a08cc0cd83c302c609ac5cf42118ff21fdc3028b41055a158c5bf85c10fc610145a74169844212c43ee811f8ff21fdc5f387f481730ce4189844a806b159c63d82c901960b52000c00105ea0bc463a8bd701ae273c09b8035118e232449d861b18f6047c462897b176a0b241628303090e126c4618439173602e4405411f8ab60b8a05cc32901ba02be07583f6806b000408c80d7139e02e40f5857905ea0bc463a82c9015e07dc162830f01962ed42478137006a1f4c45a88fd13ca15842e08439074206941988b890dd61c7c1a7854502d22e2c3d7811f0bba188c1b6840905620a7c52a40af842202ba0d2c2e705ca03d40fb8168806b000417a82f118ea07ac16480cb176a126c1628303023204dc302861b006a23c44c38b20806b186c0f582c5061e0c0c1648579139e2f5c2b085c108e6165429d85410a1a17ec01a8ae3015e02fc0fb82e70a8e0cc43ab82e08173000406b82f505e231d409b81a505920b1c0e581e7061e0bdc47e88f910a2158430382a901710bde302861b040623dc556884d0ac208ea101c567143906960658001091e035c17a82f118ea04dc5eb82030936185c2ac81a511fa23e425c85c110322d8463e805510a2189c19c8c5e834b181430d8c7b05aa23dc23985a7109a2da402a8bb106722a040d2881485ab18142cf83870c661e14391874b0bed080e065811905ea0bc463a8a11040623cc47e83c711f1080e06582f50c3631ec10188ef130e2faa101c61b0c0a167c1c385670c66113c4d7898081af0bd422688370c3631ec06b8ac503af20a4247818705a630545d0418790521814419878f180a0e1c50e863303961e1416487230e96032c2fb40d785ea20d463d860501a211cc5fd8561167620a2068c61b0f1e169c40e8b4318921ff402a867f06722ffa012c219042e068c0fa802d0285000e2b3859f070e19fc26c83210f0a2874391874b0a5217cc289845901ae0344001865312c216e2000c001030e080c16a84b1174e00920bac7850e461d2c2c18458804b080c000818705aa12c444e8b25163a186c562861716d6156417b82ef004a072c50e830f063e25fc64340258002061c10182d505ee0bbc41287a3070e186c2cf860716ca26e450e87850e461d2c29485f30a2605d440e8931166a136422c802501a2000a0bac61b0b3e181c4dc877f12a219142e287850e4620ac41287a3070e0aa42dc81d7162a05d4217842d0f72067c25a80d1135112661c3861b0b3e122440184ed09e2126415884d509690bde1c3861b0b3e181c3d5885f10b2207c1568953156220ec2e282f7039607b40f08a1d0ee203644ec42f7855a0e1c30d859f0c0e2d9449889b9143a2cd43c58785039e075426c86f30e461d2c1b6852912c217cc32980d108b10b56226879b0fce1fb433a8575139e185c3f58487182a126c3fc82d30fe6181430d8b410fea200c1c3859f0ace0aa416a89b90fbe1f6c3c2832d15f10b5621c84891269080e16a8b49030e000425882030e4a2dbc463820309621b6c5b788c8840712c433e82f7176a080c47b88fd070e22c446c87cf091210e430d8935131a205c4ec880315aa220e19682c68db7186c36d467d8962088c45d8bb50c2e156410188fd11ee18142cf8387162e1e14391874b0a6614a40e585f30592032c072845909b2205a2cbcb190b520b463c2874b13d9080e25886170ab22ed42e082030c36189c47c806300aa0acc102cab50b4630943b242038b8212c430b8559176a29cc3cc87910f2a1e4c36e87490d421c144a186db11f22374031886b0c0e143c55a89ed11120c3c10282b30b2e16841688203110619f44da843b04a91b6e53987910f02181436d867f022a1b5217bc4b111e22ed4479860505ed0b565a4818700021f843fb82d5176a1fe43fa86050db50b564e787eb0ac2121c24d87f307420b5430d87f885ab29cc5c5879705aa1ccc5204b49830e00045a4867496d721741778828969312c45918617163a1564302861b06ca169c53987910f0219fc59a80e5058e0cb441d82ef10392cd640082ef0ff92c9643382ef10652c8e43482ef10692c7641b82ef10d519d633a87e0956b) (ReplayFast.packedGroup 6 0x7b40f08b7081a300e430d80a7011e0cc419c833f00aa038c187831f0236200441d8155181a03440f6877101ba0f0c1cc808102dd046e19c80550c36029c226817706620ab40008569061e0b9c4ec82c505ca2b1407a80cb017e00cc0fb8217126e1cda071c33f0a86000407182f710ce15bc08d85950b4e2c24541411b867e00042a180e310ce14643d5834306820ab430d86050c661dfc3c587850f0e193437987230e0a1c441b8867704321bf438e856d074a21742b8811b10c90bde000854301c60ce402a861b014e11340bbc24302ed046e21c848b168a2904320811b0baa1024218424397422cec60a82d28433186c30286330f0a1c8c3c586b3169e28542dd8059033f285c2a840e38b3e038a0bbc331102a0ca417282c7042e03ac31b40e3855a186c30286330f161bcc1b887110f0a1d2c39186b306860d0419f85691546285402c8237007e1c5202cc03b024a048c57284048073186c01c882b0fda0ab41e385590ada27a445e4039811e00e402c87dc80bb186c3bf878b12a21bcc3228a4906d20dac2e281770562067a02cc00100b2186c30281ab113a090c3c78833103e017463d8c1e80bb20943d1860505520a7c17b80030ff901662588331067e207c5eb82e705ca041c0818219042e1d0404b81a300ba039c0a140398c0a023c000803900b2038c187831f09730c5419080551792316c3ff416b82a60f0c0b540e3855a186c302800106d21bb43c081150cfe26e42cf889d102a25d4426405996820ab430d83690dd61bb437789510f021ab432289b90b7616542cf85c90fea01062b7851915a22a0a01cc2ad0c36023c0008331067e010401d803f00721e6c3d584b105ce0b9444e81070206086410b87cb0dd2025c0d1856900ba08dc0a186ab01c61e0433f879e80830ce402a833f011e0004020830f063e0c8402c87e104a72f2440040598672015419882ad0c3618142268b8d17ae0b9c172889d020e07dc10c809701322a7433284b90b3e13842b4805909aa134412944e19792201a129c341068619bc35a8339055a2ebc25a8ab90a221d8c3b285870e92094a02cc59f0c0a18c43c587850f0e1acc391874b0e0a007411b85d900b20f1459f44b997922052020c33f055a023c02087e1089f12c419f8859067201541a1861b0c0a2f2444e8617158a2004433855910ba19fc2cf8bb7142a28741c38785085e10b40e587230d0612d2020c3390662186c047800117ae015417281f718ee2b1422784b10ed2227402082c3064e0092227cac5055a1f6c3f5867f0ada1e2c359823303960b2416280cb191229ac0e987f30fea126c5d0444b80ae08da21ac4310ba90eee30d8aeb067e18144de87bf06d618d432582b1032a0eea202c05100ae27fa1e3cad712b22b9a13acc0d09d22c8451881ed0ec2054c1e1807d82de05ac040807d04ea18b41ae43c389c2139c1aeca330c56004a068c801165a2cc4518408f811e034441b88fd014221aa068c08f0c0a186c068881f106a0cfc53987910f02045433f87fd05ef20741968917190e0b12068c08f0c36181400082ad01a221a417b87f7014e0d7447b83b7109e0c7c2d38c1e876f205c0f7832d059a18a4590435d902e0cfc1568c130536213c5a689d9181a2c8217bc2ad0c361814170829b137a307c47b86ed0b4e1e04427867f03de24c440b42e186422d345e4881681a30ab405085630b82024c41d80d110ce07bc5b282e081a3167c1c2898503962d92047c08f106e034441a40f98d1a04aa029c19d00a628ba068c5c10c3618140688c7b0c661dfc48c8951158e29cc02a833105ca07dc444883316763124414881d0ac2024a047c08f000203e447e86050c360b8e053824f902e0ab41088329065a015442783390e76247408a4211858a0b1c59081e503c206f447b884f05ca0cc46094207833224820dbc50f185503e60478001055a1a7402a820711ba1f4c2b18119089a08440db88f9167623242478057153203e44f288f30c2e12e440c8ac3065227d44c4862917e906de2b181b6842321441598c7d058a0b1c01981e101e602fc54342078b82158c15686050c362f2c053809302bd05a6198835d05ca1984097415f81fe31243ff8329161503fe40a884d065202d66068beb058d024e18f8092814f0c8429c891d0cfd01b60368206811f029c16482c7061e02d459d81ef011e20dc41a8829103a181406885610b820aa45a7408f814e0b2405a81f303de0794163830f000208440478a37002d023e00080ff1536023c3b0833102060b9a07fc61b0c0a12c430b8559055a17045bf8163169e015419885a71792322a05ac0a7058e0c3c16481cb016a20dc41a87b1106502d60b484ad17f6029c163830f17ae000408f82ab047e023457a80f5020602d447e88f9055a2dfc3038151191902d65fd82c7061e0b245eb80010c0a186c05a88f713c20ab42cf8331067218cc1728055064e03fa05ac30f02bd029e00080b5014e2cec3dd87eb119220a449d80e5055a158c2e0880b0d3a0c8402a8b4f1892169c42140a7859e029c3ee87a3105620dc41a883301ca039c06c861b17961ff43a0867f05620a7c26c81ad0efe251410389510d4a2a7453940a797f602d4000811f01ca039c06c80a713aa0b94198824f11fa23e415686070d3a054402a826b90a20acc380424f8002186c4f082ad10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1763038b69044617042ad805d139e0812031c33f129501760ad8b610652024c5af8a34800700e4000827d00aa00e403180030fea099447b400380c60ce4313803904460004303810109622dbc5d388c711fa23643e788b108ae0b842cf82d113720a7c001805c8203181c19c86270072088c00087f90f361f9c3f682a70fee2d043bf805d158a25443f5834b0005018e01c8ac70f221e0408089cf00c5040647c87f50c0a04544bc86d480c72b1c3ca86a10f221e042e0862700720004303850f11120b0401f82a700c623244bc875280c7189c56387910f02181c15387950d42281c20e87050b82156c55a850f0e921e6436886f306720e1c11889ed0a5e167c0e5885100c623cc498830f047a206453c836b10d60a7c0c989ad02022582153c7f916821a3a13ec9cf16d2088c13e82a717922e9c1118205102e23f446388f715aa0c84302859f08ae0b42102c205119223144218c7b05520e12102c205103220542cb87fe85a323f460f8868840b17042b0820511f221343028092840b170410288510c3619fc2cf82d0840b158410242a78ff21fac3fa87df0c0a2d042cf82a90b2e307c3fb81370fc109f624384b10ff21fac3fa861b168200d601a81cb040509d63688a0e846329cc4a78a0884132dfc42741d596fe205a0e7c2ad022e0da20c5c7e101421fda0a7c5f90d9614343c9898b0a9d049607e833f0c36304c58c827d054e1dfc32b86c70d4a283c16c82bd041104863fe881d065a0bdc6388c87078605bc040835c823b205c13a884e822f0954377410d85ca2684183862b185a098a07cc19901a603e433f40b7957e1522047c08b022d01460ca8afe80731134047803900a2090c47c405183160c3c01c8001011e20dc05b81d504d621ac156810d06de1bac37780510d8e254434480550c4e0aec4d683110c8e283c07a885109d62794479847f137e11e446480cb13b9043601c88370ad2181c0c5830f0002023c05b81d504d621ac08c82ad11ba22d43e9844d031e06640ca819d02421b2436686cf0d9624243a4865f0f262bec08681cf062601540a786270696133c337868b0c9e10f4160852708b104362b482ad15f6275c0ce81950c0e08c411c8233023a04940fe810d15de19bc21e87790ce212ec55d41218ad2237445a87d3064a01541a289ad115e19bc0908b1115f50c962b4830f11ba22d43e982f906260e6435486ab12a21d241c685a10b461b9419286450dc61714339438d8ad2181c0d885330bea0e34580439995f625ca1c0c569091e0e1c5b983810d550c4e40c81cb03a60b2c4288c0d0625062e01c8001011e20dc05b81d504d621ac156844d06d21bbc3568703031623e42b78519073223cc2b888c905a6123c2b6805716e60e7c0e58bf707910e6600083690dd61934363848b01fa283c5208aa112a9062e156800106d21bbc35686eb12a21aec36388b50fa615a457d839900a2015431382bb068e1f144d682ff0c8e07e407b83e880a30e6440c86f10e0a0ab42b48ab90dde1ab40008afb0dd6254436388dd116a1f4c194818b0b42168c4288c0d06260b2c0e581ed046608e400b81f900a202cc580810d0ca626cc277870e8627206406e8bf48317206437786ad055a15a457d86070de21c14376874911ba22d42e985d90b76062c4288c0d062623242b98ab3039628c45968bf4862715a430386ed0e921bac3638387085e14a42fa8b008317181c0e983130316228a1ccc6f10e0a0ab42b48ab90dde1ab40008afb0d121bac36388dd116a1f4c0cc80d307c2232425683990b420f1c2f8862505ba0b6c38780f703f2194a1e3c6ef0d121bac4a886c711ba22d43e980010c8a191c2e284eb137e23cc24580fd141e13c457743998dde1ab42b48afb0c0e1bc438286890dda1d2437589510d8e237445a8aa30ba616ec2e287e9091623cc4ca85ff14c90c4e2b486f10e0a1bbc35686ed0e920ab40e98ab50b4616ec559426b855a11341218ac511f223245fc848f00ae0e1c54c87290ea209543778369061e0b1c16280cb0396278a12ac6890d5a2a520eac2ad089a0cc419c833f00aa21ac17382e504862b1407a81f7158623245fc8a6f126d02de01c80b70ff1061e5418a7b0aa102de01c88dd116a1f4c41b808f0a86000444e8ac5095e23e45fc80d1027621ac0c38055016e0c3c1898b8f103102de15d8627055a00041b486eb0dda1bc436386bb12a21d243828ab90f8a0d144d682fd05fe191432381f9156e12f405b81d50b42168c12a41d593ce17640ea842f085a16fa0c3cbc91032247c13540d1958a0cc419c833f00aa21ac3b48065064e1c0201cc08f007203440c341b385fa06cc10442f7903a31c451841878c3611341218c7b158a20a4247818681a3186c302808f055a034420d842115ae0f1c3c887950ab215a43c0870511aa04542ea8519108a165449340598f161e143c386b30e461c1411b80590bb102d640a80b510990a061b983790a5105de3bf878b0d8e1bcc359836f15f606540ce8c6f0cdd0346047803901a211341218177063e186c05382810b3e046a140c177062a015418f830f0c36029c10cc2c5058e2b140e580330502062c4058843122e30f20c5c18b16e505de30d80a7055a181400083690dd61bb437789510f021ab43228115137216ec2e485950b3e010408dc84d01c7205419682c5058e) (q (ReplayFast.packedGroup 6 0x227453b886717f221742cf857d00c50c96156813b8306227409d855913d22fe209dc89d17ae088c2f385e502760c9407283b1094208fa1d8c8f30db230ac477413b82b604ea0c1c57b13be042c4ea84a1051e185c1ac81830212308c0a0435d8bce17942ed82e110d61c6c3498bc9094229dc40086171742217433f855910ce1e142cf838714310b865eb8bc9064a0b842ac856d0c2e12842104325919e205c08584a110ee185c11f875b06490b865e482ad04460b8409dc13b061e0c8418e870110a104ee2f2813b06ba0db437687810cfe23cc53b88c886bb063c530810b094229dc43b813d10e2036439b413b86ba23cc2508ba102750d765eb85e50cfe1e2c379836d031e0d7408584a110ee04f4438861701b20dfc192435d87621794226828905a61da40e5892285c32f5c11185e90bca176c423857b05c2136433f89df02162754250878506ae2a1c11f8723037a032c16281a308aa11641938141109e0f441de8b3c82e7083c000860d0bce17942f585db0ff21f843cd853108362f5c5a0835b02b6101402a8bb10fbe04542dc877f0d760bfc4da817304960d7409b87dc86bb15b41ae8b3c86b71f6c09b835b0fb9101619482c5058e072c45582030c521fd21adc56d089a19fc3c2874b04861fd42cf8a52841f00041ad835f066218343058609080a112420e89df05ca083c41844498fc214c44fe87dc880b0004198860d0c1610142ac856d083610844ef89e910b910864f488c2883714c42c68a770fd51016000833906b618fc1af83310c1a176c226840508361076435871b0f56113a20dc60b0c12176c4ef82e705ca23cc4788103042e2d3c0498bb7111e165442588ef03da2a0a202c0550ff21f840498c89171906ce15d862703661f121f4c9510d8e17140fe8b1e87c310ec33c43c784b6055a1dac2a5078d0c0e0f78bf283bf077c18143998c060ed20a8c41b0731026e1528150807700ec04d43138c1e0c4a050c60901410b6630882d8878f181c569406d8c0e01b21e1c60d137d0eee30985f8831306244cd43b78c12251a1dac56116250e6601d8404871b18245c541518abe05421bbc603138d0d7620d8c40868b18245c8432b8c122e2204dc09b18d90c96250854c8627157448d4311981a2e620b5c32b02d50bde3038c3e85b3157c53341db801e076a16ac60908e90b0630783b48563180c5f4427d86560f0a13bcb2b18e90996193827683c714740f14109893a0422018c415006101160228111012d090656d8ad906ed084e18f82a913960452107c21311e1081e08e8880840b07bc17b41af862a2dfa0a7c83101422192091c321063e0c3c5a082c7171e25fc16280e7007331643ff40038b822edc156803e8003053c09180390006000422681a5035e0cfc12188fd0c0a081c0f583b716ca213c56a85a705a106be1218868834b04642bc89cf018e1d9c1f988fd11e2284430d81eb08722d720a7c44d0072000c091872504861fda091c039000615e43b380390006048c0d28001035e053c1078039000607ac102824116762322120c0fd091610e400086050c362d9453987990f221e5c37986d10f021ccc1b587bf188e2bac526864b0eee11c40ce84d10df5083e0d2833f040b2cec42e41af8e4a2cec3f541a58af214944e786170e4a23243f5897b090e126c30d8a1105922d9446184391736202c5e98b2e824700e4001812309362ed2091c1a502320ec400180390002048c0a781af00f607dc066407b8af207ac03d40cd8ac20e840668b8b0c3621aa0d7c33f10aa21ac5b486050b821584049883a829f23cc3e388d1115221940f5861b067e2d9453987990f221bcc3c083ba8247000401c8003034a048c0a783a10ac206bc18789f8835f2e243758003007200041b5836903320a5415485790a4a07ac0af824100aa07dc3138b8a824723cc30285c10ac2024c425812316d216dc10341a58072000c2bc87670072000c2bc8001034a06bc1d087250ff21f8430d8b4103d6158419f8b8b171207dc3758241052a26f20d7c7250fe5069601c80030e4a1fe43f9861b03d615840a783a117162a4c164414f86620692092c5a9024a06545d1412390961124409406d891e0e1c2b385f70a52033c06a84f280bb0654642403f8ab617042cf861b13721ec41c28b470efe0ac414f841b123225445348645007e06bc19f806c8007000c01c800100ba015419c812311f22d341038815029e23dc09b8ba710ce305443e820f109a2fac441414f8672081c53c80e31559048e02a83390c4e00e400086070202048c47e8575026e2e9c4358c1513ca0aec21c814f141d048e30380550672189c01c80010b3e2d3410380630efe1e2c3c289510de61c0c3a58ad70c8a29241b4836b0b7617342e78281040a048c4e781e7118e202c2ba8b1b065a2f4c5af87368247123c1c382d502460f32102c2a90b9a2b543d38ac5174e210c24d849915e1040602a86270b822b1c2ad87990f221e5437987810e0a2abc55a806310a220640f3832d1901018e2cf8b4d0c6501761118b6900ba23e44268aad0c0a31ec08a85a7183e1e2c43386f3173a0dc4198819913b620545f58ba480bb01744e78b6902022d8442888c911fa2064154848f026e2e9c0cc80d310d6018c4f241018c0e2da4111861b0b3e31ec01a88c7026e210c42e82a9183d00d663d848f0069) (ReplayFast.packedGroup 6 0x219c2d38c390ba6036c5ee876481a3038c05c8065096203444178a3f0e4a2e9c18788e711d200fc47540d191d6218c177833f01a223a444e88e7055a0a6c609830f0971034605088628173019407187f10ff212940688b4101721f72073c1f7074215841c640d18ff22d043f084a501a21fdc5d0829b0fe90346281854303150196068806501c6039c47584ab17fa20da073cbd701c60344032861b18f6039c07484ab12ce0b1c164823f178a2ff42ac81cb1066180c3c78633007e1e1441a874b0ae614ac18182890a1a20740128a510125039e417835d11d21c9401f88e681a3019407187f10ff21f745a084a501732ed43fa803f174e1fda01fc6030c1200fa032c0e30172039c0328bd7044623ac47e80e912ce12ac5e2840d058e0b242ac857311f20ab43f78289060630dc0688851004a17fc2d185570b762ad455887650bba17b43a48a9680cb2f5c11185430962185c475855901d22f1415682c911f20884155808d15ea040c3e4885100ca026c2d183310bba2ee2073c7f90173039c05c80e302122f5c44e8bc511d1042607380b901c62f5c30d82230962048c30b8559021203a416382c9047e046c47b88ef055a2b143058c3706060a242ff884d004a169c1728557066216ec558411b896203a411f82c9058e2f5c30d82230c06046c562893f186e0c0c14485ff0886009419782e517e2155c1988357012e13f42dd81a3028602c460484cf0c6a1dfc3c289510e96191430581391095046e30180e90592072c258823f0c2e15645eb861b04460884156859f05562edc50a8633011a16ec215878515ea1d2c081852d03620e0c28685b108ce11a43be80610886138c3b081bf002a07842da8592821312c430b85590c36239c60888e9055a2edc2cf8ac50b76285431988c10ed21e2c3c281cb0d661d2c15881b10782143411a81f71805039e05c80e30fe21fdc1568b410fce1e6c30d8ac5094a1fac5d0856d0fea180c5db859f162a0a9c2dd85bd0b8a10ac216842f0efe1e2c3c286bb0c9a1bcc3a580e7059230dc0e5843708820ac43f9858d077a0ecc52a846c81cf2d043f687e70f3603bc07880e10fb61dcc10b88770a42109c172855708820cc423d860106da063c0c9850b12de133c1e9862b0fc60a340a681cb14520bfa06cc55f036d02e605c811f01c6036407382c903ca07bc0f981590ffe1ce442484ab1751039e05c8159055a2f2c08d40b9823e150c11180e317ae036405c82c903ca07cc543810315c60dec3ba84ab0ef902e6071811f01b22f5c190854304462fec0ac80e700aa17041568bb70172239c426818f09560b240f6813d03c2040c1fb40e78a86088c5fd85c1055a2edc4268327058d03662a1861b01d2039c06c87750962158c1568bcb02b2185c47388490aee079428e8c4911820eb4146887b03ee085419c838d074223944ef810906b1047e07187f1023e1f6c501832d0fbe056615085630275047e5a086090a86186c08f85630b820ab409d87df03de312416487e301e2038419c8a8101721dcc3cc87910f2a147414686dd0f021a840fb85470bbe17d432d863482771704304861b0126169c2ef85d315621d8c1988158825b039c0f982c880a3014436386bb0d4a06ca036c59f091e30c426a806c81c7000430680e30e361a4c096881f0aea1d9a096c13b01c6000430682770e3621ac2ed82ad025a215402a8213062a20ec1b486ed0f022f942128595177e219a096c13b0002179430680e310d6029c349871b10020ca453b82c7122e0b1442e80cb039630e41c0886681c7000430585e502761134071812d026e20c441b8a7718f6075a096c0e3000218242f2813b108e15ec41a8af3118e00d40d288f681c700045eb85e50bb604ec17a817301c6015419c8ac1041e04b453b8169101623245d88213108505a609d82f5091e15b402b81ce825b015419c860b0bb623cc46782131762212a071c17302760bd4000860b0bca176c0c18a7702d2083c0718329122e0b1416381cb01d604b4464873704263034421412d81960bd4226848f00ae0e045b986b113ae04b407a887706fa0b4c5f540e3827600042f2817302d2083c17a85db1032084c3ff8c4901c60c9c2cf8218841f0bd4053826a82d305cc09d80010c16060c53b82f5055a088c226833105ce0b9407a810f03ee085c0b48329058e032c075837d0e6e236c49b4169827600042f281730c16060c53b833105ce03d417281f7041e18fc17a82ad0bb62064405848f0ada015c04981690ffe2edc62480e2841f0bd415680a701a623242b689368307179408c88f3084e029c4678329117d05ce09d82f5000218242f285db05c6211a09dc173000218342f385e50bb604ec435871b0d26227453b886710ba167c2b383870a521d2c3c2867f04a6018a09dc1730002182c304823d02e600043058609055a060c44e820f05c204ea107c2ad0c160cc431f89df11e623bc0918569176d060e2bd818313be0cc41704173841e000430687e10ff2106c5eb853102e6179c2f285db00aa0ce41ad821317621f7a107c0010c1a1f843fc8b41083614c42f385e50bb610141ad417380021834305860902e6083c192435d88ee2e9a192c23d0e361a4c40f84a1174d08f611e8137115a20c211ec57b047a20d2107c173041e0004306860b0c120d742f385e50bb60c94435871b0d26))) (q (ReplayFast.packedGroup 6 0xab4426894d03fa052a08bc4a501de017c17a8617058e15640e783290b6d040617a81990202219c5e780fd04cd040625282f50c2e156415681170a71011e0238c7b008e0c5402a8321063e0c3c028805f0202066c0c541ab848e2a7a0cdc441092a0bd4301861b024a287c5fc833f0c1a1e7c40387ff101a167c1568ab10b8a05dc31884cf08322e4c12380e100620e6c3af841303c2096c13d418b8d260a2417a8321063e0c3c252810f024a03f40c580570ad62024246811d033603bc49784e508d2072c1568031181e2de20cdc33f05ea180c30d879f100e20342cf82ad156225342dd85c503ee05dc2ab86310bfe14842678465048e03843af418b8f7a210c4058c0d1386062c50f412594062002087c84b102630344e18a1f088a2642080c04700a2040401cc441092a0c8418f830f13b20b1450f895701e200e2080c047062a015402f805102320404190831f061e276408e84271406255c078875e81bf118c12380df06f5011e028805f0336011c092811903460eb424a84410c062e9c40f878f143e0bc40878ba2824b011c0cd805100be00fc0d580a5094a1a4c3018ba70f9e236447888690b3e04945d1884f0332079c4e1881683571294349860310561e8c418881f05e204943c7881d174606643fe8a1f1386111464340498652280a023c19b00a2017c08c8047035620a401f80c7118d011e01f8441092a180c30d8119036e031c02383310092287c2dc810f83321ff2024c4950882012440e816901e203843a08c87041d011e24a861708820b9c172810f042e011c3a089f109fe091a0dbc441092a180c41a83ad0c2e258c4f88559021e13ac46b84ff0b3e03c45c989b90ec20e0c3bf878513b625443a583310a52179c52441b3838e0a320d5c19b00a2017c01f8119094a06ac0cc81b3018e1e940eb87fc8367129441a87d1102e03bc5f08a1e8357129408c81b3018e1e943d188310c1612340d58427103a05a407880e10e8106ce08c83f3106a15ec3e787d111e228440d5884f02d203c407087608357159c301859f13721e143a582810efe193430d82a9012616e458a833106861904216842f05ce12d407a82188337066c0d588c703660a6c42e41b380a2017c0d984950882287c0d2880a8367017c08c84270f7a12940d281b7101506ae02f8051035606ca10cc43f08dd06ce0d2829b036620040e581d3138620ea0d5c05f035606940288441092a017c17a8603143e167c15681b31372072c0e9878b058a1ffc37983270b6e0da2107c521042e072412d828c8357066c02881ab00be046410781cb059203c407080ef15221d7c10b8816841f06cc02f41d7884e06de07784e512ca0b242348445104106ce301859f16e62eec4dc41ab80be0696301859f183a14e20d1c495000d062e22281ed06fd000e30180028203150c11184a5044102ee30185a90489014605d80510c12062c24d8ba701c623a2028c22300be00043e188cd118223ac473861b0c06159c2cf81a310c62f8c19f82131092079c5b48b6500aa04040318c1f17461dfc14f8050834700044758603044604dc63d800311d102ee02f80bb01c6072c47588e7105e186c30181d30b3e21245a58b6510222cdc29c40bb8346176c2f380e3118223ac473882f0b3e02ec0d841a38002230447588e7105e180c2cf8b730d561e044dc8b190642064e4248b4b1021062e07188d283070e842e085610a8905fe01b837a82470d0438a410994fa153c10d85891505034615688f10082219205cc5fd0c5618b41ca84628083186c19f85190ade26f437586ef0d8e254435686450b7615440fb82db0bc6307c2ca85c90081019636385bb1495017e05c806501a2042409184ab01d21f5441b8be1176a017a091c0e913b2186c2558123113a05fc5da8835175603a41868bad08ca207426785a707b905fe19f89a3103d048e07489d9024605fc0c581831065062e25580e9012a1f445f0805f88ca017c034c5070285017e034805f0821060e0bf80e913b212ac3d2883503562b140c181691039060e41287a30c06186c2cf86330efe254462e82a90b72200c0c7883102861104407417f81d2276430d84ab007e29cc41987cd0f222f843c08465099e0f742d3884d02e7079c1644123867e2f3c40f803f012a21a2084c0b901a201940848c7f044612ac07487d510d62c7405088fd113a2b1425788f917f2048c0b4885082470ab408f8c4d15d22f2440c411f8b46074c37686ef0de21d2435687050a5a08e41e085d8821302e406880e913b2088c25580650212047c44e886916460cfc1648bad055a07cc0f2884f06d21d842d386ed17ba036a08fc0e9023e276425582ad02461834177829b137a23dc3e686eb158a0fa45fc88c5029621340b4c2c706060b220a5c61b0c1a26f437589510c8a16f452486f10e0a1bb43c086c70b4e084c1ee85d90bc612dc201842f05ba05fc58341238c3612ac42f88590f56219c43486030b3e2b14319885d0f16200c379886506da11040c7882c823f276430d8855067e2f3c43485690c06167c16382c9055a2b143198a15064e072c42e878b0f0a20ec36286b30e96254c0a583c10225042605c80d101d2276425580650212047c30d8969055a158c5dc8bad12bd047e032811b92d20ab44398866821303a44ec8855067e0b1c16482ad0ac6170419383851076) (q (ReplayFast.packedGroup 6 0x3b4068411183de270a086c60d159d03b607382ad06d21bbc37886ad0e0a035c08f885c81af0ab428c856f00ae15b406b8b7281a3039c18a8339094a0eb438d80ed10d20aec15689bd0dd61b1c4d68a0f01ea258c06840ed81ce06ba066c06500a2129406640d7846e072c0fb8186819b015418a833900a2186c00b805f0c2e2f5c5d08559019a20ac3d18825106a035c30485c114e62d0c0f781690f321e443ca87fd01e2038437986dd0f021a840cc8741155e0db428e828d03ee151c2ef85f506ca03ec17f8147079d033600b8ba10c2e15645eb8055062a0ce4028805f05ea03341048b4303de05a40ea80f101c227cc1fb86ef0a3a1ab414681f701da231c02b82ad046d03b602f82f5035d033617a8315067209a4086406580a2005c02f80cd00ca0c7c190830f024a044408e80a101d90446252856f0a32045c3ff8a1f125e1104144821a81271b1c326819a80cb039c25280930ade146408b8111103a207c15485a7067e18344de8c1f0dd6178c0328976822312942b78519022e039c15681111076047e3068040822f07bc614853d08ba118405c860082230ab428c85430b4e04441b482130dde24ec4bb86ad00ae15b42dd819e82230ab419f885d10be1eac02b856d022220040cc853913f61bbc37881cd0d5a1c1411b85d9085e048a088ca1f065224bc2228c388127039c30d871b012620d440f85c1067e19143cc86f3137a0dac154819901db081440e409381ce186c156809301da231c427886900ae15b40f78c29137a03c407086ef0ec21ab412d851d07d503b6050816310760cc41938c2901e203843b8865103c618ac3168a8c81270ab438d80e70b4e024c46388d9116221a4168856d067e26f42f186eb0dde1bc436386ad0e0a07442ec842f1601024e2d382ad0e360eb430d80a10ac617044ad885d0126174c27585df0ec627c448c8183029d039e1788276819b014400b80cd00be12940738617174231242ac80d701da07dc1728331021b0eb430d82ad02c60da4463884f0dd61bbc02b821312a209542ed8a4907e613ac4f840ed9892017c07680570f76056442140ed8a4a0ab411b86ad0dde14e40af815904220ca440b40e785ea185c5d08c490ab2035e41a881d055204ea066c30f063e238a028c01700be014402a8339062a0464066804701c6035c41740518232014407680cd81ce02942bc811901c62304431807b0c1a07dc121876711d2033447240e78af2186c06387670af6000446088e511d2039c03d40ed80a2011c07640df81c6218c06f82ad0c1a25a402088e881db038c41780e301ae037e18f8c491091035e30d8163048623a2028c331067e0144071886280a304640288579018e1d9c2bd8001118223a45b4856110922b7409d4051808e0144071882e80a3035c190819900a2072c07188c100ae0b9c164853901ea032c49940d78a4a038c15688110652090c0af815904210316062810c80a3038c156853911822444531404785ea035c417403981be1192018c0ed02e1005e028805f023200e402384950062068c1d68017174e20da00bc05f0232014402380390062068c1d6886b17a2218447c88c90ad6017c02b833f092a110450f8819055a06641b786eb0dde047c356885116e608dc0e581f700a6015451880f101c2005c2908a3a80a725443638627147a26b2018c495088223e430b8a1f0ab220640cc810100a620dc46b8ba70aaa03c407088fd13e2005c2e084eb09fe260c0ee89db041a2e4c19880310736192420987990f2a1bcc382836d156a0a5442882b3036609e2029c1010c2e156446488f90446015c029822082030c3c18e82c512ae02d63e4885080a70ab417a81990faa27ec29c81cb03a61bbc16282c90d120acc06580f101c2049c15a83f6808f00e446488f900a2017c4798047106e014c4358bd118fe12945d388fd0742281c118875d0be209d2029c039008e20dc47988c911f2017c08c80c70ace23f41d085c1140e24643ab87630f262ad4563818510a1011e01c805f00a2011c43588c911e603f419f805705ea12343f787d3116a237447c84a5055a014c18780b5031e066440c80ef09ca05c40188468816b1e74097405380ae15ac17a894d03fa0da413380530dd61bbc02e86c70d5a2bec637408d854227ea023c0390446014402f8119094a08842138047061e0b1c4ab80f1002d011e01c88c900be23cc24688f90ad6014402b82f5055a09543778539022e206201cc05100be046402387cd016a1254220803910661edc5d385590aaa23dc4b189f10346044427f8b93035604044ed820d03b62da41ac808d145500e602880b500be00e44338bcf0c1a231402f805705ea110424a8a1f102a2fe40cc83210a720ab437586ef13f60fa462786890d5a072c0a582bb046e213402a82d7178228c201cc8c500ae0bd422084950072185c50f8559102a066429c82ad0dde27ec34486ad039608dc16481f701962e0417440b580be014405a8833118a23bc246860b0c3604642528ba711ee0e840c58867179e2fbc07e8a730f321e5c368873303372d54507418b894a2e9c47b88c50ac21f34508810116d205a407880e107ed04064268aad027502d6080830f062a0c7c19080b500a90406462805f00ae0bd4477848d0c161294080881501de13942348031022e219c5e780fd04ce063c0b88bf9065a) (ReplayFast.packedGroup 6 0x1bbc344833b067a00ec2438b95013e17642ac8616813b0ca440d403b86120924137826d0076072c4838130810b181426a85ad16a501ae639886c80b70aa400d403d8bce06d416f401f974a206a00dc6050662000403580d309b2006c17882f510a600f400f8784807b136406986050cfe18644d3814502c21a6400fc723148a31e200dc33100d6007c376801b04fe0dc200fc0d30002028a00dc2f900d61364069833100021f5c05186ed06e2028400d878b0d3605840b28179013a270200dc001066201ac069801b01461bb41b880a10d0e123c243867f0c3217bc30e82ad09b2017c06982f90c0a0cc401e89a700c605140b086990e4611641b986550e1e1b9c3328355010a05f4093801f00b5028e26c86970f02058433f81450c32269c42940a1867a000417c87d706a601ac00d848f090e000441c8b6f119500f640e8b6f1085006e26c80d300360dc437689090f02288433f401b814200f426c80d301621e2c3c286630d361c8c098816508a6028c00d840b16c502c6050803d09b2034c33f83dd14421ca4331869b02620594051801b081e2d8a050c0f90bde1c82035c00101420bd40358838814300040358839055a0dc437687490f02214c048c0d1058a072c0f780ff0ad2167c1bb408d8c3e13441f0407d818a10244b7406b81a22da44c18b3316be1ffa02fc60500bd018e26a8c2080bf187c28a4047801a037403e4043907a0c7c4d2401789a22c3a000c017139e0002020c51d114d00ae2548577005500fe16282c70c2e2a440488a8a800700445424001807e000c00b8001093e038c4758441143e040440c403f8006005c000849f008e017c07188eb088229fc50f8819058a06644ab808d0169000e00b8001093e011c02f811900060c5418f832100aa00fc2208a7f143e20543fe82f5055a010409280a1023a0ea40764041979629dc108403f8006038c190831f0325000e00b8001093e29d400b800114fe00fc5fd8002807f005c000849f0082110450f805f008e2cec4ab8063008600fc30d806b02c623da035c61b0c06058c0d2824e8087011c198833905ce0b9402a899d0e55010607180170002127c417804114ea23a2020c2ad070a2cec473402b87220f7c1ec80b100d600b40158b568003005c562805f0232005c023811501ce000425483af01ae01042bb839107be0f6402180b118ca03c403540d781ae186c02f8315063e0c8402a8125040e043c19f80fd076e1e9440e87fd024213946008443007101065fd80d70007000c01fc833007e20d2001c003023621a414d88f68003042408b86930002218c417805f01ce0ab405088e9023e010406f8b4c823f005c000882f014223a4156833f114a1f0c466861b00be046460888e70426167c14d856910922734558832100aa17144088177181a18c433d84cf146207b43ba816b02de14240d3808100d60e741f14117808e005c02f8119022b0b141638a91037a0244562821c81232a44048828f151e0b9a089c4a912f9042647587ef0001035e41b88fd014221aa067c61b1415000e38d833f179e21ac0018868808f011c00b8b3b019e035c02a830f00be005c03184ad021221441968819155e1bac4a88ac714ea23f2084c017095a2dbc3138339061e042408982ad06d21bb43c08a0b109a0cb440a41138ffa0cb440e41098c4e005c02f8aaf0dd61bb44a88781158e282c53a88f6819f035c02a8339061e005c2568269065e03bc516838316de018c15483690dd61bb43a48781019e23e441b85a30ad2074c29640d7861e005c256832901ae034440a881905520e1453a881681af0c9c187805f002e066404682b3109a06944e7881c811b005c4e7801700c60aa41b886f10e0a1bb43c087490dd6033c47c88370b4615a40e9808d0bb22ad4296804b085617041c183e311f9033e4a886c700be005c256861b0b4e264c08a8be51066178c0678bcf10ce29cc5248a0f11ee13ac1e188ee819f056456288f680c7005c02f82f5139e2b1441988370f1e20d45fd860308e5011e00b8b3b008e033c02a833900be018c07188eb1022304419682131091018e31380e3155e23ac47386ed18221e0403140d186520c9c3ff40cf819e2cec00b40cf819e0ca40718810819f005c256830f00be2dbc07188eb105e06944734047802e017c4e78046809b123c4ee804d019e1962066c5ad0b3a1c4a062c4d10876296a046c1d3011901965dd811280a30ca44974049818a0b9a00bc051002e012407180cd11d5012602880e311d6129400b805f106e0bd4024886110d60cfc0328441014223f428c80d1143e015440c8053022d0196435883711920a24479880911fa15bc28c81088093014407188eb094a232400b805f01ae01540248065075a146406840658882111c03284e315ee1cbc3d0406581720192024c8c9009223ca06bc2ad05ea0ce45608b7f06d223f437786f10d5a1c1406b4049891a038c475856d00ae0ab417a804904aa206437781010a710446316839481db129428040d18882180431580b909fe1212032c441088e1e8422f405180a2005c0668064812703f404940cd894a2ed2032c051002e017c0328055019a039c18a83390c36034440f80ed106a15bc28c810d0dd626f455782a90ffa044440e41178dd627ca076c33914e629e43cc82a90de6207455781ef13861ff2068c3150672)))) (q (q (ReplayFast.packedGroup 6 0x4dc01a88fb176a007c24d83f4806b000400d82f51072273c465848f006a167c2f786210e4e016c442401f919604dc47f856112021f6408c807b13f207ac5da801f03ee0b2424d881b019623d45358081074217b4566401f865207ac0ef8bd3015e0b2200dc0011202000401e8839055a007c47a88b911c2006c08c86050f821bac37686ef12121e0434486ad0102017c031864b10361bd4389804d10da016446584ad167600fc47d859f178d01662b6808c809b1be4363848b003603f403e804d184e0e9201ec0011202000400f88f5091622e447087d70232181401e805910da031c4e788ff0af6232c1d08073051623ea039c0011196158408c807b03d615e40fb82c9019601cc37586ed123224241a7854880e7000400d836b06d20664154881b1686214a02cc6050036000402c807300bb22145b48852803f000424d88b911c21f5c00d8119003e185c48085590c0a00f402e8839055a1f0437686ef0f0202344658b3b158a23ec47f859f00f2282c1ee88530c4213640488884811b123c02b825480bb088c0638bb5141a0174211401f88d6000445c88e10fae006c43689010c0a00f404688390f821bac37686ef0d8e24643c086890d5a018c325805f0dea1c4c37c804d11960e8c049857111f610942b48a0b0bda007a049c86d11fe1c6c2b18201016d01361568001117223843eb856d00ae2bb40268236811b126c5b78767176a2e9c4658a0d00bb23ec4f688fe803f000445c88e10fae006c3e0859f007a1bb40428aa30a520bdc3c080f70716192c00f404d83fa017402640878dfe0f2201ec01b0ea21d2c37987850079021637586ed0d8e1e0416e85f11415020606986050a3d01f6309809280f3158c413404782a609f402340598c261814310848b087211ac07e82bb05ba135c1dd86c90d9e107c1bc86df12121ccc17e82ff12ba0162039c2a90b4e0da437586ed0d8e1e040558a0e80b312f40bd8585037213d439e868b15c100f61b58369032a018c02f8b6c8037000400d8900804315a40e98232803f017c482401b8662000400d801f0c32221419a8337066621b417281f705ce03d40008885062a22e43ec88e10fae181402c88f50872122c50d881b1762214c15485a7004218cc3bf878b0c9a1bcc1b882f5107227f44e788ff0af61374465401f80360cc402a8335066e0ccc000886d05ca07dc45c87d911c21f5c02a8621062a181402c88f50872122c50d881b1762214c00f883905ea0a8401e401f90da0b940fb89fd139e007c47f88cb17a607ac47d85a90625016600087d911c218143b3855900e60bd405382ad10362ec442985a70c661e2c02c896a80e7000441c84230af200d447d401f82b629744ed8ae3003e2a9a01ec5a70c662524010c6050c420c5431987850e461e2c362819d00ba19a4039826f007a0082039c6210c0a0944126868b00f9006e00d806b8002238201dc0eb1595007e0758b3114ba2b8a00dc01b063e0c8418783310002007c315862d00e61f64429881b0f5a06846068259060e059c0a982cb03da0fb200fc01b063e0c84187833100020c243ec88531036194412f825902aa172c3a287ad034200ea00dc0010036063c0cc801f00e60cc4035407381a218ac316885310361eb460684e701020c440b680c101d61d12035c0d10612214c40d865104be05542e587ad0e8a00ee27380811255007e00d8363033a06540cc800100d6007c01d403d89aa102c228403b85f21f5c4e08283050e181445c85a70076017c1e580630dea1c4c38b866b00421afc3b285d30ada021201dc7870e0a1e2c362826f0ba617542b6840708620084335871c803f01ac00d836106c606740ca819905f20cc4000833b003e00f43eb805f0c2603f433980890cba1cfc35c866709ea1ddc39a86d10d8a169c30283cb0c660f742f884d505be00840fc8256803f0b3c11186050fae19cc32e86570cee19bc39f866709ee007c30c862b0c5a22e440d88f50f5a0ca41ff85a70c661dfc3c587850d8a1acc3a5802104920c1c0a280bd05e60ed42b1856d11f623fc2b888ca803f1f5c04e88b906160c240a282490076181400f82bd039a07e413686bd0d8606ec3c389c4804309bc136802100f100f630980fd091611ac19d819d032a00043bf864d0eee2574520867306ea1cfc27a83e507ce00f2035c073003500f630980fd091610e4235833b06c20674302877f0f161e14363864d0cc61c8c3bb895d00d6090402e861f09a203543458b59007a1dba039c001033220e402dc81b06521c2201dc0cd00be02343c4401f8c0a007c02f83cb0dae0f7200fc77f0f1602f4362865304de0084136401b80020cc400d826900760bc417a80e7003e0d7c26c80d305f21f5c2d383dd0f161e1c34d870502c205940bc807300ee270414385d30ab22ddc0bc84d907ba1e1c38287850e46034c3938453097e016c3868694803f297400f809d06160c2416382e50182070c13183f900660b12042c087050e10d202dc087050e17542e983bf0861007e315862d003e20e43ec886d10361eb406e89db01d60fb201dc03b09b2006c302805b0b4e2d4a01dc01b0c0a016c1b886ed0f0202142d386330c3200ea035c48b00020cf43bb80fd09ea290439e83750de900ee0008331013a0c24185806b06e21bb435f8331013a0c24124826f04da00843eb86f10e0a) (q (ReplayFast.packedGroup 6 0x18240b1410d86920432046c349011905be1c384590be6028a0b6c0d5172d0246200838f012210c20b5c14708c905a6259897c802b041c00a4167823e2f644f6416585de1f020b1c61b0ac6169c15285c11561058630284d9185e020208ec321055a167c17a86030a722d4c37686ef09b61d243c086ad0a521e0c57d8c68807f00fc070811c82bf074c45b415b96f6279a0acc497047d0556069860082a710bc1d3415188821802002c0051789011e0028046829f00140bf4035800a00d201cc0050071052e00281aa823b001408e4147800a2f820a2c005114d04ee0028bde826f001454f412f800a2b8a092c00506fd025e002809681430c5c0504123895604f2008c543002102965de80a4807f00fc05240038a86000a024c5430091043608680a482432f34052411f974e029208ecaa90149046e2a189a0822f086c052411585a60292088c8770149043e21380a48213150c4ce4101826e029207fca7d014903e653b80a481ef2e8405240ed85220292071ca830149037e55980a481b326dc05240d7842e029206ac3a90149034e29080a481a3150c2bf40cd8ade0292064c5730149031e2ab80a4818b154405240c18aa6029205ec54f014902de28c80a4801f150c1d7400d8a860eb2002c00f000a00343b580b580021d12059c1ef0a3616ba058c74d1415007e3c4874f003d02ae2d3885a814f03c41664011802228da052c8ff0002225a03fc74b014500c603f8030804f009c57e40518f021d240e980508147180c2cf85670a51028631382ff136a051c0a4889e802b21c443a401381c2235a005c3fd002a002c009837b06fe118a04ec5ab04e2102c29640958ba6170444d408f8b822d3c2e985df1705014e1a4805280df1594225404f814a2cac411403d86522012016c62b022100960278891095603a40168895004a1d9c20c844109c6141c233803d07aa0982016c89b1132186c050804f112212ac5d68bb5174220fc41188970b4e0a942b185c101461d52012c89b1132009442b80a1009e224425580e90f6a033c2cf877f0f0a24643a589670ab200b444b850f05aa2c145f08822805b12ac0748095177a00b41c189bb056100b607482c908d2119c2838445007a04f4016808f00dd009644d88990142013c44884ab01d21ed43d9888d110e08fc1648bfd178a224c0e58823112a1ec40558897111605a4012835105ca0cc4401404f9132029c05086050962227444d8617176a225c30d85591046170402784d9100a027441f83510b4e1d5204ec1ef1261013e053889d16760eb4445889b112e17042588bb51046185c2ac861b0c1218140508a4d0efe1e143c3891912a21c8c32184eb013a02c444984890742013c2a540b18f6a1c2c523847d10ae10dc02382c90402032c2a583b308b1027644d80a7113a225c2e0861b0c1218140508a4d0efe2544321864503021e1c38287850e4612c45da88230c2e15643d9888d110e02cc5a385c30bae02740f785950b4a1664157886f016202bc52a8349070626a4449885701960322059c83f06a221e2058cc6115fa28e43b540af855e0a744b740a7912a029c5d98823113202ae0508bbd112e226c30487b1070a170406782251165029e44c88951116029c44d80a10c3626ec10140a781ca20140658895070e181c258889b1132028426c86170ab229342cf817481430c3c050897f013a21bc18d8805126207b462540a38f6a18143018891178a2252050c83f0646010c5e48804813b0c9c16382c512fe3062049c5a706460f72048c6f70e31023615d86dd0da20b6c17e81f7167102261a682ff02f6191a027c8970742183c100885703ee0ba407a8a4113de22543968781121207fc0fd86c3087202240278229045a0232044c3a10c1e080442b81f705d203d452089ef112a1cb43c0890903fe07ec34f86c30cbe158421c83c9071202241158227011b22643d988870c0a115406582c705920c3c0f981e503de1dac41f80b30b4e194c31c826d0d6e1874310825681132264302845501960b240e581ef06a208e203bc00111da006c3fd40758066032c0e580e905860384077808d0ed620140d681e503c206fc04e84cf012220fc437831710460d4444a85a30ad21f943d9888d110e22643018621012618e40c881970efe1e2c3c287870d8e1b14359874b0e0a226c136827113a61764125807500ee022445781510d4e082a048c76b099202441e9409d811a208c01980e10ed607840e581e5037a070441f8351112a03bc44c88050c060c8c04e80cf113502762d188230ad21e143c3874b0e0a274c29685d3112e0e0c2dd8a6d0aae0a2424a8b9281270c5c30185a90c4218e43c5869b0d8a0a8c487824b052e09b2048c62b02ad02360708a4280430a94010407d923225444cb8b6714e501ce48c86c70b82158c100892c80b712ac2c7841080b3225444c883f10de16a42f040518b520dda026c895107e074c411404783e607941bf40438086226441f831910dd010631080d8807f13e40f281f306f900f607484a7028500ee0de82e4806b0c9c0f78c29006a014407088a712820f1a01ac0411851001e24a8b6f0f6e2ed42aa80068037000400d8035110a0c5448040358002006c01a881b0642240201ac00100360c3c480831f10a6303401d80470e89007e31885ed0361006e000801b05ea20e44e780e71202) (ReplayFast.packedGroup 6 0x7ec22d408b892a11042664061819a018203fc3870c36167c61886310be601fc3c2408980ae159c24786e102a60f32043c39305b10216345817e80a7110424880528107189c046407982760b1202fc4a300bd019e5058a5f0efd018605b80bd01fe045c2c480e2809712a40b8404190a6000441f40238632180c067877f0f161e14362874b004500de48680ce802b29143bc874315bd00462b083a1013e021a004c839002a01044768009000a23ec46583870ad6181c034890110a625d401c881b064e136402a89790f0a1c8c3a582b1142605ba004c01510720104476800511f6004408589df00122752008c0a50022005441c804111da001447d803705ce0ba4004c28f001206a404b40378966012c3a28c6300c228e401b80850285012e15684b3000a23ec052855f0c0e019c16282c9061e04cc0258853064e240402a80830b3e18841c18c1b1429012e303804a80cf181c0f08853009701e42d1874b0f0a2404633808907ba015426c8bc91035010600288fb01d212ac16480ad0206012c052808b028601840338745007607841ab88531202010402a408b800a03a40ac82c9095602b4081804b055a281418789670ab223ec0c7808b00760784198885306da1bb40288900811704d4255814f010b14242d8404b80d205d442985fd03da078409740158116041c00082b7002a23b40748122802b000400288fb17e207dc0458107056e0b9c00488cb002a062425080cb18c623d41608110801307dc41c84b3014a050402582ad010a002442940858abe01e40e98ac8800b05a400240838ab6143c301859f0c4202c4294403d888a0492018c03d10dd00be0c7802f0ff601dc0cc881b09ca00c2017c05b1072063c25880850072185c0f0830f064e0cb448082c9110a206c01780cb01d2188415688ed0cfe1e2c3c286f30e4600240a08083021621b41998164810718142ac88f514d610e4465845902d203241c188fb001e0f6c2cf842b14290026258890100720c9c4428621065a206c04281e1059203a4476867f0f161bcc18780090c2e016c41c8133014e059443682e702220ba4147810906b2022c00a818d057205a41eb850b07f6020c52740a786620ccc173886c810b00e4193888509622404633805b1072318c09e80f5014e1d14081810518c221b434981ef05de0ccc47d808502c9029e0f682c8807325fc31e8a570e8900be267818f0072206c0cc84d90ff623b425880e901b611a40a1802f12520b2201cc32d006223b403b817912fe18f44cc874480630cb42528c01006200e4222874480bb033405b80c480b72404009c05b0ff6226c00d88ed00ba2f0c222858f094a004a02ec0e500b61fec44d801b11da029c16480f101c202d402e81df11f50176072889b00b61fec00d88ed059203c407080b501de206c0cc80a7061e04042c78a1113b6143c00688cb08821254198847d09fe2e4c1c180a30ea21d2c379878506da282c154862100b9039644d805b0ff6039c07680e511da21b400380a711ea0c3c08e888516d203f40c9837081fb016c3fd886d01ca23b400388f501fa163c465848d01da1bbc344812b0196051c25288d6823b0ccc15d891481db039447680ed103603bc27284a502d503b602d87fb0332226a053c95713062f0c053874481cb016c3fd801b1135016e02d88ed0e4a23ec5d988cb18660c3c07288530da6206c48084d90b3e03b2072c0e5113503b6258816681cb1c945d9806880b71c94074814701ca07a402d40e581d20b22050c5ff01d9027e2e0891909820cac175854a813b0a0c0bf408986321782011c9510d760c6430d85a303a60a942b48b3d161a2f6c09c859b154602742968b4f0bea17cc04f834b0046022425a8185014203442698641098503460a4814d0315018e18a82bb06660bbc35787c0802b022c00a405f8886137c481401d89c6137c3d64005919612c407b800d003a21b42588bb501ee0044096874503ca001447689010c0a20e430b85590592032c072881b09b2017c3c287870e461c1408e88f513aa27ac4ef8a59042a10dc27d845908aa0d641de8c490156214a02fc4d912f2024c4428c4910a500762588bb510720ab400288ed1202181463386170ab203dc45c87d705de080406881650dd61bb437786c70f021ab44e8806300be192c00e82bd057e062a068c4b101ee2ed441c820105de0ab400288ed1202181463386170ab222e43eb833306760cf44428bc91892206c42984d90126169c176878b0f0a10bc359872302fe2c0c00e82370c9e0f141e0843d08a101a646588fb0ace0aa413489010962319c30b819511da03a4164813f039630dc41c80d1122617fc220805105121aac3b28ab50b76031c0fb81bd046a053c025806908d106566338195032e206c0e58bc9040618844424197832a206c07282c8832b0c742d189010962136404981670f0a20e43a5815e832700041548852823b10e4244845480d701ac08e40af80d602ba050c06b0141062e035890480db01ac036418780d6200a0c2c06b1729060e03586f482ff01ac337417b80d6288a0bbc0dd01d603940bb832d02f6295c3b5417d8996087a0bdc0e502ee05e6072801b01d603743b9832d14ad05de3ef801b107d05d607484ab186e0b220b8c0c90c2d01ae035888c803f167c00f40958ac20252044c62701110166021805882c7))) (q (q (ReplayFast.packedGroup 6 0xa6301809a804f12b40b8401f863e014200ec4950882022c49c8b9708ca00b426287a880332014000881a802721b441c880911950026000800910d9002e00d8893111622643b5859f13ce245c3a78805124a0202001c00300aa040c00580130162224200ac4d90196215c302861b1046167c0b0863111261dfc3c289190e461d2c16a816f11160354050816c8027002c44c8605089a226c30d800300aa038c4118097004a040c09282c7058a02b40658177039600cc2cf880501e6058426c80bf0186224c00f8631093624943bf87850902297c3a580d514e2222a005c00300aa040c000800b089a00e403b400b80060154071800110720ab448088b9005e040c47684a5008a281440d87fb00160c8429c82f5004e00d437686ef0de2180405687490d121c14286859f0c0615a40358b050a52176402b80cb077a04c2001c03d0006000448080131072188418a801511da03a402280e101e21fec005881b0e8a185401386ed0c021e0428e8a0b0159005600180011202004c41c82ad005e00f4226860502ee01dc40d800909b226c44364003807a032c17c889b004a025c44387b31132186c0148857144a2a24402801d089a18144bc84d90efe1e2c3c2891912a21a6c391874b16520204449849b0c2e156401b80ad01ee2ed453f80030c122af4411888b01e602342478019002900de302861b02de01f407c888a803b186c00e800b094a03840788027025e18042148155038a02b40338a908053226444d861b004a00f4167860d01b6014c0148041003a011407080f100ea02643b58a0b015a14740418799150200da020c97902ee2012014c2cf00a6036c15d889b0c1a226430d80970efe1e1436389510e0626b4507834705b619141a58a8101ea224c0fb85bb01b2126c02e888b0052047c056889110460e1c044403d825600f416481cb016e03fc08080ad058e0c3c07e8070807b00f4000802f1202004c41c886d0c420c54156806300821bb43c08a0b015a01840668c150c2d00f609582c9058e072c05b80ff02020c3c07e80ad00e20004004890100ee188431d84a5007a012c2084071900a009404b88230ad22264301859f1136186c06787850e9606c415885f3070601c424384a517362242038c89b0f62186c0b8888b0406007401e846680a7013c04b40299136014c42b4027804e00a401e80ff059100a608082c8804f11042228443008a051422e8101004e02b40438055013201c4014800100261fec17a88388053110444d8097009e284408780291045026618a8bd480e31884301859f00e218cc548877f0f16043c0fb89190de6265c44d87fb1036284430a8838810f040c088815680e31a4c08086210c661e2c0388001005e1fec47a811d10d901c62ff889b0106215a022c4a501fa004427280ef02461114234814f0595007603b88908023139407784a508c9002e30c85fd0016206c009889b0ff623b419088390c2a129437686ef0f021ab450588fb016e00dc008846301660072008c89b002620e415684a505ea17f42fd802d07220e5c44288cb00c601bc43681f705920a342308136801718642fe85fb0002201404b8891094a004408f8823006e02b42cf86030ad2002c26784df09c618c417d878b0f0a18ac2c8874b00aa0c6c022846700ea0384078876b0392035c42b86a31656020a022c38308c226ec296400b815a000408f8823012e18642fe85fb08ca052c231824700ea011400583f101ca18ac1cd80d700aa032442b8b2b063604343bf80ce808b0fbc0b8839a801717f4231814b001618bc2098415020604440844037894a03da008c4a5000217f401b88230022162c02282fb0b66131c23185350c2d0116209841708c500de00086190bfa2dbc071888b00aa2ed418d80ad019e0e643bf8a5f112500462e08001012e17f400880ad0b3e00a442b8201010e251414a84cf02962cac59380ed00a900a60008bcb01620c3c3d88225006d00462b185c10c1200043d98887012e18642fd80b70a7e26ac09682c5070600b4006888b061e01541648057019603843b58029164e215c146801103ee224c4b189f101ea13ac0be8abd068a0e543ca86850d521dfc2c086a1024e01bc3bd85470322177c07d80ae805306b402b80550ac6088c2e0860900021ecc44386190bf62cac14681f70386085400888a113e213ac55e83450f2a1dfc35085470bbe192c2b189f109d60d143bf86090b822af43ca86a10a8e177c07d85f30bea1dec3c9879112c603d402b8045052a08bc083807100520344336817a802318242468010808b015c2b185c10c12258c4f880f5008a13ac04c895b157a0d142d287990f2a1a143b1877f0dba1a842eb85470a96177c2fa83b90c6a03ec094815d0306064417f809d060101061778366805f00bc020403980720102096c1f1008103960728040808709a4021405984d20162026c269009904ae0b98040806b00d4020412598920102091cc010081045e13483508223096c020410b84d207d2084c27b0081041e13c8040820b09a41974103864e0102080c1e1008103fe0f6804081fb0cb402040ed84ca0102072c52304b9038e5b4804081b70ccc4cf4027804e0102062c2a5170902de0f78040816702cc02040b1858a01d4163403f895200fa056c8fb00022252043c569010d029e152823a812f00943f2408d8a2e) (ReplayFast.packedGroup 5 0x10dc06386010526171c1ac40198066042c3b580bf0241005601b802c801700dc005802d1129002e16382c50066072c04b8037002a047c4c184ad0936002a00ac097003e208c00181170b46056c4458041113200dc0018097003e208c064802101a6006401284ad002a226a010c0c1017a07dc2dd8021108200e2020c097003e000c08b85a302b6222c01b80d504e6025c00f8003022e168c0ad888b0c0e215c01b804100aa00e439885bb00a5010600f88570ec61db432686b300aa31aa00cc019009e1daa01bc037095a01045b788228083226c01b84ad00062264014897d112900de44d888b012e000c01b804310ae010444a85a30c0e27b402387470e9619343c28a011126226430d89b914be0c3c51380788083010401b4043806e222c0018043008e2254020c9f9061e000c44c86050b4e01044dc40478b4627b43a3891914122a92021c003176a22542d189ed0e8e226430d807c806f010c41180371116126c44983a1012e000c08b85c10ac2123c02387630ba6169c44c4043904600dc0018117004a208c4458561001a226430285a7173e186c0b1895b061e010c19884eb02362d4402440379116025c00181170b8215840068857003e0804404806f11261aa448c895100e600dc07a85ed0936120c2758abc80ab035443f839f01aa301c4494041812e000c01287870e0a1e14391877f12a2246430288870f66226c30d85c1008218245398abd104606042bc81eb00aa222c03d848f0ac202540fb85d10a8e02a414c834f0a2e021202ac4ad1769014e2b4865f1216298c55580de803303ac00c404f81ba0062023c60b013d0116304808e8083158c053403d8c0e01fa01cc569018900de308893c805f181c1d540178c0a005a00fc0e7009d00260048890803b0ca400c401b8ada222a009c0ef00310046220849312d90026000800580b620e400180110ff6009400482ef000a23ec00980a516b6180c48040138006001400887fb00d20092002c0110ff6001401240118232006c47d889b00ee044c44d801100320664001831d094a016c41c82f5054a232c2b68057003e004c480853913f61bb437781cb0f0209541628093091a0414267802f11e9004e00688391196015c2b6811910da004c4fb801d00a9007e02b856d063a0bd415289010a72169c37786f10d5a1c1411b85d303ee16ec02e401391ea0a24009401181de004422280470591004e00980608037226c02d88390ad2000c0e982a50fae006c17a8901003e0c7c37686ab0eca1c443e083710c2a2dcc0e880ab050a024420386c0806b1114023402f8172110420c842901c203c405a402d81ee12b42528c150229)) (q (ReplayFast.packedGroup 4 0x2c444a830f0c06226c30d89b900fa1dfa003c00d104600440128bb5112a2dbc445800b0012001c449811f113202c41878399113500360018899002a003444a80291135003600a800f0022002c004800d0026185c16480350a6d003600a800d1116158c00181171132169c008800b00120c8c44d861b008a256c1d084eb1272224a00ac223004a002c0048015003615a444a803f0055005600a8003022e025c00888990016002430b80c9019a02c444d888b112a0c3c067805700c9005600181170446226404b80110016002444387b3003e012c07b888b112a01340588057061e0144355823503ee226c17280bb00460cc4286886f030e0c140a888928023002c2528008801f15dc0058009072212a402f801507b2003c0ec801109c601d417d851b0a790056005800900be15dc1c884a908660bec28d898f00ea1414234400b802a2254303800b012e000c44387b3003200c400e88990c4201643c287230e96008424783870146005c2f9806c8043002c00c8895113200c401b888b0006221c3d984ad1136047c01188228033225401b8019012e123c44d889909b200f200cc0271115002e01b80970006009416380cb00160b1400a88950032260c069803b037a043c4118bf101f215a4445848f00ae057c1c3874f0e0e24941e4802f073e) (ReplayFast.packedGroup 0 0xa000400888990016002400185a7001a208c08f8007176a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2206298 : (runProg 6 (evenMask 217) (s2206298,get4 s2206298 0) p2206298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h89 h90 h92 h112 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2206298 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3963,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u37 Z1906 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z293,Z4060,Z293,Z293⟩,(R u7 Z1139 7),(R Z2220 u123 123),Z3424⟩,⟨⟨Z515,(R (R Z4167 u126 126) u127 127),Z515,Z515⟩,Z1472,(R u128 (R u112 Z2469 112) 128),Z3653⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),Z2700,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3983,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R u124 Z2259 124),Z3479⟩,⟨Z553,Z1516,(R u121 Z2529 121),Z3708⟩,⟨(R u112 Z788 112),Z1773,(R u56 Z2765 56),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1018 u92 92),(R u121 Z2093 121),Z3231⟩,⟨⟨(R u65 Z418 65),Z4105,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1254 57),(R u37 Z2296 37),Z3530⟩,⟨(R Z597 u92 92),Z1562,(R Z2593 u122 122),Z3756⟩,⟨(R u65 Z847 65),Z1831,(R u56 Z2811 56),Z3920⟩⟩,⟨⟨⟨Z182,Z4040,Z182,Z182⟩,Z1067,Z2161,Z3337⟩,⟨⟨(R u90 Z476 90),(R Z4130 u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1366,(R u112 Z2359 112),Z3596⟩,⟨Z675,Z1612,(R u56 Z2653 56),Z3823⟩,⟨(R u90 Z895 90),Z1869,(R u57 Z2917 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u37 Z1910 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4066 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1161 71),Z2225,Z3434⟩,⟨Z526,(R Z1495 u89 89),(R u128 (R u112 Z2481 112) 128),Z3660⟩,⟨(R u71 Z748 71),Z1727,(R u101 Z2729 101),Z3878⟩⟩,⟨⟨⟨Z61,Z3987,Z61,Z61⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z344 7),Z4087,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1197 56),(R u124 Z2263 124),Z3508⟩,⟨Z568,(R u90 Z1532 90),Z2562,Z3715⟩,⟨(R u112 Z802 112),Z1799,Z2771,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u121 Z2106 121),(R Z3235 u64 64)⟩,⟨⟨(R Z436 u89 89),(R Z4112 u126 126),(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),Z3574⟩,⟨Z605,Z1566,Z2618,Z3776⟩,⟨(R Z859 u89 89),Z1842,(R u56 Z2860 56),Z3924⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,Z1076,(R Z2169 u122 122),Z3373⟩,⟨⟨(R u90 Z482 90),Z4135,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2380 u126 126),Z3613⟩,⟨Z699,(R Z1628 u64 64),(R u56 Z2660 56),Z3829⟩,⟨(R u90 Z904 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u101 Z1936 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z330 71),(R Z4070 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R u112 Z2250 112),Z3443⟩,⟨Z538,Z1502,(R u57 Z2493 57),Z3666⟩,⟨Z759,Z1752,(R u101 Z2746 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,Z991,(R Z2033 u48 48),(R Z3179 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4093,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1202 56),(R u124 (R u112 Z2268 112) 124),Z3514⟩,⟨Z572,Z1553,Z2566,Z3721⟩,⟨(R u1 Z817 1),Z1818,Z2798,Z3908⟩⟩,⟨⟨⟨Z158,(R Z4015 u126 126),Z158,Z158⟩,Z1032,Z2138,Z3321⟩,⟨⟨Z447,Z4116,Z447,Z447⟩,Z1343,Z2335,Z3579⟩,⟨(R Z625 u5 5),Z1572,(R Z2642 u123 123),Z3783⟩,⟨Z876,Z1854,(R (R u56 Z2880 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,Z1102,Z2194,Z3385⟩,⟨⟨(R u90 Z486 90),Z4142,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1400,Z2401,Z3617⟩,⟨Z704,(R Z1632 u64 64),Z2676,Z3835⟩,⟨Z909,(R u101 Z1892 101),(R u57 Z2925 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3978 u126 126),Z35,Z35⟩,Z961,(R u101 Z1940 101),Z3105⟩,⟨⟨Z334,(R (R Z4077 u96 96) u126 126),Z334,Z334⟩,(R u56 Z1186 56),(R u112 Z2254 112),Z3454⟩,⟨Z546,Z1509,(R u121 Z2516 121),Z3691⟩,⟨Z770,Z1760,(R u56 Z2755 56),Z3886⟩⟩,⟨⟨⟨Z88,(R Z3998 u127 127),Z88,Z88⟩,Z996,(R u57 Z2067 57),Z3183⟩,⟨⟨(R u1 Z404 1),(R Z4101 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2281 37),Z3524⟩,⟨Z587,Z1557,(R Z2588 u122 122),Z3739⟩,⟨(R u1 Z830 1),Z1823,(R (R Z2805 u120 120) u126 126),Z3914⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1051,Z2142,Z3327⟩,⟨⟨(R u90 Z469 90),Z4122,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1362,Z2348,Z3585⟩,⟨(R Z651 u69 69),(R (R Z1603 u96 96) u127 127),Z2647,Z3789⟩,⟨(R Z885 u26 26),Z1865,(R (R u56 Z2885 56) u64 64),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4055,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1125,Z2211,Z3401⟩,⟨⟨Z497,(R Z4156 u126 126),Z497,Z497⟩,Z1447,(R u112 Z2409 112),Z3644⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124),Z3861⟩,⟨Z919,(R u101 Z1899 101),(R u57 Z2929 57),(R Z3958 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u37 Z1907 37),(R u57 Z2951 57)⟩,⟨⟨(R Z295 u69 69),(R Z4063 u126 126),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1143 7),(R Z2221 u123 123),Z3425⟩,⟨Z522,Z1475,(R u128 (R u112 Z2471 112) 128),Z3654⟩,⟨(R u71 Z739 71),Z1712,(R u37 Z2703 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R u112 Z2260 112),Z3495⟩,⟨Z557,Z1520,(R u121 Z2532 121),Z3710⟩,⟨(R u112 Z791 112),Z1787,(R u56 Z2766 56),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1020 u92 92),(R u121 Z2096 121),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z422 65),Z4106,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u90 Z1331 90),Z2299,Z3531⟩,⟨(R Z598 u92 92),Z1563,Z2594,Z3757⟩,⟨(R u65 Z849 65),Z1833,(R u56 Z2813 56),Z3921⟩⟩,⟨⟨⟨Z183,Z4041,Z183,Z183⟩,(R Z1072 u69 69),(R Z2164 u122 122),Z3339⟩,⟨⟨Z477,(R Z4131 u127 127),Z477,Z477⟩,Z1367,(R u112 Z2366 112),Z3602⟩,⟨Z677,Z1614,(R u56 Z2654 56),Z3826⟩,⟨Z897,Z1870,(R u57 Z2918 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u37 Z1912 37),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z320 71),(R Z4067 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2227,Z3436⟩,⟨Z529,(R Z1496 u89 89),(R u112 Z2483 112),Z3661⟩,⟨(R u71 Z749 71),Z1729,(R u101 Z2734 101),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z975,Z2011,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z361 71),Z4088,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,(R u124 Z2265 124),Z3509⟩,⟨Z569,Z1534,Z2563,Z3716⟩,⟨(R Z805 u96 96),Z1813,Z2772,Z3905⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,Z1025,Z2112,(R Z3236 u64 64)⟩,⟨⟨Z440,(R Z4113 u127 127),Z440,Z440⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2313 101),Z3575⟩,⟨Z606,Z1568,Z2619,Z3778⟩,⟨Z864,Z1843,(R u56 Z2862 56),Z3927⟩⟩,⟨⟨⟨Z188,(R Z4048 u126 126),Z188,Z188⟩,Z1095,Z2170,Z3380⟩,⟨⟨(R u90 Z483 90),(R Z4138 u126 126),(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1392 u92 92) u123 123),Z2382,Z3614⟩,⟨Z701,(R Z1629 u64 64),Z2663,Z3830⟩,⟨(R u90 Z905 90),(R u101 Z1889 101),(R u57 Z2922 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z331 71),(R Z4071 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),Z2251,Z3445⟩,⟨Z540,Z1503,(R u57 Z2497 57),Z3670⟩,⟨Z761,Z1754,Z2748,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R u112 Z2048 112),(R Z3180 u64 64)⟩,⟨⟨Z387,Z4094,Z387,Z387⟩,Z1209,(R u124 Z2269 124),Z3515⟩,⟨Z574,Z1554,Z2567,Z3722⟩,⟨(R u1 Z823 1),Z1819,(R (R Z2800 u120 120) u126 126),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4016 u127 127),Z159,Z159⟩,(R Z1044 u5 5),Z2139,Z3322⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,Z1346,Z2339,Z3581⟩,⟨Z631,Z1577,(R Z2644 u123 123),Z3784⟩,⟨Z877,Z1859,(R (R u56 Z2881 56) u64 64),(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z261,Z4052,Z261,Z261⟩,Z1104,Z2196,Z3386⟩,⟨⟨Z488,(R Z4145 u126 126),Z488,Z488⟩,Z1402,(R Z2404 u48 48),Z3619⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),(R u124 Z2681 124),Z3837⟩,⟨(R u90 Z910 90),(R u101 Z1895 101),(R u57 Z2926 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3979 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z964,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4078 u96 96) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1187,(R u124 (R u112 Z2255 112) 124),Z3458⟩,⟨Z547,Z1510,(R u121 Z2519 121),Z3692⟩,⟨Z772,Z1761,Z2760,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,(R u57 Z2070 57),(R Z3184 u64 64)⟩,⟨⟨(R u1 Z405 1),(R Z4102 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3525⟩,⟨(R Z593 u92 92),Z1558,(R Z2589 u122 122),Z3746⟩,⟨Z833,Z1825,Z2806,Z3915⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,Z1054,Z2143,Z3328⟩,⟨⟨Z470,Z4123,Z470,Z470⟩,Z1363,Z2349,Z3587⟩,⟨Z652,Z1607,(R u56 Z2648 56),Z3791⟩,⟨Z891,Z1866,(R u57 Z2914 57),Z3939⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1127,Z2214,Z3403⟩,⟨⟨Z499,(R Z4157 u127 127),Z499,Z499⟩,Z1468,(R u112 Z2415 112),Z3645⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),Z2689,Z3866⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z2939 121),(R Z3959 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R u37 Z1908 37),(R u57 Z2952 57)⟩,⟨⟨(R u7 Z304 7),(R Z4064 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R Z2222 u123 123),Z3432⟩,⟨Z523,Z1477,(R u128 (R u112 Z2475 112) 128),Z3656⟩,⟨(R u71 Z742 71),Z1723,(R u37 Z2719 37),Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1195 56),(R u124 (R u112 Z2261 112) 124),Z3501⟩,⟨Z564,(R Z1525 u26 26),Z2541,Z3712⟩,⟨(R u112 Z797 112),Z1788,(R u56 Z2767 56),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1021 u92 92),(R u121 Z2100 121),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4108,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2304 101),Z3534⟩,⟨Z599,Z1564,Z2615,Z3763⟩,⟨(R u65 Z853 65),Z1836,(R u56 Z2815 56),Z3922⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R Z1073 u69 69),(R Z2166 u122 122),Z3353⟩,⟨⟨(R u90 Z478 90),Z4132,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u112 Z2368 112),Z3604⟩,⟨Z678,Z1617,Z2657,Z3827⟩,⟨(R u90 Z899 90),(R u37 Z1875 37),(R u57 Z2919 57),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z321 71),(R Z4068 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2232,Z3437⟩,⟨Z531,(R Z1498 u89 89),Z2488,Z3663⟩,⟨(R u71 Z751 71),Z1732,(R u101 Z2740 101),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,(R u56 Z2023 56),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z365 71),Z4091,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1200 56),(R u124 (R u112 Z2266 112) 124),Z3510⟩,⟨Z570,(R u90 Z1543 90),Z2564,Z3718⟩,⟨Z811,Z1814,Z2773,Z3906⟩⟩,⟨⟨⟨Z155,Z4011,Z155,Z155⟩,Z1028,Z2117,Z3318⟩,⟨⟨Z441,Z4114,Z441,Z441⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),(R u101 Z2316 101),Z3577⟩,⟨Z609,Z1569,Z2630,Z3780⟩,⟨Z865,Z1844,(R u56 Z2866 56),Z3928⟩⟩,⟨⟨⟨Z189,(R Z4049 u127 127),Z189,Z189⟩,Z1098,Z2191,Z3382⟩,⟨⟨Z484,(R Z4139 u127 127),Z484,Z484⟩,(R (R Z1393 u89 89) u123 123),Z2394,Z3615⟩,⟨Z702,(R Z1630 u64 64),(R u56 Z2666 56),Z3832⟩,⟨(R u90 Z907 90),(R u101 Z1890 101),(R u57 Z2923 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,(R u101 Z1938 101),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u71 Z332 71),(R Z4073 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R u124 Z2252 124),Z3446⟩,⟨Z541,Z1504,(R u57 Z2499 57),Z3689⟩,⟨Z764,Z1755,Z2753,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z993,(R u112 Z2055 112),(R Z3181 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4099 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,Z2276,Z3519⟩,⟨Z577,Z1555,Z2579,Z3724⟩,⟨(R u1 Z827 1),Z1821,(R (R Z2801 u120 120) u126 126),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z160,Z4034,Z160,Z160⟩,(R Z1046 u5 5),Z2140,Z3324⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,Z1349,Z2346,Z3582⟩,⟨Z635,Z1579,(R Z2645 u123 123),Z3786⟩,⟨Z880,Z1860,(R (R u56 Z2883 56) u64 64),(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z264,Z4053,Z264,Z264⟩,Z1117,Z2200,Z3388⟩,⟨⟨Z493,(R Z4146 u127 127),Z493,Z493⟩,Z1411,(R Z2406 u48 48),Z3620⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R u124 Z2682 124),Z3841⟩,⟨Z913,(R u101 Z1896 101),(R u57 Z2927 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z337 7),Z4079,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u56 Z1189 56),(R u112 Z2256 112),Z3469⟩,⟨Z551,Z1514,(R u121 Z2523 121),Z3696⟩,⟨Z775,Z1763,Z2762,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,(R u57 Z2074 57),Z3225⟩,⟨⟨Z410,Z4103,Z410,Z410⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3527⟩,⟨(R Z595 u92 92),Z1559,(R Z2591 u122 122),Z3752⟩,⟨(R u65 Z840 65),Z1829,(R u56 Z2808 56),Z3916⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,Z1056,Z2152,Z3332⟩,⟨⟨(R u90 Z472 90),(R Z4128 u126 126),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1364,(R Z2351 u48 48),Z3589⟩,⟨Z656,Z1609,Z2650,Z3792⟩,⟨(R u90 Z892 90),Z1867,(R u57 Z2915 57),Z3940⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,(R u7 Z1135 7),(R Z2217 u123 123),Z3408⟩,⟨⟨Z503,(R Z4160 u126 126),Z503,Z503⟩,Z1469,(R Z2434 u127 127),Z3651⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u124 Z2693 124),Z3868⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,(R u37 Z1909 37),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z305 7),(R Z4065 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),Z2223,Z3433⟩,⟨Z525,(R Z1494 u89 89),(R u128 (R u112 Z2477 112) 128),Z3658⟩,⟨(R u71 Z745 71),Z1726,Z2722,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,(R u112 Z2262 112),Z3505⟩,⟨Z567,(R u90 Z1531 90),Z2551,Z3713⟩,⟨(R u112 Z799 112),Z1791,(R u56 Z2768 56),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1022 u92 92),(R u121 Z2102 121),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4109,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),Z3572⟩,⟨Z602,Z1565,Z2616,Z3775⟩,⟨(R u65 Z856 65),Z1839,(R (R Z2856 u120 120) u127 127),Z3923⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,(R Z1075 u69 69),(R Z2167 u122 122),Z3372⟩,⟨⟨(R u90 Z480 90),Z4134,(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 Z2370 112),Z3610⟩,⟨Z679,Z1627,(R u56 Z2659 56),Z3828⟩,⟨(R u90 Z901 90),(R u37 Z1885 37),(R u57 Z2920 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u37 Z1915 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z322 71),(R Z4069 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),Z2238,Z3439⟩,⟨Z535,Z1500,(R u57 Z2490 57),Z3665⟩,⟨Z758,Z1734,(R u101 Z2745 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u56 Z2030 56),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1201 56),(R u112 Z2267 112),Z3512⟩,⟨Z571,(R (R Z1550 u96 96) u126 126),Z2565,Z3719⟩,⟨(R u1 Z814 1),Z1817,Z2786,Z3907⟩⟩,⟨⟨⟨Z157,Z4012,Z157,Z157⟩,Z1030,Z2126,Z3319⟩,⟨⟨Z444,Z4115,Z444,Z444⟩,Z1341,Z2329,Z3578⟩,⟨(R Z621 u5 5),Z1571,(R Z2641 u123 123),Z3782⟩,⟨Z868,Z1845,(R u56 Z2869 56),Z3929⟩⟩,⟨⟨⟨Z190,(R Z4050 u96 96),Z190,Z190⟩,Z1100,Z2193,Z3384⟩,⟨⟨(R u90 Z485 90),Z4141,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1399,Z2398,Z3616⟩,⟨Z703,(R Z1631 u64 64),(R u124 Z2675 124),Z3833⟩,⟨(R u90 Z908 90),(R u101 Z1891 101),(R u57 Z2924 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R u101 Z1939 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4074 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1183,Z2253,Z3452⟩,⟨Z545,Z1508,(R u57 Z2503 57),Z3690⟩,⟨Z769,Z1758,(R u56 Z2754 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3997 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,Z2064,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4100 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2278 37),Z3521⟩,⟨Z581,Z1556,Z2583,Z3733⟩,⟨(R u1 Z828 1),Z1822,(R (R Z2803 u120 120) u126 126),Z3912⟩⟩,⟨⟨⟨Z161,(R Z4035 u96 96),Z161,Z161⟩,(R Z1049 u5 5),Z2141,Z3325⟩,⟨⟨Z458,Z4121,Z458,Z458⟩,Z1355,Z2347,Z3583⟩,⟨(R Z647 u69 69),Z1590,(R Z2646 u123 123),Z3787⟩,⟨Z883,Z1863,(R (R u56 Z2884 56) u64 64),(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,Z1124,Z2205,Z3390⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,(R (R Z1418 u26 26) u60 60),(R Z2407 u48 48),Z3635⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u124 Z2687 124),Z3854⟩,⟨Z917,(R u101 Z1898 101),(R u57 Z2928 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z338 7),Z4080,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1191 56),(R u124 Z2257 124),Z3477⟩,⟨Z552,Z1515,(R u121 Z2525 121),Z3707⟩,⟨(R Z780 u48 48),Z1765,(R u56 Z2764 56),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1017 u92 92),(R u57 Z2076 57),Z3229⟩,⟨⟨(R u65 Z415 65),Z4104,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1251 57),(R u37 Z2294 37),Z3528⟩,⟨(R Z596 u92 92),Z1560,(R Z2592 u122 122),Z3754⟩,⟨(R u65 Z843 65),Z1830,(R u56 Z2810 56),Z3918⟩⟩,⟨⟨⟨Z181,Z4039,Z181,Z181⟩,Z1058,Z2158,Z3335⟩,⟨⟨Z473,(R Z4129 u126 126),Z473,Z473⟩,Z1365,(R u112 Z2356 112),Z3591⟩,⟨Z665,Z1611,Z2651,Z3801⟩,⟨Z894,Z1868,(R u57 Z2916 57),Z3941⟩⟩,⟨⟨⟨Z290,Z4059,Z290,Z290⟩,(R u7 Z1137 7),(R Z2219 u123 123),Z3422⟩,⟨⟨Z514,(R Z4161 u127 127),Z514,Z514⟩,Z1470,(R u128 (R u112 Z2464 112) 128),Z3652⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R Z2696 u120 120),Z3873⟩,⟨Z924,Z1905,(R u121 Z2942 121),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2206298 ok2206298)
