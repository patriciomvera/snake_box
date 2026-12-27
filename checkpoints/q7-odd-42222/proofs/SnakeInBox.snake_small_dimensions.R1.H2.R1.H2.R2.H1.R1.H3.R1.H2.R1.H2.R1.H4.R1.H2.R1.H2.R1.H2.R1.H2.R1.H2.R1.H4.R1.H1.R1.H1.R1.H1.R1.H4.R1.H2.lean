import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 48934106488855) (lf 3260687)) (node (node (lf 1433735) (lf 16913268860) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 140202833862815) (lf 3342661)) (node (lf 100615582834835) (lf 94905178124557991190806554) (lf 136904835915977) (lf 3506553)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 2040037) (lf 102265050841116))) (node (node (node (lf 2483200005) (lf 138550948364346) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 48934106505241) (lf 3277083)) (node (node (lf 14027071633) (lf 17047715964) (lf 14027071633) (lf 14027071633)) (lf 11879653521) (lf 6913024035) (lf 3244369)) (node (lf 10330573015638421438472) (lf 1423169371576303644) (lf 62129722712165) (lf 12080021511)) (node (lf 15100813457) (lf 99135754527527676485877768) (lf 13872528070710259417176) (lf 102265856147496))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 32438747488291) (lf 136904298930389) (lf 3457321)) (node (lf 46731190542357) (lf 1499191) (lf 108203214782563847118569510) (lf 3228003)) (node (lf 12550627475) (lf 105015911309487) (lf 15906668716) (lf 15301640199)) (node (lf 24741763391493) (lf 1486246156383649858) (lf 8658067549) (lf 11543273516))) (node (node (node (lf 95118293049477) (lf 126458065109076) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907620) (lf 15101305045) (lf 3522871)) (node (lf 99516339626117) (lf 12416639129) (lf 62129454243881) (lf 3244399)) (node (lf 4228128799) (lf 680003) (lf 111225898279995991999184944) (lf 10201096216)) (node (lf 95119098552453) (lf 5839167571) (lf 3260675) (lf 116560312827956)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550679928886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 103367511432038939215052822) (lf 3391763)) (node (node (lf 2214731785) (lf 136354743648356) (lf 2214731785) (lf 2214731785)) (lf 26941189365801) (lf 123710025212113) (lf 3375433)) (node (lf 118209782210711) (lf 104466155389082) (lf 136904835899561) (lf 3391869)) (node (lf 10805829785) (lf 126457260597382) (lf 2072789) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 66526426865689) (lf 3244321)) (node (lf 1543675923) (lf 3557187619) (lf 55531981545509) (lf 3473749)) (node (lf 7969822190145161576596) (lf 34638576148511) (lf 59930565189677) (lf 12482723847)) (node (lf 3422904355) (lf 128106595147913) (lf 1693423836756508760) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 17047289928) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664867) (lf 136904298930329) (lf 3326251)) (node (lf 46732801187861) (lf 11437512784544503578646) (lf 130857454854342) (lf 3424613)) (node (lf 88521223397517) (lf 140200551833759) (lf 62129856897071) (lf 16643981319)) (node (lf 55528088969221) (lf 7315497029) (lf 17114710238) (lf 117659287601196))) (node (node (node (lf 253969) (lf 17047388244) (lf 253969) (lf 253969)) (lf 4228259887) (lf 16980353181) (lf 3309885)) (node (lf 1237015) (lf 12416622761) (lf 66528037642341) (lf 3441009)) (node (lf 6375858207) (lf 55531042054213) (lf 111225898279994892218925104) (lf 117657945423896)) (node (lf 99517413499013) (lf 51132995625029) (lf 3350935) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 118761685827734) (lf 3227927)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (lf 62125695639569) (lf 1013431976714764448) (lf 3162443)) (node (lf 7896026205551422750854) (lf 8389091381) (lf 1117020815994978472) (lf 10200743943)) (node (lf 10805813401) (lf 40136939708425) (lf 1745077) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 119311441764505) (lf 3178789)) (node (lf 10403094675) (lf 3691405331) (lf 13134550210374361710628) (lf 3408215)) (node (lf 1269787) (lf 12819325103) (lf 68727060930637) (lf 647175)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 8389615723) (lf 126455112319016))) (node (node (node (lf 79791760605864921497911300) (lf 15301640271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266259726498) (lf 1810587) (lf 3391797)) (node (lf 117108257235091) (lf 104465954168982) (lf 130857387475110) (lf 3359079)) (node (lf 8117288054694580748428) (lf 104465954111648) (lf 16040902830) (lf 2080775)) (node (lf 88255274378863047984037892) (lf 778319) (lf 140203706269886) (lf 136350985551916))) (node (node (node (lf 385055) (lf 14362214486) (lf 385055) (lf 385055)) (lf 7449468967) (lf 1135030266232471708) (lf 3244351)) (node (lf 30238650343447) (lf 12416524441) (lf 66527500738601) (lf 3391859)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 974899) (lf 10201464856)) (node (lf 8412526037914533249156) (lf 51132995510293) (lf 3547567) (lf 17047126068)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 48934106603593) (lf 3473689)) (node (node (lf 10805715081) (lf 16912449648) (lf 10805715081) (lf 10805715081)) (lf 11879702697) (lf 6913040483) (lf 3293515)) (node (lf 48929945346057) (lf 3557138461) (lf 7449960491) (lf 11274616839)) (node (lf 15100813469) (lf 44535120437257) (lf 7986798679) (lf 17046929436))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 136903762043081) (lf 3309863)) (node (lf 46731190509587) (lf 3557072917) (lf 61029808136231) (lf 3162463)) (node (lf 10671595675) (lf 12819292319) (lf 68726792429613) (lf 14362001415)) (node (lf 29139809902627) (lf 647245) (lf 68727732019293) (lf 17047027752))) (node (node (node (lf 110512261243017) (lf 2080847) (lf 110512261243017) (lf 110512261243017)) (lf 97318390243469) (lf 68725718556749) (lf 3359031)) (node (lf 99516339658901) (lf 12416639157) (lf 57731273498697) (lf 3391851)) (node (lf 990879889489035404) (lf 104465954111648) (lf 70926084202545) (lf 94568200896536)) (node (lf 125905424130211) (lf 62127843385361) (lf 3195139) (lf 102266661453876))) (node (node (node (lf 1187975) (lf 15302656100) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 17114603743) (lf 3547567)) (node (lf 47832447049751) (lf 9150418326558640242840) (lf 62129453998121) (lf 3408249)) (node (lf 14966579351) (lf 125358554259588) (lf 811059) (lf 92369446043676)) (node (lf 30239321546787) (lf 12544200348022960848916) (lf 3326217) (lf 12214460470))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 103367511432038939215151174) (lf 3293455)) (node (node (lf 1433759) (lf 2080992) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 17114587351) (lf 3211591)) (node (lf 100615985504407) (lf 105015911211163) (lf 136904835915945) (lf 3539321)) (node (lf 1297054836638056464) (lf 98531217821735768159698950) (lf 2040021) (lf 10469531676))) (node (node (node (lf 4630814725) (lf 17047175226) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 66526426882073) (lf 3326235)) (node (lf 14027202705) (lf 797232803100295312) (lf 7181459491) (lf 3342673)) (node (lf 119309428007061) (lf 1423205655862673436) (lf 68727060930667) (lf 12080701492)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 1693423836756623464) (lf 11274838056))) (node (node (node (lf 1122313) (lf 13422690376) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 123709622493337) (lf 3522857)) (node (lf 29138736029701) (lf 34638307581975) (lf 131407277777095) (lf 3309923)) (node (lf 1286173) (lf 140200551866551) (lf 1957999) (lf 15301927012)) (node (lf 55528357437477) (lf 5436448837) (lf 8389501021) (lf 109962706092076))) (node (node (node (lf 85771571798148) (lf 14227996756) (lf 85771571798148) (lf 85771571798148)) (lf 1062946280693907596) (lf 16980386013) (lf 3359035)) (node (lf 117108525670533) (lf 16711622839) (lf 66527500755017) (lf 3285391)) (node (lf 6375612447) (lf 811075) (lf 111225344864161882050265136) (lf 109961363914776)) (node (lf 125905692598437) (lf 5704933395) (lf 3285391) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 17047142454) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 119311441649815) (lf 3490067)) (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 123710025212065) (lf 3408201)) (node (lf 6715326495144419672198) (lf 12550750362) (lf 128108474212521) (lf 3416479)) (node (lf 123705863954585) (lf 126458200121478) (lf 2072757) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 1835075) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 66526426767385) (lf 3277089)) (node (lf 1812127763) (lf 3557187603) (lf 59930162274341) (lf 3490133)) (node (lf 7969822186296669536392) (lf 1432179320012783646) (lf 68727060930661) (lf 12483354682)) (node (lf 87650737709102135901454371) (lf 119311039013061) (lf 16712016057) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 102816082665643) (lf 136903761928345) (lf 3211569)) (node (lf 46732801122309) (lf 11437512780695877238806) (lf 130857454854310) (lf 3457381)) (node (lf 88521223348365) (lf 9371806279240076607646) (lf 13503521126143398363182) (lf 16644104312)) (node (lf 55528894341157) (lf 7315628109) (lf 17114710206) (lf 15033794604))) (node (node (node (lf 385041) (lf 15034138710) (lf 385041) (lf 385041)) (lf 7449485359) (lf 139103322218709) (lf 3326269)) (node (lf 17044108140563) (lf 12416622745) (lf 62129454227529) (lf 3457393)) (node (lf 10805829787) (lf 46734143692805) (lf 1007735) (lf 15033630744)) (node (lf 125906229502117) (lf 51132995624981) (lf 3416479) (lf 12080513076)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 999917878962077846) (lf 3277079)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 11216124826914795126800) (lf 1013431976714698912) (lf 3195211)) (node (lf 1253401) (lf 3959791645) (lf 7449976939) (lf 10201653272)) (node (lf 123705863938201) (lf 44535120453641) (lf 8121147495) (lf 10469900316))) (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 101716168319113) (lf 123709622509769) (lf 3227941)) (node (lf 10403111059) (lf 3959840803) (lf 13134568226422339960868) (lf 3490135)) (node (lf 1270031589472165906) (lf 12819325087) (lf 68727060930605) (lf 1105999)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 8389615675) (lf 11275206696))) (node (node (node (lf 92919001391241) (lf 917583) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1826971) (lf 3473717)) (node (lf 99516339626131) (lf 101167352037526) (lf 1908841) (lf 3408231)) (node (lf 990879889489084564) (lf 12752191664) (lf 17047609518) (lf 2080903)) (node (lf 88255274414894044026257412) (lf 909391) (lf 70926889590897) (lf 138550008840236))) (node (node (node (lf 647199) (lf 136353804124246) (lf 647199) (lf 647199)) (lf 7449600047) (lf 1826911) (lf 3277119)) (node (lf 47832447000599) (lf 16711622825) (lf 57731139051561) (lf 3539315)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 1007715) (lf 136349643374616)) (node (lf 8412526040113556504708) (lf 12544200349672429731908) (lf 3178761) (lf 102266795671606)))) (node (node (node (node (lf 1409359877) (lf 126456320278586) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 66526426882133) (lf 3490073)) (node (node (lf 11879456905) (lf 2080880) (lf 11879456905) (lf 11879456905)) (lf 11879686313) (lf 7181475939) (lf 3342667)) (node (lf 10330573015638421454868) (lf 8389042221) (lf 7181459499) (lf 11275395112)) (node (lf 10805780625) (lf 99135754527527676485877828) (lf 7986798647) (lf 94569274638376))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 119311441666201) (lf 3326247)) (node (lf 46732801122323) (lf 1387137825643986964) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 102814874558611) (lf 17114325175) (lf 110016824881924623630434348) (lf 14362402902)) (node (lf 55528088969251) (lf 876621) (lf 8389615725) (lf 98967589650476))) (node (node (node (lf 7379454313395251101828) (lf 117661971955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130304007577741) (lf 51132995575837) (lf 3408183)) (node (lf 117108525703317) (lf 101717107974313) (lf 57731273498665) (lf 3457387)) (node (lf 1302559) (lf 12349472928) (lf 70926084186161) (lf 98966247473176)) (node (lf 99517413499043) (lf 12396576851988690042896) (lf 3219847) (lf 12080144436))) (node (node (node (lf 1302673) (lf 15436873830) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 15101321375) (lf 3178821)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 66527500509225) (lf 3424633)) (node (lf 14966841503) (lf 1630279) (lf 679987) (lf 94568469331996)) (node (lf 56627600613411) (lf 12544200349672429617172) (lf 3162383) (lf 116560447045686))))) (node (node (node (node (node (lf 286727) (lf 12214730806) (lf 286727) (lf 286727)) (lf 88859811084653856798556166) (lf 103367511432038939215151126) (lf 3326223)) (node (node (lf 95668115996806) (lf 126459138850916) (lf 95668115996806) (lf 95668115996806)) (lf 16040583343) (lf 17114587295) (lf 3227975)) (node (lf 118208171548823) (lf 12752216234) (lf 128108608430249) (lf 3187075)) (node (lf 10805829789) (lf 127008023060679) (lf 2039989) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 647235) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 66526426865737) (lf 3178785)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 6789122479188201341064) (lf 1564735) (lf 62129722712109) (lf 12214255623)) (node (lf 2617548835) (lf 128107132035271) (lf 1693423836756623448) (lf 109962437656616))) (node (node (node (lf 22541666164741) (lf 136352864600136) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 136904298930377) (lf 3244331)) (node (lf 46730922074117) (lf 11437260579116744491030) (lf 131407277777063) (lf 3375461)) (node (lf 2214830101) (lf 140200551866543) (lf 62129856929895) (lf 917511)) (node (lf 29139809902597) (lf 6241787981) (lf 14020102025499227553884) (lf 11543371820))) (node (node (node (lf 94567664820356) (lf 136353669906516) (lf 94567664820356) (lf 94567664820356)) (lf 1062946280693858444) (lf 15101304989) (lf 3244349)) (node (lf 7822230218758660702340) (lf 136901614297257) (lf 66527500754985) (lf 3309935)) (node (lf 2080595991) (lf 1613893) (lf 111225898279995991998988336) (lf 10201194520)) (node (lf 99517145063557) (lf 5839151123) (lf 3293443) (lf 15033860148)))) (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 122060287959238) (lf 3522835)) (node (node (lf 5435957257) (lf 17047519332) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 123709890961617) (lf 3457353)) (node (lf 7895918115861830975622) (lf 3959857197) (lf 136904835670185) (lf 3441021)) (node (lf 15100813471) (lf 1646665) (lf 1876181) (lf 15033663516))) (node (node (node (lf 13221601413) (lf 15301640259) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 123709622509781) (lf 3359011)) (node (lf 82814444134824463330082835) (lf 3959873587) (lf 13134568226422340206660) (lf 3539285)) (node (lf 7969822190145161576584) (lf 1432179319744348190) (lf 62129722662989) (lf 1105987)) (node (lf 11208532131) (lf 114912455598217) (lf 16711884985) (lf 15033761832))) (node (node (node (lf 40134926082057) (lf 14362001487) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 9150562459341049888920) (lf 3309873)) (node (lf 86321931657363) (lf 11437512784544503480342) (lf 127558852591782) (lf 3506533)) (node (lf 121506572181645) (lf 12819308721) (lf 13503516619794991923246) (lf 16912449543)) (node (lf 55528894275589) (lf 663631) (lf 17114579134) (lf 125355869110316))) (node (node (node (lf 647185) (lf 125358687682646) (lf 647185) (lf 647185)) (lf 4228243499) (lf 123709890928797) (lf 3162431)) (node (lf 30238247673875) (lf 16711622837) (lf 62129454227497) (lf 3482023)) (node (lf 10805829783) (lf 55531042086981) (lf 974947) (lf 125354526933016)) (node (lf 125905692565637) (lf 46734814781461) (lf 3482023) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 122060220711062) (lf 3375385)) (node (node (lf 11879456909) (lf 17047535718) (lf 11879456909) (lf 11879456909)) (lf 97318524526761) (lf 1013431976446263456) (lf 3244363)) (node (lf 13745439023113) (lf 8389091373) (lf 7315742819) (lf 10469212167)) (node (lf 10805813393) (lf 48933166964745) (lf 8121147479) (lf 136349911810076))) (node (node (node (lf 188423) (lf 2080835) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 136904298930391) (lf 3309861)) (node (lf 1220629) (lf 3959840787) (lf 1062977070777794724) (lf 3539287)) (node (lf 87421711769747) (lf 17114325179) (lf 62129722466349) (lf 14227767303)) (node (lf 1351717) (lf 8560262142083443769480) (lf 8255266875) (lf 136350717116456))) (node (node (node (lf 110511187435657) (lf 16643981391) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 14899970202) (lf 3506485)) (node (lf 117108525670547) (lf 855785096552431766) (lf 62129454243941) (lf 3457383)) (node (lf 990879889489084556) (lf 12752191648) (lf 62129856946257) (lf 85772107743256)) (node (lf 95119098552483) (lf 1712209) (lf 3162371) (lf 17047060524))) (node (node (node (lf 647215) (lf 138552827412566) (lf 647215) (lf 647215)) (lf 11879702699) (lf 192420910841886) (lf 3309887)) (node (lf 30238650327059) (lf 16711622809) (lf 66528037642313) (lf 3252619)) (node (lf 12819095707) (lf 97926681115943859833552900) (lf 1007699) (lf 138548666662936)) (node (lf 1368103) (lf 12544200349672429731860) (lf 3211529) (lf 12214362166)))) (node (node (node (node (lf 2483101701) (lf 12483166266) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 48934106603545) (lf 3522841)) (node (node (lf 14026940553) (lf 138555109113976) (lf 14026940553) (lf 14026940553)) (lf 97318390276241) (lf 6778806307) (lf 3178833)) (node (lf 10330573011789929414664) (lf 8389042205) (lf 109412288176133265261609002) (lf 11543085063)) (node (lf 123705863905425) (lf 99135164195684672269221896) (lf 7986667575) (lf 98967321215016))) (node (node (node (lf 1237127) (lf 15034024008) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 136903762043033) (lf 3375401)) (node (lf 15944596496389) (lf 101716973625493) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 10537361555) (lf 17114325167) (lf 139104127590573) (lf 1835015)) (node (lf 55528894275619) (lf 876623) (lf 8389615709) (lf 100067101294636))) (node (node (node (lf 7379454317793297612932) (lf 15034122324) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 130303739076749) (lf 68725718556701) (lf 3473719)) (node (lf 99516071190661) (lf 101717107974297) (lf 66528037642343) (lf 3195245)) (node (lf 2214846491) (lf 565315) (lf 62129722499121) (lf 100065759117336)) (node (lf 125905692565667) (lf 123709085524113) (lf 3227907) (lf 109963242962996))) (node (node (node (lf 1433745) (lf 1835120) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 140202833862871) (lf 3195205)) (node (lf 84023517546408279781031942) (lf 3959840811) (lf 128108608659657) (lf 3449251)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 13651140118577370775602) (lf 98966515908636)) (node (lf 30239724216359) (lf 990910679573102740) (lf 3211535) (lf 117659958689846))))) (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 103367511405016791359471638) (lf 3358995)) (node (node (lf 1187857) (lf 15301738596) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 140202699579551) (lf 3342663)) (node (lf 118209782161559) (lf 12752216218) (lf 136904835899593) (lf 3219847)) (node (lf 123705863954589) (lf 117661167575174) (lf 2072805) (lf 10469629980))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 48933972287513) (lf 3211553)) (node (lf 1204243) (lf 3959857203) (lf 1876069) (lf 3391829)) (node (lf 7969714099905612644488) (lf 34638576148527) (lf 68726792478821) (lf 12214919222)) (node (lf 6644080675) (lf 119310502125705) (lf 1693419988264484952) (lf 11274936360))) (node (node (node (lf 40134925950981) (lf 138551887888456) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318609451) (lf 123709622395033) (lf 3309867)) (node (lf 46732801155093) (lf 11437512784544503578662) (lf 128108608413863) (lf 3391845)) (node (lf 6241394717) (lf 140200551833775) (lf 62129856929839) (lf 1106032)) (node (lf 55528894308389) (lf 6241755205) (lf 16980476124) (lf 116559775957036))) (node (node (node (lf 139271) (lf 138552693194836) (lf 139271) (lf 139271)) (lf 3288719399) (lf 14832803997) (lf 3277117)) (node (lf 7822230220957683957892) (lf 136901614297241) (lf 57731273269289) (lf 3342703)) (node (lf 4228112407) (lf 46734412161093) (lf 111225898279995991730552880) (lf 116558433779736)) (node (lf 125906229469349) (lf 1744981) (lf 3326211) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 122060287959190) (lf 3211543)) (node (node (lf 3288604689) (lf 15435956326) (lf 3288604689) (lf 3288604689)) (lf 62125695672361) (lf 1013431976714764496) (lf 3490121)) (node (lf 7896026202252887867526) (lf 3959857181) (lf 1049465172316979368) (lf 3383707)) (node (lf 88521223381137) (lf 57729259987013) (lf 1876149) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 917571) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 119311441764553) (lf 3391779)) (node (lf 10134659219) (lf 3691405347) (lf 13134568226422340206628) (lf 3359063)) (node (lf 7969822190145161560200) (lf 12819325111) (lf 62129722662957) (lf 13422878792)) (node (lf 11476967587) (lf 128107668971721) (lf 136904768684216) (lf 125355600674856))) (node (node (node (lf 79791760533807327459983364) (lf 1835087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95669055742114) (lf 1827037) (lf 3375413)) (node (lf 99516071190675) (lf 104465954168998) (lf 1071984270166769830) (lf 3539301)) (node (lf 720662262378037388) (lf 12819308705) (lf 140203773452463) (lf 16912539772)) (node (lf 88253503491431971867082756) (lf 647239) (lf 140203706269886) (lf 11543642156))) (node (node (node (lf 253959) (lf 126458199326806) (lf 253959) (lf 253959)) (lf 4228243495) (lf 139103322218653) (lf 3211583)) (node (lf 47830433718291) (lf 101716973658265) (lf 66527500738633) (lf 3359091)) (node (lf 12819112095) (lf 55531042021381) (lf 974931) (lf 126454038577176)) (node (lf 8412490009117514285188) (lf 48933972254741) (lf 3514795) (lf 138550545711156)))) (node (node (node (node (lf 89070240841860) (lf 15033909306) (lf 89070240841860) (lf 89070240841860)) (lf 6715398561535624495238) (lf 1777753) (lf 3408153)) (node (node (lf 14026940557) (lf 16643981424) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 1013430876934635680) (lf 3260747)) (node (lf 48929945346069) (lf 8389091357) (lf 7449960547) (lf 10470088732)) (node (lf 123705863938193) (lf 57729796874309) (lf 8121147447) (lf 138548935098396))) (node (node (node (lf 319495) (lf 13422420040) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 123709622509721) (lf 3162407)) (node (lf 46730922074131) (lf 1482805) (lf 1892455) (lf 3277149)) (node (lf 102815008792731) (lf 12819292335) (lf 68726792429645) (lf 14228185172)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 110512261177481) (lf 16912449615) (lf 110512261177481) (lf 110512261177481)) (lf 97318390292621) (lf 1810525) (lf 3522869)) (node (lf 86321931657349) (lf 104465886920854) (lf 66527500755045) (lf 3539303)) (node (lf 990878240020267148) (lf 12752126112) (lf 62129856946225) (lf 92369177608216)) (node (lf 99517145063587) (lf 62127843418185) (lf 3187075) (lf 100067638165556))) (node (node (node (lf 9961593105864873607174) (lf 17047404630) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 15101321431) (lf 3350935)) (node (lf 47832446984211) (lf 136901614182553) (lf 66528037642281) (lf 3375481)) (node (lf 12819095703) (lf 125357748953220) (lf 811091) (lf 17046896664)) (node (lf 25841275035683) (lf 12544182333624451366932) (lf 3227913) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 136351925076026) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 66526426882121) (lf 3195163)) (node (node (lf 11879587985) (lf 17047683192) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 7181492323) (lf 3211601)) (node (lf 10330573015638421454856) (lf 8388976669) (lf 1941613) (lf 11543830572)) (node (lf 15100813465) (lf 99135754527523827993837576) (lf 2039929) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 123709622493385) (lf 3408169)) (node (lf 29139004497941) (lf 101167217803412) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 12550643867) (lf 17114325151) (lf 16913375460) (lf 1835143)) (node (lf 29140078370853) (lf 876611) (lf 8658067565) (lf 102266124582956))) (node (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 792728653582860428) (lf 1567320846287601692) (lf 3506487)) (node (lf 117110136316053) (lf 12416639145) (lf 62129454243913) (lf 3211631)) (node (lf 2214846487) (lf 581699) (lf 111225898279995991999184976) (lf 102264782405656)) (node (lf 99517413531813) (lf 14027391120) (lf 3252619) (lf 12080242740))) (node (node (node (lf 1302663) (lf 16644833400) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 123710025162911) (lf 3227973)) (node (lf 87421443301523) (lf 8254873643) (lf 128108608659625) (lf 3473785)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 2072825) (lf 100066027552796)) (node (lf 56628540153895) (lf 1761367) (lf 3244303) (lf 15033876534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228e202857b0591 0x229610185490979 0xfca453c1af049d 0x203c40c881306d2) (w 0x22ae0cc83569153 0x61e0cb81870109 0x19420cbc30304c5 0x22be37c88ad8e16)) (q (w 0x1c24458c70b0df1 0x22d607c82c89167 0xf042ee86f50d29 0x1c2c35348b78012) (w 0x22ee37686ca9173 0x22fe25788bd8ca6 0x177e00485df0bb9 0x1dc2ec87070bf9))) (q (q (w 0x540f748c18012 0x1c3c32c41ef801a 0x231638786d09187 0xba41a948c78d8a) (w 0x232e46186f69193 0x942384c70b0e11 0x6be1328263035e 0xfda131c5ef0d55)) (q (w 0x17c438145ef86ca 0x212466c6570b4e 0x212467c18d0342 0x6c410d48d1832a) (w 0x6240cd80848437 0x1dc2f4860491a7 0xb2a46ac6870c0b 0x235e2cd84bd0af2)))) (q (q (q (w 0x1442fd87050be5 0x1bbc2be45f380ee 0x23660ce80848ddf 0x20ea46dc1b5047d) (w 0x98c32a48dd8836 0x2386385861691bf 0x20ea471c5f10cad 0x7fc25e48e58846)) (q (w 0x5cc059810a91cf 0x23ae46286f691d3 0x1bea476c4ff0995 0x17c433048ef8dfa) (w 0xb4c0bb810c8cc3 0x1c1c34948f1859e 0x23ce03b83c10bfa 0x23d632c870f0c29))) (q (q (w 0x219a47bc8c30c79 0x4b247cc58b0b22 0x5a47dc447033e 0x1bf436448fd8e56) (w 0x23fe39b80848d93 0xfdc480c8b90df1 0x241614d87ce9207 0x171a30fc7070c3d)) (q (w 0xf841fb490788ae 0x49a485c41b1213 0xde41d9490d833e 0x243e19a85cc86f3) (w 0x1b1a488c335060d 0xa6404249138e16 0x22c645886c6922b 0x21248bc5ed0ca5))))) (q (q (q (q (w 0x246e13c891982de 0x2476106833705a9 0x247e36586ed0d51 0x172a199c3330109) (w 0x112409649218676 0x135c2584923833e 0xa9415d49258932 0x24a647182ba924f)) (q (w 0x1042463c8c7097d 0x17b437f492b870a 0x1b2e36585a3125b 0x249a497c1710b99) (w 0x165c2d188af915e 0x24ce13e80849263 0x98249ac4790921 0x237c1fb4937849a))) (q (q (w 0x112c28685ae9273 0x24f619782d09277 0x24fe11e81ad047d 0x250619e833f0109) (w 0xbdc49d494386aa 0x92c1a283049277 0x162c44e4345810a 0xc2c0b78932928b)) (q (w 0xcc41824933860e 0xcc419949478496 0xf042f4869a8667 0x25260c981268bd3) (w 0x12424a5c24d0615 0x75411a494d88fa 0x253e23e85cc846b 0xc024a8c5d310f9)))) (q (q (q (w 0x4dc0be451b8a36 0x254e24085cc82fb 0xf021a0c3410609 0x5ec22a49558d26) (w 0xd06125834082f7 0xc12243c4870109 0x111c4a44957849a 0x256e0cf835a92b3)) (q (w 0x222211ac29b0469 0x10124aec7ed038e 0x9fc182495f87c2 0x17624b0c553050a) (w 0x126425749638e0e 0x259e083892a92cb 0x175e2eb86910781 0x1a4604f827b0109))) (q (q (w 0x1e124b4c3850819 0x17324b5c789084a 0x25be23e896d8676 0x16542cb878b0efe) (w 0x11ac4b549718f32 0x68424a849107ba 0x1734142833f010a 0x1e4c2e987970b92)) (q (w 0x1e3420b871708fa 0x25ce23c878c92d7 0x1e4a4bac19f0921 0x11ac3cb89778ba6) (w 0x1d543c4897312ea 0x1e2c211841b0f1a 0x169c20b85a312d6 0x25ae3c689710f32)))))) (q (q (q (q (q (w 0x1e4a4b8c2110999 0x2124b9c79109ba 0x16343c749758206 0x106c3c4879309d2) (w 0x21423f840c92f3 0x1d5402c83b507ba 0x83c2c687890852 0x13dc3c78779099a)) (q (w 0x105c269871709d2 0x11dc206497b870a 0x1e2c4bd879292fb 0x25e63c6897312f2) (w 0x16942e985870f2d 0x8443bf859712f7 0x13dc3c78779099a 0x25ac269879309d2))) (q (q (w 0x25ac4b9896b12f2 0x1e2c2ca897a92e7 0x13743c78791070a 0x25e44b9879309d2) (w 0x414207497392d6 0x1e1427a8792820b 0x5a4b5c96b12e6 0x2120eec1ed03ba)) (q (w 0x5c60b88973813e 0x25e630086e30ce5 0x1aba4bdc32f060d 0x139c115497f8e1e) (w 0x7fc113498183fe 0xdc165498389b6 0xcfc4684985806a 0xb1a468c35306b6)))) (q (q (q (w 0x13324c3c59b03fe 0x16a227ec38509fa 0x41c16949898856 0x62e0c588d89317) (w 0x1c0430dc6bf0c35 0x26362d4811b11b3 0x10ac4c488d90239 0xc9c1634989809a)) (q (w 0x17f403b898f83fa 0x165c00485d90bb6 0x176e15680ed01e2 0x178e1e085e30d2d) (w 0xb3a34bc1c1045d 0x138c2d342098412 0x264e2c984251323 0x22524cac0c707ed))) (q (q (w 0x6440ac49978b26 0x266e02681209333 0xd941fd499d884e 0x268608382d0933f) (w 0xfda4d1c3691211 0x12ba4d2c4b10aee 0x8ba4d3c4990a5e 0x13ac25949a98086)) (q (w 0x41c20849ab86d2 0x26be24c84ac935b 0x1a9a4d8c9130c7d 0x1b1c4d248e191c2) (w 0x1a541e049b38d4e 0x26de2cb880a936b 0x15bc258891f07ed 0x17ac37c85a70ada))))) (q (q (q (q (w 0xdec26645eb9366 0x23dc11649b383ea 0x169c48083f491ef 0x176a4dcc59507c2) (w 0x26ee090811b0092 0x169a4dec211059d 0x1c142fd49bf9196 0x19024e0c0770d3a)) (q (w 0x24b432045ed8bda 0x17f62fe8076925b 0x2122f8c5f10c39 0x12fa4e1c29f052e) (w 0x167416449c586fa 0x7d411649c781e6 0x190648b86409393 0x245e15d857b07e9))) (q (q (w 0x26ba328c6510d4e 0x71c49349af86d2 0x3c407688c09397 0x273e2ba83f4939b) (w 0x16ba4e8c38512f9 0x128445b49d3888a 0x151445b49d5893e 0x275425f84bb0402)) (q (w 0xeca4eac4df06d6 0x247c25643b380b2 0x10641b483f713af 0x33400b49d987c2) (w 0x31c09049db81ae 0xb44140891893bb 0xa94165491985a6 0x260c4d884ae93bf)))) (q (q (q (w 0xf024f0c49909b6 0xba415f469b8d36 0x237e46f83f493c7 0xd4a4f2c8c50c79) (w 0x167440549e78536 0x166c40549e990ee 0xb7c48e49eb912a 0x240648083f2923b)) (q (w 0x4722fbc6f50bed 0xdec20349ed81da 0x165427485a093df 0x19fe37a867e93e3) (w 0x175638285d50011 0x27ce02f818f02b1 0x17aa4fac0570479 0xda427a89f7884a))) (q (q (w 0x27ee395808493f3 0x168a4fec44f0b99 0x132a4ffc5d309ee 0x221a500c20f0a9e) (w 0x101a501c5390a66 0x25fc37b4a0587c2 0xf744a085cc940f 0x282e1ee84949413)) (q (w 0x1cba48ac2a11229 0x1de2506c71b09f6 0x6fc3d74a0f88ca 0x282424a4a118396) (w 0xcdc0424a1388fa 0x113c2064a158672 0x28660bb8084942f 0x11c250dc02f01cd))))))) (q (q (q (q (q (q (w 0xfd250ec191033e 0xfb42584a1f87c2 0x19041134a218aee 0x24042d246418576) (w 0x2822480c3e10836 0x284a504c7470912 0x10a44388771143a 0x1d1c1f384170836)) (q (w 0x66418e87929447 0x21f444d84331426 0xed2512c5d30e8e 0x101c08e837b0086) (w 0x1c3c38586af0c2e 0xfd426986a50d4e 0x165c06380f31372 0x1541a24a2787c2))) (q (q (w 0xc441bd881d076a 0x1a9438786af0806 0x165c4dc83f509a6 0x289c3b883e10e8e) (w 0xed614b8356868b 0x292514c941010a 0x28a402a805f053e 0x12041a280c90f26)) (q (w 0x1dc450e849508e6 0x288c3a38457144e 0x2894438889b10fa 0xd162db83e70ba6) (w 0x7411080890be5 0x47415d826f02d2 0x271c165895f0236 0x196435786170caa)))) (q (q (q (w 0x1aac387870b0d7e 0x3cc1fa86a50d4e 0xd142238771018e 0x115c512887107c2) (w 0x214c1528597071a 0x226c43e8a230e8a 0x21f450485b70ba6 0xd6a1a2c5d31136)) (q (w 0x10cc509461785e2 0xc6c1a287ce8d57 0xd162e988050ba6 0xec38b89590e25) (w 0x11943c046af807a 0x284e19a83569413 0x288e2ca85970ff9 0x21aa512c451060d))) (q (q (w 0xa944c34a278836 0x28b60e387cc9457 0x1712517c4290ed5 0x6d42ba82650a3e) (w 0x2d40a6865107ea 0x1bec37e870d08ae 0x53637c870b0d4e 0x28c61888a25102d)) (q (w 0x8d412f85050435 0x86e17881d5127e 0x21ea0a6c14d0b49 0x21e44c381b109fa) (w 0x6d40e3865904be 0x13dc37b89310e1e 0x1eb443e82a513fe 0x11c40a68a270ffe))))) (q (q (q (q (w 0x6c605a85b707ce 0x288c401843b12d1 0x86c0d885970b26 0x53c06680d7002e) (w 0x15402f8451089e 0x287403c807d053e 0x6c62db83e708e2 0xccc10dc311102d)) (q (w 0xc940d882358e7e 0x287414f83568363 0x24fe0d885b707ce 0x1da300c6e30c01) (w 0xa444b4c32b12f2 0x28741ab49798516 0x16dc1f381b11467 0x276c0a74a35868a))) (q (q (w 0x4dc184824d04ae 0x11c439f80850436 0x1ffa4edc5b707ce 0xa5c4ed4a378b2e) (w 0xd140d8893f146a 0x1f2c2db83e7143a 0x11440a741b18636 0x65414f805f029a)) (q (w 0x5362db83e708e2 0x8d65188a2f046a 0x11c614d82f906a9 0x6c43e58a370469) (w 0x12520d8c31b068a 0x111c50e83dd089e 0x24fe1888822846b 0x49a4edc9410666)))) (q (q (q (w 0xf4005803b01ce 0x8d423289db0022 0x16dc1f38a1d056e 0xc743cc40e7888e) (w 0x16dc1f38a32846b 0xc74188878093b7 0x39e07389da9463 0x23ee01e803b11f5)) (q (w 0x23ec19983111411 0x150c2b348fb869a 0x254c11a49db87aa 0xc7438b88fb010a) (w 0x1194073829f052e 0x26dc39386aa81cf 0x1dea355c5971446 0x39c23288fb863a))) (q (q (w 0x28ce28584b481cf 0x28d603e807b0695 0x1e3a51cc2f906b5 0x171428f852b1466) (w 0xfec0da857506ca 0x1c34353865107ea 0x1e4c37e870b018e 0xc7437d86f90eaa)) (q (w 0xcd44a74a338b4a 0x10a418e87549477 0x148c29885e8947b 0xf8c00485c50bce) (w 0xfd40e281b90aea 0x31c38686a70ca2 0x1e1c3bc86fd0e16 0x1d543c987150f06)))))) (q (q (q (q (q (w 0xc7451986fb0df2 0x115c2328a3d0b4a 0xc740cc877e8bd3 0x39c2f485970d56) (w 0x39e18d83450362 0x6c62fd87050c49 0x20f20a6c14d0665 0x5345124345884a)) (q (w 0x53607383450e7e 0x205a0d8c1b100ed 0x254451b8311029a 0x28a20a6c31b0f96) (w 0x1aae19a85e992a6 0x7140dc83e3116d 0x2546353865107ea 0xcd41ab829f0d55))) (q (q (w 0xf9c50e84650f32 0x1c5a4a9c31d0b6e 0x282418e895308ca 0x254e188831d029a) (w 0x1194504c31d0efd 0xb1c0af832a943b 0xe4410089dd023a 0x19bc45289d50012)) (q (w 0x1bd438387910bba 0x283c34a869309fe 0x165c29189510782 0x1e1c3c18715054a) (w 0xfd41f185770046 0x147c25a84d306ce 0xfec1b283690f1e 0x31c32881b50d4e)))) (q (q (q (w 0x15d42e2879308ae 0x1c3430e86a707ea 0x1c2c06386590da2 0x1e1438786fd0cf2) (w 0x1bec38186f90eaa 0x28f42d2831d0dee 0x53423283110b2e 0x287422b895301ce)) (q (w 0xcd444d40e7829a 0xd5c24585cc86cf 0x1aaa245c89b066a 0xa7c3a3889b119e) (w 0x1194518848b052e 0x39e0a680e70ba6 0x532245c4ef0b4d 0xc6c07388fb08ca))) (q (q (w 0x15bc46f82ba81cf 0x1c2c37c85a50ae2 0xcbc512414d8ca2 0x18760e388868bbb) (w 0x86a0a6c0c70299 0x17122eec0e70bba 0x11942ee46519166 0x1966170835a8bbb)) (q (w 0x1a4e19d87531429 0x2d415c89a9025d 0x1a9e14185508d2b 0x226a355c47d0ba1) (w 0xcec49f46d18ba6 0xfc16b46fb865e 0x1bec51246fd807a 0x10a40a646fb9462))))) (q (q (q (q (w 0x42608482d0829b 0x1e4620d84290ed1 0x39e07385dd0df5 0x54a2eec5d30f9d) (w 0xc0c12f46fb827e 0x6d449348b382aa 0x17c4f988b3016a 0x1bbe38786ee91bf)) (q (w 0x169a47dc13b060d 0x15e415d495189f6 0x4ec0724953895e 0x22cc0ac8155005e) (w 0x4fc18349a980be 0x246e04f891a93ab 0x24c40ee84e90f5d 0x27760da879f0f66))) (q (q (w 0x77427b84af1001 0x237c15d88050af2 0x19e438586570d8e 0x22cc0da87030df2) (w 0x774443465780be 0x195c4ff85a309e2 0x185c02f88b313ba 0x2d406681970a3e)) (q (w 0x26dc02f89f302aa 0x198a0cbc3350666 0x48c24841dd8e1e 0x554229821b06b6) (w 0x86e0cb805f13e6 0x195e37f88bb0965 0x86c4a08197127d 0x11cc2e8419781ce)))) (q (q (q (w 0x13c427b88868437 0x1b1e0ff822a8cc7 0x65e32c819706ad 0x97a32cc9a90665) (w 0x19641ab48b384a2 0x65c07383e7056e 0x3c0f088b28cb3 0x5540ac80b101ca)) (q (w 0x250419e805f11bf 0x24fe1f382b7127e 0xd5a2ecc5d90011 0x19640cb80e7127e) (w 0x65c2cf82b71472 0x3c01788b2927f 0x5540ac80b101ca 0xd5c19b8a1500be))) (q (q (w 0x39c1f382b70cb2 0x8d20cbc93f032e 0x183a11ac1971426 0x1da32cc00912c6) (w 0x24fe30986018c02 0x10121d9c3850765 0xd624b1c3e101e6 0x126425e49a98676)) (q (w 0x283e1ee808493bb 0x65e0cb82351461 0x8d62e789db0925 0x23a24edc9410902) (w 0xec02e48e9807a 0x43e01e810e80bb 0x85a50eca2710b9 0xfc10c4217807e)))))))) (q (q (q (q (q (q (q (w 0x42e01e810a8433 0x432088c03d0221 0xec02d410d807a 0x3ee01a80fa80b7) (w 0xf6a07ec03501f9 0xe41bf43db879a 0xe0601c838086ff 0x13a1c1c0390705)) (q (w 0xcc028404f8066 0xdc61ae837080a3 0x11d21bac35d06e9 0xf4c2a6447587a2) (w 0xdce1ae83728a9b 0x812252c3630949 0xdc1034205806e 0x152e1e9854a840f))) (q (q (w 0x2592491c2f51245 0x166c4524a2589ae 0x258e20e8962914b 0x26e22f9c0330be5) (w 0x31c4fc49b98836 0x273601a89cc93f3 0x222f3c5e70011 0x179400445e18bc2)) (q (w 0x17962ff80768013 0x1da2fdc5fb00ed 0x182405640778c06 0x180e30580ac8bff) (w 0x2b2303c6070159 0x18bc0d540ad8c1a 0x6ae31681aa8c13 0x12921e0c6990781)))) (q (q (q (w 0x1b0c252460b8d82 0x183636c851c894b 0x15f228ec6db0a39 0x1bcc2be462d8de2) (w 0x181e38786068afb 0x1a320d5c70f0355 0x1bb436a462f8dda 0x1a6637686ea8d1b)) (q (w 0x1a3a28ec6ed0a39 0x1afc359468f8d7e 0x180e35f86028d67 0x18222ffc70b0bfd) (w 0x1c2c30646098e16 0x18b6385862c8c1b 0x2b2321c6790c85 0x1c1435c40ad8cf2))) (q (q (w 0x18de38286368cf3 0x17ea336c7050cd9 0x1c1c33e45fb8e0a 0x1ae638386dc8cfb) (w 0x25522ecc7070bb1 0x1bd434246bf8e0e 0x184637a86108d0b 0x182a319c6f50c65)) (q (w 0x1b8c2f0460b8dea 0x2635e80088bc3 0xf0203bc6bd00ed 0x19dc2fc43c18d7a) (w 0x188e33b86228bf3 0x192231dc6770c75 0x19dc33546498cee 0x179e33b85e68cd7))))) (q (q (q (q (w 0xe021bfc35f06fd 0xd7c1c1438186be 0xdfe1e7837e8707 0xe0a1c0c3cf0701) (w 0x10400b4383879e 0x1af639780168cef 0x5a360c71f002d 0x1d4c00b46c38e36)) (q (w 0x1b663a180168dab 0x5a36dc717002d 0x1cdc00b46dd8e76 0x1bae39180168dc7) (w 0x5a376c713002d 0x1cfc00b46f18e9e 0x1bd63a380168de7 0x2622382c59d12c5))) (q (q (w 0xd42ed470789f6 0x26d429b81d08bb7 0x7462ea85df0c62 0xb1a0a0c141002d) (w 0xa94164470b854a 0x1de40e3878e8e1f 0x1c7e228830a8e2f 0xccc04281370611)) (q (w 0x1ebc29587b292ab 0x262624e86ee92c7 0x2552513c49b0ddd 0x1b524aac297053e) (w 0x177a519c9970426 0x25ea154c2a90556 0x10ac3b442ab827e 0x23943b14a37883e)))) (q (q (q (w 0x10ac42448e5946e 0x22b432d4a378eee 0x1bb421186dc947b 0x290629f8264947f) (w 0xd444e1810305a1 0x97a521c32f05c2 0x2cc0884a4580be 0x13c43d64a4782e6)) (q (w 0x70c1174a4990f2 0x293603d82a29497 0xe0a4d3c1c3134d 0x8aa46ac3cf11aa) (w 0x15a2527c1f9036e 0x1acc2034a51851e 0x15fc4104a538cbe 0x295e1b583fa94ab))) (q (q (w 0x29662bf85850fdd 0x173252dc1f91399 0x271c382832508e6 0x296e0fe8a5a94bb) (w 0x297e00486470489 0x1862530c36b0745 0x14bc4d546198c5e 0x2996382881494c7)) (q (w 0x2532533c3e307e9 0x253c3e54a69886a 0x11cc3828a6b8f92 0x3b43034a6d8b9a) (w 0x114115460787c6 0x13427c822e94df 0x914099830094e3 0x28f651e82ba94e7)))))) (q (q (q (q (q (w 0x250a0bdc17502f5 0xbe453ac35b053e 0x1fb253bc74b0b16 0x29dc3e8858b061a) (w 0x161c4444a778582 0x15fc53b889e94f3 0x29dc52a881e94ef 0x13cc1b489a494ab)) (q (w 0x136c24c84be94ef 0xe0253dc59b03fe 0x12453ec5e50d0a 0xca419381ff009a) (w 0x271c1658407023a 0x1954461897f0c36 0x3cc2ce82ad0c9e 0x11d433c862494ff))) (q (q (w 0x1c1402481630306 0x186c359811d0236 0x1896079841d0cbe 0xaec0e385811115) (w 0x21d420e83e114fe 0x31c450888114d2 0x208444e82ad14b2 0x219c3a688570eea)) (q (w 0xf54249467994aa 0x29a62a1856094ab 0x29a2540c27b0aa1 0x2a042e54a698d32) (w 0x18524d4c33b1352 0x70c2574a8192fe 0x2a1623c85cc9507 0x12ba543c9130d15)))) (q (q (q (w 0x194a544c49909b6 0xcc08e4a8b8d1a 0x6fc5164a8d806a 0x29de2138a76945b) (w 0x206a547c40b05a5 0x270a548c5010932 0x2a4e1ad83550672 0x15ec4ca4a9585c6)) (q (w 0x1b3447182630576 0x172a54bc4b10d9e 0x126c2574a998a86 0x2c40724a9b8a42) (w 0x158434c8652953b 0x22244ae84ed0576 0x1fb42e3851f0b0e 0x172c2a18357050e))) (q (q (w 0x31c403889f0676 0x1fb4153877310ca 0x15fc40f858b112e 0x4e40aa495d8cf2) (w 0x1f4a54fc25b1386 0xb8c3a7830d1526 0x2a8640488210fde 0xd52551c28706b5)) (q (w 0x16145504aa58676 0x31c0e38a769543 0x2574550889c954f 0x14b44da46798cf2) (w 0x2a860f584b492bb 0x1ed2554c1e9057d 0x19e633c87b70afe 0x12cc555c36d0d7d))))) (q (q (q (q (w 0x12a41fb4aad9536 0x17641f18aaf8dde 0x2692558c1bb0392 0x2aae5588a9b1556) (w 0xad41fb836f0bb1 0x2aae555857b0566 0x6ec24e8a210ddd 0xd8c3774ab18566)) (q (w 0x6c40c14ab386c2 0xfdc1e383728363 0x19ec2ec83e307ea 0x3f255ac5fb0bfa) (w 0x19661f083e30cb2 0x89a55bc5871119 0xd741fb4ab9850e 0x1adc22f4abb86c2))) (q (q (w 0xf1c1fb445f8bc6 0x69c11346b787ea 0x8c11741a783ee 0x26241b94abd808a) (w 0x175c2f3867b0566 0x146c37749898d36 0x24334451b83ba 0xf141e183fa957f)) (q (w 0xf4c2b34ac18ad2 0xcc08f4ac3879a 0x128425f4ac5806a 0x2acc15687f4958f) (w 0x2b2628c83009567 0x7ae3e581eb10f1 0x2b2e113801d0459 0x23f222fc6b708bd)))) (q (q (q (w 0x12ba566c0d301c2 0x71c4a94acf8376 0x2b4628f853d1032 0xabc16581150459) (w 0xc942e54ad383f2 0xa9c0e382ba95ab 0x2b662cb87d695af 0x2b6e3f88ad71119)) (q (w 0xd6c1ab833b05f1 0x124a56fc28715bb 0x2b8e1ea8ae188f2 0x1f5c23e87050fc5) (w 0x270a572c4730fca 0xaec0e38a2d0e86 0xbe41ad8ae5054e 0x172c2e48921067e))) (q (q (w 0x1c0c47186f712fe 0x150c56f856095cb 0x147c2c38adb15ca 0x1c0c471859f0b8e) (w 0x13dc2d486ff0d32 0xb4256dc58b0852 0xd6a56fc40501d2 0x24844a082f9012a)) (q (w 0x25041ab4ae58b96 0x2b8c2af4ae780be 0x56428f8ae50a86 0x1df43f287230b8e) (w 0x31c060858b0fe2 0x1a642cf8adb016a 0x10a427b85a90dfe 0x2b8e143835695b7))))))) (q (q (q (q (q (q (w 0x238c3f58ad7110d 0x162c21485a90e06 0x13c44434ad78b0e 0x257a56bc58715ae) (w 0x10cc4a6495f8b2a 0x2b5e56d8ad695cb 0x31c574c58b0fd5 0x8ba56bcadb15ae)) (q (w 0x28b44a94adb851a 0x20643ec80c715a2 0x171c28f85870b16 0x1be4471891312a7) (w 0x10a427b85a90e06 0x2b5e33c8ad7103a 0x2b9e0ac8a9f15cd 0x1d6405a80c90eaa))) (q (q (w 0x171c389830d0576 0x168a575c75b054e 0x22ec37c84af0ada 0x2bac576c653115a) (w 0x1db43ad84f1038e 0x171c28f85870b16 0x25343c84aeb8eee 0x1d7a577c417145e)) (q (w 0x2b5e33c8ad715d6 0x2502575c3c307b5 0x2b9c3c44af180be 0x1cdc15d830f016a) (w 0xc343e387e1054e 0x217c3f081c715da 0x147c434858711f2 0x13dc4314ae78b8e)))) (q (q (q (w 0x19e456b881315ce 0x27064e083da95af 0x2b9e2b0856904e2 0x179c1f180b707ed) (w 0x14b429084ab0d36 0x2bce19d82d095db 0xcec1674af585b2 0x3ac4c64af785b2)) (q (w 0x1afa57cc429016e 0x14b654d8aad0a5a 0x3a40788af51011 0x2bee19482c8955b) (w 0x2b0257ec2d91011 0xdb457345358a6a 0x89c11784b30092 0xa3c29781c314e2))) (q (q (w 0x2b9e2a385609583 0x17942ed81fd0595 0x8b22edc2ad0b2e 0x222a57fc22f034a) (w 0x7241174b018b1e 0x11f411a4b03808a 0x16a437f86991102 0xcec2ca88750852)) (q (w 0xd5c14385971012 0x8d62cb88090676 0x2902582c9db1451 0x2c1e02f8159057a) (w 0xb241638b0314b5 0xc9419d8809055a 0x2c14043829f06ae 0x20cc3a68ac10fa6))))) (q (q (q (q (w 0x2b06461874f10ae 0x11455e839f108d 0x7f452d84fd11aa 0xb1c43a889303ea) (w 0xab44e389870592 0xd5c192833b1012 0x1d345828087053e 0x23563a788571066)) (q (w 0x125c1c6847d0899 0x15a41ea83db0926 0x17ec34e86bf0a4a 0xd52292c5350bfa) (w 0x14d6192832715fa 0x2bf619d82d906a9 0x3cc13d86ab10e9 0x250408e808506ae))) (q (q (w 0x1d3c043804913b6 0x14d40fe82c68d57 0x202415686ab0a4a 0x219c46a87d315fa) (w 0x1dd442b88330e9a 0x2b0444588811186 0x220444c877510ce 0x71c46a888a8a4b)) (q (w 0xa9c18682bb0fa6 0x167c44085250fde 0x17c432186f71186 0x244c45c870311c6) (w 0x1a64380868f0df2 0x8d421485a90dfe 0x219c3ba88991142 0x211c1ea8a608a4b)))) (q (q (q (w 0x253423e84330926 0xb24111887514b6 0xc9415682c7138e 0xb641ab88811012) (w 0x230c42b88331546 0x16a4380868f0dee 0xa1c45082350852 0x14941438add0522)) (q (w 0x22643ba88670b3e 0xab416445259142 0x2bf44c6880902c2 0x16a437b88c3155a) (w 0x1f4c4e18adc8a6b 0x56c29a87ef061a 0x10a43a7859f0a4a 0x1dd444c88a1046a))) (q (q (w 0x9ec2e5452590ce 0x22041ab8b050546 0x177c2ed80871282 0x215c419874d15a6) (w 0x190c37b88c30e9e 0x16a437f86990e06 0x2dc44c82350852 0x1fbc57e8809018a)) (q (w 0x2bc43e9427b818e 0x1d3c143828f06ae 0x9ec5568afa8a6b 0x2bf440482ad0a6a) (w 0x3043f7879702b2 0x8d429280b5018e 0x16a437b88c31142 0x22643ba88670852)))))) (q (q (q (q (q (w 0x9ee31881d2846b 0x14961638a5b0591 0x14d60db81f9044d 0x177c2edc0450d2d) (w 0x8d441046978a6a 0x226211ac67915ae 0x19e456b823509ee 0x1aae2a284ba846b)) (q (w 0x1e6c3bc8a9f15b9 0x1e74186830f0b8e 0x167c38d87b90b16 0x8d43d086790f6e) (w 0x20b43a088f2846b 0x2d42f7467990a2 0x1c743e088f28bdf 0x2aec47948d58f8a))) (q (q (w 0x151c2fd49db951a 0x1a742ef86bf01d6 0x15841ed86a10d3e 0x2be44c440eb8ad2) (w 0x12cc2b6857711e6 0xa2c11284af1536 0x484022804901d6 0x17c437b899d131a)) (q (w 0x1a6437c89130e06 0x298621485a90dfe 0x6c431385470d7d 0xf8c2ff4a9f8306) (w 0x11435085df056a 0x574383811d07b6 0x15840488a9f02be 0x1c0c2f886f90ad2)))) (q (q (q (w 0x10a42d486ff0d32 0x2ab624e8ace8bff 0x2b1445c8abb14c1 0x244c55687030be2) (w 0x298621485a90df2 0x12b41b1849b116d 0x298405b80c507e2 0x2ab438185f1158a)) (q (w 0x10a42d486f91226 0xf341e9855e94c3 0x171422c8a611583 0x1be438485b30a56) (w 0x10a42d486ff0d32 0xfec022837294c3 0x2622567c99d0242 0x15e42b685770c06))) (q (q (w 0x8942578a9b0966 0x574383811d008a 0xa2c14881b102be 0x1bdc5468abb0bfe) (w 0x22e438185f10e02 0x16a437c8913155a 0x261439246038852 0x261655e83728e4b)) (q (w 0xfdc2af857b1591 0x19ec34e837307b6 0x2be40b381650baa 0x774075828b156a) (w 0x1a6437c88b90dee 0x26344ce8ac50dfe 0x17c40908049008a 0x3ae21485a90e06))))) (q (q (q (q (w 0x5960b381650601 0x15a411282230355 0x5942fd869d07b6 0x128c121851d0a8e) (w 0x1bdc0ee80eb0566 0x267456286ff0d32 0x17c40908049131a 0x3ae21485a90e06)) (q (w 0x15dc1bf84bf0a99 0x242c14582230ade 0xdcc2af856907ee 0x1a0c34f867b07b6) (w 0xf0435f85d70dca 0x22e437b88c501d6 0x267437f86990df2 0x17c40908049008a))) (q (q (w 0x3ae21485a90e06 0x1ffc28ecae50fed 0x151e2cb8a23136e 0xd861b0835d07e5) (w 0xa442fe824502c9 0x18c40e98a710516 0x177c2ea85d90c8a 0x1c0c32186f703ba)) (q (w 0x5840ae83008bf7 0x2a7c28c82b302bb 0x1bdc0ee85610bfe 0x2b0438185f1151a) (w 0x10a42d486ff0d32 0xa4404885688bff 0x261455e85fa8c8b 0x124148811d15fe)))) (q (q (q (w 0x116429885c48bf7 0xafc12c83508dcb 0x1b9453080ea930b 0x1a6456088b91576) (w 0x1be438485b30dfe 0x1bca075c4290b52 0x34e3c680d301c2 0x26ec0748af50ff5)) (q (w 0x212c4138735131a 0x1c0c2f886f71186 0x17c409080450b52 0xb2a070c5a90e06) (w 0x20e24c6c11d0446 0x1341cf4a718856 0x9842c7853e953f 0x1b8c04281db0492))) (q (q (w 0x2b2639b813d0272 0x17c16c8a151309 0x1d4441a88f2930b 0x2b5e047812095a7) (w 0x223256ec58f110d 0x2ac445b4af18b1e 0x5644c288050b2e 0x1d1c3a287930f9e)) (q (w 0x56257ac0b506c2 0x1e643ea8af9930a 0xa4a584c9b70ea6 0x214c57a464d8c9a) (w 0x2c2e156898695eb 0x2c36024829115fd 0x2ab4587c58f0ed9 0xdbc0e489a49623))))))))) (q (q (q (q (q (q (q (q (w 0x1962589c9131172 0x1c1c4ce83f702be 0x23f232cc42906d2 0x5640a98061027a) (w 0x1840ac4b15959a 0x276a566cacd11fa 0x12742ef4b1790a6 0x9040d54b19936a)) (q (w 0x12ac2ef81f783ee 0x2c4c2bd857707c6 0x22e41b083f507f6 0x6ec24e81f69637) (w 0x2dc06285df0566 0x7de45c83611636 0x484255808f045d 0x12b21b0c04907f6))) (q (q (w 0x298424d860307e2 0x171422c83171226 0x2b0437c87090b66 0x10a42d486ff0d32) (w 0x1ffc28e87fc94c3 0x151c11182cd1016 0x57c383811d12be 0x6c419282d902c6)) (q (w 0xa1c145835706b6 0x2a3407586450bfe 0x17c437b897f1186 0x171422c83170e06) (w 0x2b0437c87090b66 0x10a42d486ff0d32 0x165c196451d877e 0x128c12186ef0602)))) (q (q (q (w 0x176433a81330566 0x7742fe80770c3e 0x163c3a045ff877e 0x2b9e1458ae68c3f) (w 0x17c3a18a291119 0xca42924b1b82b2 0x56c2c78b1a963b 0x2c6c2c7878e9637)) (q (w 0x2c7e2c787cc9637 0x17fe2ff8b1b9636 0x2bfc11785d504f5 0x17fc13dc0490522) (w 0x3141f5861f15ce 0x298428e80b5016e 0x190c37b82b7077e 0x171418b83150e06))) (q (q (w 0x2b0437c87090b66 0x10a42d486ff0d32 0x164c2bb84be8a3b 0xdcc2a6822307ee) (w 0xf6c022855f0ad2 0x257c383811d06fe 0x60c038816302be 0x189c34f86df0cf6)) (q (w 0x175c30186450d06 0x25fc55d80eb0d7e 0x1c0c2f886f7118a 0x171422c83171172) (w 0x2b0437c87090b66 0x10a42d486ff0d32 0x179c16c872481d7 0x15b41b182bf0d36))))) (q (q (q (q (w 0x12cc25681b50af2 0x165c3fa4223955a 0x163c33c45ff9566 0x19e605a8b1a8c07) (w 0x1f043c18af90bfd 0x9cc18045ff8e5a 0x4cc14582410ac2 0x1bdc0ee867911e6)) (q (w 0x179c15985e30c42 0x1bfc34c8ac10d36 0x17fc34d85e7161a 0x3141f882230c3e) (w 0x147407580b5016e 0x190c37b88c31582 0x1bfc34c89130e06 0x171422c8317062a))) (q (q (w 0x16a437c87090b66 0x2bf444d40eb8852 0xab430fc8050a3b 0x1c9628e85470c5a) (w 0x126c25683e906d2 0x10a42d486f91226 0x12fc2a5860c8feb 0x7e4251824306fe)) (q (w 0x187c2a38ab51216 0x1a04373804506e6 0x1814090899d0d0e 0xefc1de88b90362) (w 0x90e28e8429151a 0x2672251c5971009 0x2bea0afc70702be 0x187c2a5c2ad01e2)))) (q (q (q (w 0x2ad6193852494c3 0x187c57cc2ad131d 0x14742518a610486 0x1bdc46288c30df2) (w 0x10a42d487030be2 0x128e28e84a28487 0x3b4055832d0a35 0x19b42ea82b507c6)) (q (w 0xcb61df81d30c62 0x1d0c4368941129d 0x13f444743bf90f2 0x226c1df884310e2) (w 0x242c1d1861f03fe 0x10a415b832d157a 0x8b40fa822f15fe 0x484048808f0946))) (q (q (w 0x1a40438049023a 0x2a343fa824300d6 0x1c0c2f886430dee 0x1c0434786f91172) (w 0x12b2048c4290b52 0xfc456e82438936 0x16a437c89130122 0x196439240918852)) (q (w 0x2a342b6856f0b2e 0xcb621488b91576 0xefe15680751569 0x2aec530861f162e) (w 0x22e437b88c30852 0x1c0c2f88b13065a 0x13f621485a90df2 0xad41f18aaf045d)))))) (q (q (q (q (q (w 0x26d409085df011e 0xcb427e806d0092 0x190c37b8aad1626 0x1c0c2f88a8d1226) (w 0x16a437c88b91576 0x10a458b432d8852 0x298430f82ad131e 0x1c0c2f886f71186)) (q (w 0x10a42d486f91172 0xb0c18044a38946 0xfdc485857b01fa 0x74c0008abd0266) (w 0x2bfc117822d048a 0x191c31a8621011e 0x178c08e81210c1e 0x1a402486bf0782))) (q (q (w 0xcb4251806d00d6 0x1bdc0ee82b71576 0x22e438185f10c86 0x1a621485a90df2) (w 0x23ca111c8530445 0xcb61df82ad163a 0x3141f8822315b9 0x24403480b5016e)) (q (w 0xc5418b845901d6 0x1bdc46185b30b8a 0x16a437c87091226 0xc12240698852) (w 0x1c40af815d06e6 0x191c33d8acf0306 0x1afc1e085d70c4e 0x2142001c42907f6)))) (q (q (q (w 0x19ec2fd40718b1e 0xf8c03885d70006 0xfd41fd83170af6 0x16cc5468abb0b86) (w 0x190c37b81dd056e 0x1be445c87030be2 0x14ac29184290b52 0x151a001c5310a66)) (q (w 0x2c241c18afd153e 0x69a038c5950b26 0xacc301862d0516 0x190c37c85df0cf2) (w 0x2d42ff89b50e06 0x74c11540918dee 0xcc002c037000a 0x2bf42c7880081d7))) (q (q (w 0x57605a85971612 0xdcc02680050121 0x1c0c32182b707da 0x175c33d83c10c6a) (w 0x1bdc05a85ff02ba 0x1606080b7018a 0x13413983db0acd 0xa2c120811f0602)) (q (w 0x180c0c1813301fa 0x230c33c85df065a 0x1a6438185f103ba 0x189c30789b50dfe) (w 0x178c31086bf0d3e 0x1bdc05a85ff02ba 0xfcc2bd80eb0b52 0x18d40ae80051202))))) (q (q (q (q (w 0x1c0c32182b70782 0x31405b86f91172 0x1bdc05a80c10bfe 0x9ea002c4290b52) (w 0x2504578409180ce 0x564143805f06ae 0x1ccc3c38ac30f8a 0x17fc2e18091000a)) (q (w 0x2d406080b7018a 0x14ac29985310006 0x1bdc15b85b30a46 0x1bfc34c87030c86) (w 0x2622001c4290b52 0x17ac53b83e90a8e 0x10a455d80070376 0x177c02489ec800b))) (q (q (w 0x147400284fd0c3e 0x2a3448986f7136a 0x22e455d87030be2 0x10a42d486f91626) (w 0x14dc29385b310a6 0x29844ed400580d2 0x1bdc46189b503ee 0x17c41b08abb151a)) (q (w 0xfd42b787030c86 0x10a42d486f91172 0x1cc03a8b16800f 0x190c0028361000e) (w 0x1be445c87030be2 0x14dc29384290b52 0x60c562400580d2 0x2ac42ef806700de)))) (q (q (q (w 0x26d4341862700e2 0x31405b84290d7e 0xfc442980b50bfe 0x14e429b85270b66) (w 0x9c41358226800f 0x3140038af480cf 0x149c29b8005016e 0x17c437b85b30a72)) (q (w 0x1a3c48988b90e06 0x1be418b80690e02 0x18b2002c4290b52 0x2b72003c2b507c6) (w 0x8d40348003000a 0x124423e88688007 0x105c211885d10b6 0x1a616c8a92800b))) (q (q (w 0xa2c4c680f10361 0xa7c58388d080df 0x19140378b0500fa 0x16dc42e886901c2) (w 0x1bdc461884b0e6a 0x1bfc34c87030be2 0xab42cb83170f12 0xc543e380690ff6)) (q (w 0x244c55684a70e6e 0x270a037c5a90df2 0x18439b8ac90272 0x2d40ac815300be) (w 0xc5c3c485b700de 0x146a037c3150f8e 0x11408e40718266 0x3862c7885e8123))))))) (q (q (q (q (q (q (w 0xc944a7406f80de 0x1bc29580e081d7 0x8d40018863000a 0x1657787768007) (w 0x1be143829f1609 0x1c4c19283570eee 0x2ae055813281fb 0x1d842fe8aab161d)) (q (w 0x2952099c7650e22 0x1ddc3b4855f08fa 0xab40b280f90a32 0xfac054807082bb) (w 0x1c4430081330c42 0x2c143bb40718eca 0x57403880870522 0x1d7407e81dd055a))) (q (q (w 0x2aa038c71300d2 0x1924122830102ca 0xb24038869b0c46 0x1714588876b01fa) (w 0xab418b87650ec2 0x1a6448988b903ba 0x1bdc4618af90dfe 0x168c37c87090dca)) (q (w 0x1d64034875d0b2e 0x1c62d98713062a 0x1dc4038852b161d 0xc3b380050ece) (w 0xc443f04003846a 0xcec03788aa800b 0x1bfc34c87e50fe2 0x1df439183150f76)))) (q (q (q (w 0x10a42d483170622 0xa7c4a087f080df 0x1bc17c835506b6 0x1c8c18a87bb0b3e) (w 0xc18887eb0622 0xc11a8005046a 0x14188875a800b 0x2062001c2350006)) (q (w 0x1be29580058b1e 0xfa42ef82b10ddd 0x126c54d82430392 0xf0458a81a3000a) (w 0x204440687290b8a 0x1c2437289130dee 0x165c21485a90df2 0x1429185e2800b))) (q (q (w 0xc8433286670cd2 0xadc408880d0286 0x1be438486e504a6 0x1712002c4290b52) (w 0x143c0845d00de 0x10a42d486f90e12 0x1cac03487f3103a 0x1fca002c75f1026)) (q (w 0x11cc57e847d14ca 0xf5440b84931046 0x25fc299828f0ad2 0x16a437f86990dee) (w 0x126c54140698852 0x1efc034881c80df 0x163af8813000a 0x4d42ef81a31599))))) (q (q (q (q (w 0x17c1908a290cca 0x2034394872b04a6 0x26d2034c781056e 0xa3c2b486970786) (w 0x54c03487bf103a 0x2bf43c087f302b2 0x2d406080b7018a 0x16ec1fa83f31046)) (q (w 0x142ba85bd0b62 0x20444068729046a 0x1be445c87030c86 0x10a42d486ff0d32) (w 0x16001875f1026 0x2072034c3e307ed 0x2b8c58240718a56 0x208a055c8231282))) (q (q (w 0xa7c40e8817160a 0xc6c3df8197050e 0x16a437f86990e56 0x143ec875f0852) (w 0xe11a80031026 0x21aa002c13d02a5 0x2b7207ec83d070a 0xc099c4f709e2)) (q (w 0x57618887ea826b 0xc11a813509ee 0xe00184f7103a 0x4d619483270bc9) (w 0x57e24983af0921 0x69e3ee85010fd1 0x28a20fbc2e31549 0x107450f42238902)))) (q (q (q (w 0x9164a085e88483 0x242213dc62f0d51 0x5dc1aa42b3883a 0x12b42bb83f2856b) (w 0xc9e1b484f30603 0xcb61fb88e10239 0x132410bc283042d 0x14e45414361899a)) (q (w 0xfae17182d0877f 0x12f42a18ad5058d 0x1032251c59b03fe 0xac42ec44fd88fa) (w 0x14bc4f04519855e 0x1ba28dc1c3051e 0x8544ba406f8a52 0xb8450a82cf05a2))) (q (q (w 0x11405e81208a3b 0x14a62308934817b 0x124424b8481141d 0x1304346865c8a8f) (w 0x2a5a2f4c1ff130e 0x24e415d45eb838e 0x17ac2bc85770bf7 0x2bb425645eb838e)) (q (w 0x12ec2aa839a8bfb 0x1a9435488c50c5e 0x16641be89d90566 0xace1b48499084e) (w 0x17ea2aac43509f9 0xaea2fdc01d003e 0x1a0c1bf45ff839a 0x184c07d46038bb2)))))) (q (q (q (q (q (w 0xb2c16385e102ce 0x79e0f389e28bc3 0x203a2f5c0c70bd5 0x134c4d584af1522) (w 0x123c224875e8c3f 0xe7c23983d5022a 0x1a3c20384030736 0x12b436286cd12fe)) (q (w 0xf8424c836913b2 0x45620c837d0b32 0xe7e256891f07e5 0x106408a836908ae) (w 0x154208ac49907c2 0x1734311c5c9050a 0x136408a462788f2 0x18d645c86b0822b))) (q (q (w 0x19161f083f50806 0x192616588f50239 0x65432cc2a106b5 0x19a629785608ccf) (w 0x2a22336c5e70d01 0x3a42094679838e 0x1486290895c8d03 0x17f2388c3e10805)) (q (w 0x27e40de89950aee 0x17f621584f506d2 0x614392c9c306a5 0x7de17181f70676) (w 0xea61d4819b0259 0x15b42b986510b41 0x9ee13d83a28ca3 0x1cd60f080611165)))) (q (q (q (w 0x1cde012802f0475 0x1fa627681c7044d 0x140c40781151035 0x13f440a41158a1a) (w 0x17ae1b485ea8feb 0x12b4468c5730b89 0x23d6281897091c3 0xc6c0cc8a950f7d)) (q (w 0x208439588171462 0x285439249098afe 0x2a54392c195030a 0x14ac0e389649273) (w 0x248426282ce92bb 0x16143ec49658676 0x2aa484c90912eb 0x1efc22b89f30326))) (q (q (w 0x22a42e08a31016a 0x98c37489cb0636 0x1b3c36686c911c6 0x1f6429581c71356) (w 0x16141f08419103a 0x13cc40b85831026 0x208439585811032 0xe3448487f30afe)) (q (w 0xd6c14386948157 0x272c51881930d2b 0x15fc41088e30c86 0x1fcc3ec85af09a6) (w 0x1c425948a99212 0x71c1b488a90d9e 0x16142c087d91032 0x160c2d7881309a6))))) (q (q (q (q (w 0x205421e857f1042 0x1c63af88170156 0x7fc4c08391097d 0x22e41f940ab8b36) (w 0x1d7c17a80709153 0x4541c487f480e3 0x205c22485af0a06 0x15fc410872b0a56)) (q (w 0xbdc2c18813071a 0x4562c08819103a 0xbde2568a870735 0x1c43d081151045) (w 0x24ec40740718ebe 0x25e208ac75f00e2 0x230c38582cb02ce 0x7fc30f89e10d8a))) (q (q (w 0xa940e3852b0b36 0x14043ec881d1036 0x16bc40988190b0a 0x204417a85830b02) (w 0x1fcc2bf88210e52 0x1c4407844b1212 0x1c608a87a10ebe 0x104a08ac5811031)) (q (w 0x176230fc47d086a 0x4743fac0b7018a 0x26362c188129277 0x1f6440c84270bd5) (w 0x160c2c285811026 0xdf4502498f80e2 0x22da4d5c59b01e6 0x25724edc5270376)))) (q (q (q (w 0x31c08a89cb117a 0x1fcc038857f1042 0x25d44c6881d1212 0x454270881c822b) (w 0x1fcc1528974822b 0x5e408548bd9212 0xd8420680150217 0x10e44bac3851256)) (q (w 0x22ec553880f0a02 0x272c32a865304c6 0x204c3ec8819018e 0x20542c185850b02) (w 0x24243f9821d0226 0x263608a881b00e2 0x25fc16589b31409 0x31c4e5864f1186))) (q (q (w 0x204c3ec8819083a 0x206c2c185850b02 0x3cc2ce88bd022a 0x24243f98071131a) (w 0x22f6110811c80e3 0x23060fe81f91181 0x134c280898f101d 0x1c608a881b00e2)) (q (w 0xd6c411833d119d 0x1aec23a411586a6 0x1aee17985ae88eb 0xbcc3958115102d) (w 0x173208ac0710f42 0xbcc4a0835502e2 0x208c40dc2a10532 0x1c43d0872b022a)))))))) (q (q (q (q (q (q (q (w 0x45647584c080e3 0x169a484c37d1326 0x263e512898d9162 0x261c0ff85790979) (w 0x207c2e9881c9367 0x13942d149f980e2 0x188c4fe4a0f8b26 0x24bc3484623889e)) (q (w 0x27f619d835506a6 0xcec2e68479102d 0x185e0c88616943f 0x2956045808d0ad1) (w 0x298605f858b0fb1 0x16241528a5d1025 0x230c4bf858b0fb2 0x3cc530811b0c2a))) (q (q (w 0x1fcc4a788150846 0x67c50f833d0ebe 0x207c395817f119e 0xf74122461580e2) (w 0xc6430a87bf0926 0x9162c587d90e56 0xb7c48e88cf06b5 0x3a4079829b0fe6)) (q (w 0x244c4a9811b0f42 0x1c0c37c88e30be2 0x207440c84e90b4e 0x51c40b85c70a7a) (w 0x10a4395824108ae 0x1856038881f0b2a 0x247618d858f0fb1 0x20724a9c1850109)))) (q (q (q (w 0x1c440f8a1f89d2 0x254e0ca895294c3 0x12f2532c1bd0bbd 0x13f2133c26b04ce) (w 0xcf42e544fd870a 0x88c4114a778a9e 0x118c24b849107ba 0xc6418e87bf1042)) (q (w 0x88e223819f0e56 0x2082543c8b1095d 0x88c40b4a89863a 0x3241b489f68447) (w 0x169a4fbc1c709e2 0x2a561138a91925a 0x27dc54bc5891025 0x1c440f8223101e))) (q (q (w 0x2b42111c7a11512 0x1be42e388e31226 0x5342d484570e06 0x16243df88130852) (w 0x2fc038881f0632 0x207c278831d1042 0x1d7c3d081c700e2 0x25bc411414d8446)) (q (w 0x16542cb88150fe6 0x2a5a4fbc071103e 0x27e44108a978852 0x207c111875f029a) (w 0x241c1fa4a9f80e2 0x15ec3df881315a2 0x244c15d83190b12 0x1c0c37c88e31172))))) (q (q (q (q (w 0x205c4fb8a9f0b4e 0x2fc0a689f91042 0x13c40e382230ebe 0x536038881f0f42) (w 0xfd4111c51f120d 0x15e42bd8813095e 0x1c0c47182bb0b12 0x27e637c89131172)) (q (w 0x11dc40782451045 0x2034408881d0bfa 0x22e4038881f0e52 0x162440986f91226) (w 0x1be445c8615102a 0x118c2c48813017e 0x27e40e581cd0f7e 0xa6c4ad4245817e))) (q (q (w 0xc643df45fd85e2 0x91230ac14d0bfa 0x207c30a875f152e 0x1c440f8a1f00e2) (w 0x107c40a42459512 0x207c2a3894d101e 0x1cac467841700e2 0x298454b85a68c2b)) (q (w 0x27dc1228071103e 0xbc44ad472b9512 0x1cae0a6872b0ebe 0xa6441184630c29) (w 0x27dc53085a70e56 0x1c440f82451512 0x10c4208414d829a 0x126c58c4245820e)))) (q (q (q (w 0x5360a688168863 0x15c42bc8a870b4d 0xfdc2bb84ac8c2b 0x256e4e785c48e57) (w 0x26e245ec8bd0595 0xf420a49f78192 0x5e00b86dd0cee 0xa0613e82810365)) (q (w 0x19de41183170f31 0xe1a0b5c16b12e5 0xa740f943a7874e 0x8ec11e800d002a) (w 0xb4c20583a711e2 0x5dc04285af0082 0x132c142804105a6 0x16142c08971059e))) (q (q (w 0x8ea1d3c5030422 0x4ba11bc2370136 0x8f4225891b1436 0x4040838053070e) (w 0x5dc0428237074e 0xb4c1678041050a 0x160c2c289710996 0x17aa080c5030422)) (q (w 0x21e411bc42709e6 0x1dac42e87ad047b 0x117412043a781fa 0x4a4012812c8483) (w 0x102e10982d2804b 0x1f82086c1730219 0x12f20b9c5830b0a 0xd62225c49909aa)))))) (q (q (q (q (q (w 0x17ae0428941125e 0x23c624c84d5095d 0xd4248dc32f06a5 0x111435d497192a6) (w 0x79436a49738a1a 0x2cc08649f983ae 0xc4418a87ba821b 0x1fbc18687d29437)) (q (w 0xd1c1674a1f9436 0xfc1694347841a 0x130c2e44a61807a 0x2a2619285cc8987) (w 0x2a5e01e803f05a9 0x1b3254fc0c10565 0xcf44a94aa58d66 0xe1a553c35b06a6))) (q (q (w 0x23d41088041151e 0x26ac55284b0951f 0x2a9624c84d906d2 0x271626c84991389) (w 0xd4c1aa829912a5 0x2abe08682d09557 0xe1a13dc27b07e5 0x6f457643878082)) (q (w 0x2aee29585c4956b 0x2af655586671429 0x4b2562c32f059d 0x2b2603d80530222) (w 0x18661d08619023d 0x15f2454c8a90d15 0xb2a566c9c70cc2 0x28f615280c7147a)))) (q (q (q (w 0x1a1c34d837f0d55 0x207a355c3e30bce 0x1041c4481f80e2 0xe2e020838a8713) (w 0x257a519ca33136d 0xb94080495f8836 0x26be26c89ae8203 0x24ba303c2b10c0d)) (q (w 0x10644d543498692 0x26ae2cb85a2925f 0x246248ec3151239 0x2164569491994c2) (w 0xace26f82b2959f 0x257226fc00f0e69 0xb7c55e473589c2 0x135626a8a9e92bb))) (q (q (w 0x17ea54fc4211549 0x166c2f445fb8196 0x26ce2cd89b28bd3 0x228a460c0371181) (w 0x139c05548a38b3a 0x26261ae89888157 0x133e01f8041099d 0x2402303c0b70c0d)) (q (w 0x1f42a849018b2a 0x272c54584be954b 0x136c24c859b03fe 0x1a3405584b09517) (w 0x196c32e89130bda 0xa942cd81ff0596 0x292a055c1c70932 0x10dc2484a4b89e6))))) (q (q (q (q (w 0xb841684abd88fa 0x12644c68a8295a3 0x7140dc85de95a7 0x9e404d8a1895db) (w 0x286601d835b06aa 0x245a577c24b04bd 0x1c244ad49179172 0x11242d7495b9172)) (q (w 0x12408f4af585ea 0x24a6494870295f7 0x2c161b484250e55 0x92412f4b0789de) (w 0x2b862328ae08493 0xc22584c6e90ac1 0xcd418243098662 0x25040518ae0961b))) (q (q (w 0x1c9c0cc8aa706aa 0x2b860da82be954f 0x2a9e3ff8aa71015 0x23bc257856d13fd) (w 0x1be2588c4f70d92 0x299a58ac5a912b6 0x3145894b17816e 0x2c6e06383f49633)) (q (w 0x31c2ff8ab50575 0x2c7630a82ba956b 0x12ca4a5c13f1295 0x13cc4214b218a56) (w 0x13e441f4b23910e 0x223a591cb2309da 0x271a592c4db09da 0x13ac3d74b27854a)))) (q (q (q (w 0x132c1c54b239646 0x18743f54b29874a 0x22c4492461d8f66 0xb9e173898a924b) (w 0x2cae2bc856d058d 0x256a596c9130cf1 0x15c41624b2f816a 0xdbc59042c5859a)) (q (w 0xafa166c4ed0392 0x59c08d4b3181b2 0x1ecc33188969667 0x199c1998aaa966b) (w 0xac407682ca966f 0x135c3658a249673 0xdf446389ae8d97 0x71c11548c78932))) (q (q (w 0xda432b85a69677 0x77c4f14657884a 0x2d40da89e2967b 0x2d060ff82c4967f) (w 0x17de02785f70bc9 0x2c720d5c49d0355 0x6441a84b1d838e 0x2d1646082ca9687)) (q (w 0x1a1a5a3c29b032d 0x2342b34b498bce 0x2d361b489949697 0xb961728a8f0b5d) (w 0x12c2547c23710c5 0x10d44e849b19362 0x14bc2768a8293a3 0x2d4627684ae969f))))))) (q (q (q (q (q (q (w 0x210a5a7c56d169d 0xaea547c887151e 0x71c276852b117e 0x275a45fc56d0ae2) (w 0x2c8c4b18b4d06d2 0x1e943db87af084e 0x258e2b7856d0f52 0x1e324ebc30f103d)) (q (w 0x21d2591c46308d2 0x1e2a5a9c8090b3a 0x22fa5aac77f0b3a 0x20043fd8b57818e) (w 0x12ba5acc79f100a 0x17325adc1c70a56 0x11440ac4b5d8906 0xc6c450414f829e))) (q (q (w 0x22025afc7d508a3 0x42c2064b61929e 0x2844516879a8217 0x28b62cc88929423) (w 0x21d23fec5990ff9 0x16744384a2d945a 0x16744374b63900a 0x166c3fe4b659006)) (q (w 0x21b42cc88848ffb 0x21ec2cc886a910b 0x1ec42cc87aa96cf 0x223c2cc88708f63) (w 0x20042ce886c911f 0x21042cc883a96d3 0xb8c2ce879e9083 0xb8c5b44b6b8f56)))) (q (q (q (w 0x130e23e84c296db 0x10323fec7fd16c9 0x8dc4424b658906 0x109c5a648419082) (w 0x224c2cd8808969b 0x10e42228b669127 0x21842cc885a96df 0x21ec2cd87fe90c3)) (q (w 0x22542cc887696e3 0x2dd60b3811e96e7 0x2dde441846f0f31 0x2de643c89af10f5) (w 0x210643088410f61 0x24825bdc9630f65 0x1d3c5a98b7d93fa 0x24f401e81f696ff))) (q (q (w 0x7de5b4878f0f9a 0x27f64908a6113f9 0x1ee4446823710d1 0x26bc48f8b4c96d3) (w 0x1e6449c880a9703 0x22545af831d0b36 0x20e249cc7531142 0x20e641f884716ae)) (q (w 0x219a5abcb5916a5 0x226a5c1c88b046e 0x2e1643480c7117e 0x15fc45087b9111a) (w 0x27525c3c5830b02 0xc7440f8b55066a 0x31c42d4b558622 0x2d5c5b1859d117e))))) (q (q (q (q (w 0x15fc5a985830b02 0xb8c5b58b6d16a7 0x274c3d64b578b02 0x258e3d989630a02) (w 0x167c5bf89fd16a9 0x2d562bf888093a7 0xcd41838aaf16a5 0xc4418d881f03ee)) (q (w 0x167c0898b7f063a 0x2d5c5c385810afe 0x16042bf8b5712c6 0x258e17981f78b06) (w 0x1d4c4f4895d0201 0x15fc0fb896313a6 0x21244e888828203 0x2da442441f796d2))) (q (q (w 0x1edc5c1884692c7 0x23a41d3841093a3 0x207c19a8307129e 0xe9e1ff81130622) (w 0x25d44e889630b3e 0x4042d685ab05c6 0x15fc2c085830226 0x160c2c081f68b5b)) (q (w 0x130c2aa41f78202 0x27444b283a68987 0x15fc2cf85af0a02 0x16b408085830b02) (w 0x8f442e41f783ee 0x160c5bd8a8f1072 0x10d421c857f0b02 0x236a0fbc10103ee)))) (q (q (q (w 0xd6c2f589270132 0x2d34356881b11c6 0x219c4048847018e 0x15fc2b7874f1116) (w 0x10e417285830b02 0x280408082f30b5e 0x93a11ec1f70a06 0xd4c14d881b0026)) (q (w 0xc4440f8335161a 0x8f41d3c2f30b3e 0x16bc21a88831402 0x4040fb82f30a06) (w 0xf402084108203 0x160c2c0884083ef 0x4045b3423d8202 0x202c17189388b5b))) (q (q (w 0x4042bf88950b36 0x224c19d8b608bd7 0x17ac080857f145a 0x31c45f887c9073) (w 0x160442e88790f5a 0x223a420c8390b06 0x22143d880c7117e 0x4042c1858110c2)) (q (w 0x2a942e447b19072 0x7dc4a7847d1282 0x17ac08088410f62 0x21023d8c10116de) (w 0x1ec41c4823d0aaa 0x16b211ec5eb0202 0x14344b985af0872 0xe9a2d6c23d05e6)))))) (w 0x22045b883a7868e 0xbcc2f581010afe 0x7b1847a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4462655055601273933253487398690857),(2,990879889489035411),(3,126035018231857714397929491),(4,14942159955973048942596),(11,999888187517075542),(18,7969822190145161576581),(39,9740205143287027277828),(40,9740205152083120300036),(45,900812294115631236),(46,900812294652502148),(51,10920972448372451778596),(52,12544182333623511449619),(55,13134563722822712401961),(56,16711630906),(59,14942214005766452543494),(72,84628054184642345204613125),(85,257522661737785269782520864790),(86,130869245464505973024653331),(94,84628054184646193965113349),(105,1008905833206161436),(112,116560380067924),(115,995364245246484533),(117,140202833797183),(125,10256777031044749778962),(126,1040454672580264008),(128,1121523308794650649),(130,999917878961758361),(132,968378385838825631),(133,65289927250954462520598674),(134,117658147291287),(135,963870386017198226),(136,963870386419851410),(138,113945612425733335698423846),(153,99513923346473),(154,119686534117683002794442758),(160,842262201163104388),(166,837725059920863261),(167,87971467526284),(174,98964436025403),(175,8597196170325365694624),(178,94905178111042243969409047),(181,797232802361991302),(184,1004400035360940166),(185,16710795316),(189,14765514911),(190,67102393593621030745907350),(195,1013405584475791494),(197,1013405584475758726),(203,3570132465858263824716232372428853),(211,9187527986383426224180),(213,124825317342716425280978979),(215,8707700969090300878988),(216,23575750731575332442341382),(232,1393944955633994611036657415230009262867529732),(238,3383611),(243,125906229469332),(245,1008905833407086636),(247,1026915284316102803),(251,14497276039),(258,10847144907794660253730),(259,10847144912193109418018),(260,855785096552456355),(267,1076460377775333538),(268,1035927981531660455),(269,140203706007647),(273,16979435613),(282,544757697216952384430357348476),(283,3726625148993387438105),(286,1121488674178375705),(288,102763306745121806009704468),(289,13134568228071808999492),(290,968391031162069145),(292,6494042138999314997388),(305,3514709),(307,108203214755541699262816303),(317,2109598406346506581414622848909320),(320,105015105847459),(340,14647012061241271173124),(341,12550856861),(345,279805582444985181619504750612),(346,101165808476311),(354,1396149973036613654),(358,107599010140682712871411717),(370,9187523510827922940073),(371,1121514516997521561),(379,2190757759251544668352068463411268),(384,7221379650771543236788617971671108),(388,102816082641050),(403,7221379650771432515789579843346473),(406,217903139613466025860607934472),(409,105015910989958),(416,102816619552941),(418,1008916275814670421),(419,1148519072331587753),(420,140200014782623),(432,8560329690579020873890),(435,12819325040),(440,11953868503918762827780),(441,11953940561512800755716),(442,11953940565911115702276),(444,574473094970082794893887996036),(447,179226167279687),(448,179227241021511),(449,179227241136199),(451,14362935495),(452,15436677319),(453,15436792007),(463,2190757759251544686370865824809028),(467,77078208307744265336758325),(468,576945347717733833200851140753),(473,574474001664461016664517189785),(474,104465350107296),(479,107599010100150317097525289),(480,1824016128436437058),(493,1513254010118275088),(501,136901949841558),(517,1040432681274597526),(536,250093811727716662957159006212),(549,108203214796077944535818278),(552,139654888595501),(559,462804624196576677940107968138606280933396),(568,614075690177405899317357838488),(570,26307452958),(579,9408843898517953052806),(581,13872496543862459400265),(593,7261870238004513334668136271986729),(594,14905446649199623692322),(609,9408961002007695204567),(615,130857454854279),(618,279805582444985181619504783385),(623,56221544649715656646959237),(638,9408879932815349309641),(652,14499438109751106387972),(653,4169428086949006385193),(654,1040432129505362054),(656,14610330273066020094018),(658,421969742677092898114105378711087295365124),(660,1148541614534860960),(662,7971868421699069449157900547670052),(666,89464347821974261319671843),(675,631417430230437543553942159494),(677,11437512782895235981337),(678,1648378493627318318),(682,1148554809278390470),(702,15938536383717355175986),(726,1121506816120234009),(746,14351864145614343290884),(747,1751958534398509122),(748,14499438098204019703812),(749,89464347790447414392070149),(750,774690062797316140),(751,14647012050793696116740),(752,3456776133339972999802994985281808532812906500),(753,1806001729926955074),(754,14610172612439680614406),(755,15089733908562725355524),(756,272378244514438206082985115689),(757,1144051202536153113),(758,3481897),(759,12544673261168609632338),(760,3547417),(761,193140408490553001469529890820),(763,1582206226354241226135316910358532),(764,3350793),(765,26599504347338682325344261),(766,123706669342873),(767,11363649242107861958661),(768,14794640053176776130566),(769,212947450041573385342862540804),(770,15089787958356128956422),(771,15237393441090730926099),(772,126034132481866612198375459),(773,14647192232167689969698),(774,126035018195834416413818922),(776,3252503),(778,36573991008492346287743012),(779,96768365928601),(780,2109588500407897883215809248149512),(781,3514649),(782,1026919682362179621),(783,9408960997608574730390),(785,17114644701),(786,770025001708277362223801901076),(787,17114644705),(790,15385134061506068627506),(791,3481929),(793,3252517),(794,2810197),(795,3186983),(797,3350823),(800,257507548283359593711190442004),(801,3547433),(802,292182262422707962826025648148),(804,2393542227302386202213211216969736),(806,14905473641656705450000),(808,316950433453518819314602049624),(811,299617156803705807899793629220),(812,101166412464273),(816,3547447),(817,125352446599209),(819,101166412439697),(820,911162558709727164258098479149),(821,3350845),(822,11990680904179520684036),(827,139650460254333),(828,13134568225872584024105),(830,3219781),(831,3252549),(832,999917878962077719),(834,3252551),(838,3481959),(839,3514697),(840,1076457628526428294),(841,12819292304),(842,6004128088394357079251593044762645),(843,540417582215828345356596821566431277760518),(844,3481969),(845,1837526927318548546),(851,16040902823),(853,17978342792608882045847998855509549887244278937122912692387844),(855,8301940138067320078360),(857,3514711),(859,12544182333624451440660),(860,3219821),(861,136904768684201),(862,900808995714924616),(863,1769972932907991106),(864,774708206148550700),(865,756693807639068712),(867,89464348038150891455676424),(868,3449189),(869,38690090871218107872747556),(872,139646634795129),(874,139648849559684),(876,1026909785281298532),(877,729668911339962396),(878,963859390498111574),(881,954852191243370580),(882,114852675792889672456904781),(885,810737003167514676),(886,729666712316706840),(887,15237560108916392214578),(888,1134996176338190460),(889,123156175143044),(890,89070240825456),(893,990894733097410708),(894,12752183431),(898,12617996332616766644249),(899,38690090668519285766406164),(900,3416445),(901,11437512784544503603238),(903,11437512784544503603222),(904,103367511432038939215175750),(907,8412471988114417819676),(911,14832591018),(914,6789226072975485411462),(917,7221379650771543236786418746949652),(922,107599010140683813456879657),(923,8560118005452541960325),(968,963853891261898837),(984,1121519460503953433),(1012,89464680070535919931039782),(1018,118780098020886115820675078),(1022,126458199982199),(1037,1148554806056788102),(1039,12483231802),(1105,846844682090604492249562013718),(1106,108203030288100962167349295),(1107,95669055742117),(1108,12138371980050819596356),(1109,123707810250909),(1110,3416373),(1111,1697887299645505556),(1112,3088741),(1113,56221544649715656311455884),(1114,93696104843582412627001375),(1115,262466865186185459019685085188),(1116,3416405),(1117,3481957),(1118,421996660355358394052522362193109764456468),(1119,37783322697008991370027028),(1120,1582191373794258791636246970105860),(1121,3383607),(1122,3383655),(1123,2393591759715254546336093397655590),(1124,104465752785065),(1125,3088695),(1126,1391678813230661720),(1127,123706736386182),(1128,14020102025498287956060),(1129,95668317397126),(1130,51987721295471544337940496),(1131,886458763938104537794700689430),(1132,3088665),(1134,7896107249999589056584),(1135,2453370562193719672921385782289985507440132236),(1136,7708197101385844351988185783042116),(1137,3547445),(1138,963880281621602393),(1139,886400735498763035597200613417),(1141,3088743),(1142,1071983720276500646),(1143,3449209),(1144,13134590746619634556964),(1145,262466865186185465617560240134),(1146,1121523314097316009),(1147,11474343214599618478088),(1148,12147720276),(1149,104466155282579),(1150,837758600931737658),(1151,954858789118541908),(1152,4722911469007931088964),(1153,13909241395078958186516),(1154,97318121373740),(1155,16980475997),(1156,2454463749140420897130723569901606),(1157,12544330953511867547668),(1158,8302007694811517321352),(1159,17114579131),(1160,17114292378),(1161,3416421),(1162,97318121750662),(1163,1032535083446714748774889324564),(1164,828762947555868816),(1165,102816686727344),(1166,125906564653101),(1167,2924885),(1168,17114710199),(1169,1121520012542263432),(1170,13909390023763541131300),(1171,1387138925356941332),(1172,1697886199932551188),(1173,1040450275608436886),(1174,3088681),(1175,103366957998189880329822233),(1176,38690090808138572675448852),(1177,842261651340263558),(1178,1148541614803320992),(1179,8707705472689861066915),(1181,65304004585526153747135320181203599366),(1182,102816686727318),(1183,10293634499191645536262),(1184,140200551514246),(1185,1148519070787829894),(1186,136351589564536),(1187,12550791341),(1188,68010047053911997807755400),(1189,102815948365981),(1190,9408852908468806017184),(1191,140202833797310),(1192,13872496543861586862121),(1193,95668317429894),(1194,6899879515820582477958),(1195,104466155413667),(1196,68009493651589786521206920),(1197,1032480683002407275170045272084),(1198,100616656625798),(1199,12618117933655130808342),(1200,17047609531),(1202,1148546013587767479),(1203,8523368657784315240601),(1204,23576378033472625478598662),(1205,206718655995932),(1206,17114579127),(1207,140202833797303),(1208,7010591507109767258246),(1209,136904298799273),(1211,702632468759388188),(1212,279798025256529416402686427142),(1213,12550856858),(1214,123709555400902),(1215,3383639),(1216,89464311009554755215458312),(1217,89464311135655545251635236),(1218,453140764655080854348715106438),(1219,11437445230550093021225),(1220,37726371519691933065122082431145185838202387218436),(1221,968375087236694169),(1222,1607851595344445528),(1223,299617156803705809000379121700),(1224,13872496543862593617993),(1225,1693419987257696329),(1226,102761941677051505598177305),(1227,139653412757623),(1228,990878239953158284),(1229,84628054328766330044620820),(1230,84627943648301887787311124),(1231,12544673229832528240660),(1232,968378385838825625),(1233,102762421305910970848714772),(1234,7221379649562506678158901750562836),(1235,107598567378293647781240873),(1236,1148544361166200992),(1237,1693423836756508727),(1238,972895730301067417),(1239,13134568225872584286281),(1240,10957834409676634619940),(1241,886458763938104537795170590761),(1242,1783483731790102594),(1243,139650191532151),(1244,4464580490782332067860),(1245,1900504002602017413889458467353974282080275796031608766468),(1246,1040435979876753577),(1247,1400686012485402712),(1248,200569863221943473470368251910),(1249,97318390186118),(1250,108203214751036999385817126),(1251,11437373172956055093273),(1252,10921224649951651635208),(1253,11363649243207575085076),(1254,1582191373794443236556237485244420),(1255,12544339963460102823956),(1257,77078319280959726809964597),(1258,12752216221),(1259,102262634881053),(1260,267426484283635823224025587732),(1261,170159296240628312797428577792247944232964),(1262,108203214782563847118823462),(1263,11437512780696078565398),(1264,32644797613767974040444964),(1265,99517145055380),(1266,2941225),(1267,104465954087081),(1268,139652339515511),(1269,139653413257335),(1270,84628054247692739853574152),(1271,103370499912665271219404822),(1272,113643749955255696165109847),(1273,8117346601489669456017),(1274,70125113957525223174881425),(1275,36573843380488864300179485),(1276,1144013822497169554),(1277,837765198806908986),(1278,17114267831),(1279,13872514559911377379369),(1280,1148545463831879849),(1281,125352715067437),(1282,103367511405016791560798230),(1283,3088727),(1284,819740902477447221),(1285,8302034751047320469649),(1286,900812293511520361),(1287,1693423836756500521),(1288,1026915284315185189),(1289,140200283340960),(1290,105015642554502),(1291,121510532145350),(1292,101165808410761),(1293,98967590248507),(1294,1008923978503233625),(1295,138550546104379),(1296,107598235323379625314517013),(1297,117659958976631),(1298,13134626775416653520932),(1299,124826092412248034099478578),(1300,9408618688298941022342),(1301,11437445230550093045801),(1302,1135033564296872055),(1303,1008889887535603797),(1304,102265051390005),(1305,9371698170855431282807),(1306,1144019321196298385),(1307,1144024266716422233),(1308,74960116241694540334104728),(1309,140202833797307),(1310,292179540974397115527594188822),(1311,64683508779089959310008409),(1312,9298185930633288908940),(1313,6899906537417675579526),(1314,6494033130150792765585),(1315,117659959255191),(1316,1026943871618064489),(1317,89464237222574612355031048),(1318,797232803100295327),(1319,89464347821972611783745544),(1320,911162558709718157057434427433),(1321,93998336303003415255498774),(1322,111225898279994892218408969),(1323,102762089264516543759417349),(1324,16711122996),(1325,1582191373794258791633498526580740),(1326,846844688030451579284428832793),(1327,2150098839976533167854894152990724),(1328,12349530247),(1329,107598567364772951415431204),(1330,982954919004746136508650536964),(1331,12544200349672429223955),(1332,128457186454244464937205808),(1333,1148522370127544364),(1334,846828062902737954519361355801),(1335,89464347758918368374235141),(1336,7822320273704750841881),(1337,234989918842981036822025427380446757787547169712209938),(1338,1148519071660376198),(1339,17114652847),(1340,139104864895076),(1341,13208332683067693391913),(1342,252563344724350988826827685894),(1343,420603628787006256175701531918310716899334),(1344,2810137),(1345,107598382910851810972770345),(1346,17114603710),(1347,13909331477518141374500),(1348,17114579007),(1349,31133566412661804620914708),(1350,1261056275853246471),(1352,1337635617702215768),(1353,828762948361257094),(1354,299617156656059768576068075556),(1355,104465954168967),(1356,17114316911),(1357,13134590746069945851940),(1358,7822230220408129495172),(1359,255046176679849920945535090713),(1360,8707908163811694518445),(1361,12349341745),(1363,101167284854838),(1364,828761848849531013),(1365,855785095612833926),(1366,13134568226422339739683),(1368,562205623273948927328412147479558953918485),(1369,15237830327094399754299),(1370,31060344261868003356240127268333234845855137341446),(1371,17047724132),(1372,10921269685947455553572),(1373,114852675792889672457035868),(1374,9408852908468738457753),(1375,11695532999000167858180),(1376,13577380161132188991567),(1377,13577380161131920351280),(1378,102816686727334),(1379,108203214755541697383677987),(1380,4381530368342878032642343640907921),(1381,10920940892388331929605),(1382,2474746155116667824822939088732185),(1383,9371423412789482602512),(1384,104465886814358),(1385,2454463748535957987331105765040169),(1386,17114710079),(1387,84628054220671142089334792),(1388,819754096349077556),(1389,89464347776934416151093256),(1390,12147621988),(1391,6937054557281139471574780321914962),(1392,101167217672229),(1393,12751994929),(1394,9408852908468738793632),(1395,911162558709718158708312498217),(1396,16979460148),(1397,1513254009849815056),(1398,119988322805682997972582406),(1399,6899875013320668119180),(1400,17047134308),(1401,140200082071702),(1402,136904768757913),(1403,140200014946470),(1404,11437512782895236112425),(1405,84628054184646193696653329),(1406,140200014946464),(1407,10920940892388331905032),(1408,138550612820068),(1409,89464348029139843910148101),(1410,7221379654700699738004498948890644),(1411,881516071130456509336536031252),(1412,126941933934986171270365232),(1413,11437445230550361497641),(1414,17114292394),(1415,99516003680280),(1416,1042383296474774180602782752804),(1417,1032473428561955796012945801221),(1418,2596457950851226167821371431362580),(1419,12544200349672429264915),(1420,1032473428561955796012945842181),(1421,102762089264516544363667481),(1422,6247281772059056059876542721105940),(1423,99517345857580),(1424,107599010140684363212816420),(1425,16980353052),(1426,126450884452393),(1427,11437373172956055117849),(1428,8781614064318459469990),(1429,1396170314471628838),(1430,15385071002865149321257),(1431,1032487029973717286405496569941),(1432,828761848245624985),(1433,84628054283725385901482004),(1434,1117018063188656233),(1435,842274296730722438),(1436,11437512780695071825939),(1437,89464348029142592689324040),(1438,99517413531796),(1439,99517144014869),(1440,11437445230550092947478),(1441,855785096082595993),(1442,3456776132010745004018079223040450416768843780),(1443,3509275333526994530402191425577013),(1444,12064467880474358890500),(1445,911162558709727164254541455369),(1446,102762421292397422382063641),(1447,13134617770966043172905),(1448,107598567396306946577735716),(1450,16711942268),(1452,4624914331221561319386302367834137),(1453,881451091072486303441405517865),(1454,17114521790),(1455,139654889570357),(1458,140202229817542),(1464,126458871070839),(1465,139653413519479),(1466,84628054283725385901481992),(1467,139654957080604),(1468,107602884474919770533830729),(1470,140200082071686),(1472,267426182052122370021991555097),(1473,623990696393527666154492207129),(1474,628937617637634757306953834521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15543fe83a71459 0xbcc2d683890f62 0x4042bf85eb047a 0x8f627b85a88203) (w 0x21fa1d3c4f71135 0x13dc42145ad8202 0x163443345eb89f6 0x20e621984fc8f63)) (q (w 0x2d72420c56d16b5 0x21ac3ff88618676 0x220c2d685970b2a 0x166c19d88068b5b) (w 0x2272442c891129e 0x2282447c1010b0e 0xcec54248938b0e 0x21d2474ca2311b7))) (q (q (w 0x161c49cc80912de 0x1e5a4b1c5970b2a 0x258c4494975861e 0x88c257488f911e) (w 0x194c13188bb1636 0x31c21482bb0caa 0x71c278858910d2 0x15c444f88a1111a)) (q (w 0x223c080856f0ada 0x236c40342238b5a 0x22422b8c1010b3a 0x21142cd843309fa) (w 0x219419d8237100e 0x15c44398589129e 0x223c080889d1112 0xf74219849489fb)))) (q (q (q (w 0x8dc46780850fee 0xcf440087fb0e4e 0x16244a7833b067e 0x24e42cb88e908fa) (w 0x88c27e85950b2e 0xa111c5ad111e 0x26dc08982ab0da2 0x88c2c6886901ce)) (q (w 0x16b40cc8101113e 0x13f6111831d0f32 0x253c19e88cf0a51 0x207a2b8c42d03ee) (w 0x236e19a888f8622 0x13f411188e9950a 0x15c43fd49398b5a 0x258e542833b1446))) (q (q (w 0x270c3e449d18b2e 0x66418d83570dfa 0x1734511878b0902 0x24e418e8595129e) (w 0x28b611185ad09fa 0x233c00185d31009 0xcec19a833d0e4e 0x44c4e883e7145a)) (q (w 0x165c2d684fd0446 0x39c4b149d19272 0x16b427e822313a2 0x186227ec9390b2e) (w 0x1244247817f07aa 0x3a44248a37009a 0x25f4207837b070a 0x265c089842d08ee))))) (q (q (q (q (w 0x227c2ca887709e2 0x2e1411146198202 0x186249cc4fd111a 0x16b4446893908c2) (w 0x16b4542861989fa 0x211411b88649273 0x21cc4a68ae5085a 0x1d2c40388cf0b3a)) (q (w 0x2d624b1c1011112 0x11f44678491085a 0x258c2cb8a230e4e 0x88c49c833b067a) (w 0x13f62d6861909fa 0x2a1419d84610ff5 0x13f4474859701ce 0x88e2d682230c32))) (q (q (w 0x1e7c19d8a850b59 0x88c3da87b90b2e 0x13a441f42238202 0x13bc42144fd89ea) (w 0xb3a27ec4fd110e 0x1866108833b05be 0x23a6439859d100e 0x224249cc2230202)) (q (w 0x21ba4b1c8730b32 0x21be4b185930b2a 0x258e43383111025 0x2df24e8c3111029) (w 0x237c2a04a2d807a 0x161c24980a3012e 0x61e23781870b8e 0x227a46fc9b7113d)))) (q (q (q (w 0x10a45384a8f932e 0x664236894c94e3 0x15c449c4aa5885a 0x15c62d68101113e) (w 0x207c3e8829b1425 0x1e5249cc3110636 0x250440f8187061e 0xadc4a78a77066a)) (q (w 0x2abe44f847d0e96 0x24e418e81990f29 0x15c44748aaf113a 0x40444f82230226) (w 0x221443745718b5a 0x16b4080889f0ae2 0xc3c4ae87988ae3 0xb7c56288230ea6))) (q (q (w 0x88c4db89970422 0x186451148858ae2 0x2a9450488088c33 0xc3c3bf48e98b12) (w 0xcd44a087f3030e 0x1c9c15b894f14ee 0x61e23e896d11d2 0x1dfc19a829b1155)) (q (w 0xc6c18e87f30f7a 0x25b40c388090622 0x88c089861908fa 0x16b444285710b2e) (w 0x21bc4b78802830f 0x164c2cb8885030e 0x40608085ad0ae2 0x4043b541878eee)))))) (q (q (q (q (q (w 0xb9c26389ac8447 0x140c286838885cf 0x63e0c7812e898f 0x63a2b8c0550109) (w 0x14ac3c7418f80aa 0x1da42cc876e8b5b 0x115c04e84968c33 0x98c05a83f3025e)) (q (w 0x11f421b840e9007 0x1d742ce8768910b 0x1d742cd876e9157 0x23a624185c88edf) (w 0x153c0c584631579 0x62e23e874b0b92 0x220a49cc2f50eed 0x200c366496f8892))) (q (q (w 0xda420c884113b2 0x212443487b90a56 0x15b44418877111a 0x1ddc0cd88a10ade) (w 0x298428e889b0202 0x16bc26985030a02 0x27a42c189390b02 0x25bc2bf81010eee)) (q (w 0x1a52401c1010eee 0x32432187990322 0x1ee442088bf0d9e 0x134c2c1888d10d2) (w 0x24e42bf88a10b5e 0x140c0c3889b0202 0x40449c85810b5e 0x10d421e876a830f)))) (q (q (q (w 0x61e0808803030e 0x1a5617189650b5d 0xb8c19d8a2d07d5 0xfae08081871156) (w 0x1c419a894f0ed5 0x61c2bf87750622 0x274a1f5c3eb0202 0x61c1f5857f05ea)) (q (w 0xd5419a80709007 0x160443c40718622 0x22ae280883c9083 0x1e3245fc58310b9) (w 0x272c06480710322 0x1b3c47187ff0f5a 0x1a542b6852b095a 0x22fc1b4850309a6))) (q (q (w 0x10f42d78b551156 0x61c1f582f51006 0x16bc261887d1082 0xfac17a8803087a) (w 0xea41c44071830e 0x298456889ad142a 0x27ac21e81070b5e 0x61e49c877716e6)) (q (w 0x186419d894f0445 0x40403881870ede 0x248435382ce8753 0x1c40c38b710676) (w 0xfae1d482f50202 0x130e17a819f1351 0x155424a83a50711 0x67c26187fd08fa))))) (q (q (q (q (w 0xea41f5844915ea 0x1c60808071030e 0x62c43f4187913e 0x62e403859d10e6) (w 0x1dcc0c382e116f9 0x62c038874b0202 0x1c40808773030e 0x62e241840e830f)) (q (w 0x227c542807110fd 0x227444f88db00e2 0x26820c3c071030e 0x201c1d2c33b05c2) (w 0x21bc448859b113e 0x4040388773030e 0xc3454987d480e3 0x41c49e88230ea6))) (q (q (w 0x26dc170859510ee 0x61e03881010eee 0x4043bb819f1105 0x2a5c5be4187830e) (w 0x1ffc1d4c33b05c2 0x61c03885970446 0x253c1d487688447 0x61c2ca81010676)) (q (w 0x12421f5c22300e2 0x11f421b819f08c6 0x4041f58a230eba 0x61c11180710b2e) (w 0x39c29487fa8987 0x202421b819f129a 0x165c0808a230eba 0x130c0c3822300e2)))) (q (q (q (w 0x121c2e6407187d6 0x61e23481528203 0x88e06680d70dc5 0x4941f5c02700b5) (w 0x88a243c07b02de 0xf3c53e422381b6 0x14a606b86ea8987 0x16822aac14d1031)) (q (w 0xec2b8461989e2 0xd401c84088ae3 0x1a9e50385a48d2b 0x334379476f92be) (w 0x26448c47fd81ae 0x266083812b0252 0x200e24c84db077d 0x4aa420c9e50981))) (q (q (w 0x18bc37f412b8076 0x264c1b4892490df 0x22ae1b784b09123 0xb1c16480f71181) (w 0x13240d68216917f 0x4fc0c341ad899a 0x85e1e183f2830f 0xdda46dcb490701)) (q (w 0xdc1624377805a 0x7fc4e24925806a 0x2596565804e9273 0x24da455c1c91155) (w 0x7fc4ee493783b6 0x235c1bd868092df 0x1a060ff84e50982 0x299a4c9c0dd1551))))))) (q (q (q (q (q (q (w 0xf8c07d49978176 0x22a41cd49a987c2 0x28aa454c4eb06d2 0x2bba4d6ca0f1196) (w 0x2ec03449c5852a 0x274e06585fe80d3 0x2cc20d2c1a50409 0x2d415f420583be)) (q (w 0x754105823893b3 0x2814341838083ab 0x33c06e86d493bb 0xf1c1e584b293cb) (w 0xf2e4cf84b4878f 0x245a25ac67d06e5 0x140c172467d915a 0x245e1f186ee85cb))) (q (q (w 0x1a8a4cfc0450241 0x138c1c145f98bf2 0x1bd21c1c39d0746 0x273a0ebc1e503ae) (w 0x2a0408e41e588be 0x3144cf439d940a 0xf8420d83f488bf 0x267e29589ae89c7)) (q (w 0xd7e1af83630975 0x282a25dc4250b41 0x33429449af888e 0xdc420822c8a53) (w 0x270201bc0390066 0x8b2420c049009a 0xd8c25649c1809a 0x10644d1435d86ba)))) (q (q (q (w 0x22b445c8ab49347 0x116429b85c4939f 0x27ae20d887093d3 0x792504c4290b49) (w 0xbbc10241e58aea 0x282e0748a04840b 0x8b250ac5190591 0xbac5984a2d89ee)) (q (w 0x14a606c852894c3 0x1c2a533c07113fd 0x1c4387470b80e2 0x259e21789668e1f) (w 0x26ba261c0390985 0x2ca41c349af833a 0x28f60388a3c94fb 0x1b2a055c4e70155))) (q (q (w 0x10ec1d946cb8b26 0x24e62ce89388767 0xa4b7c4db12dd 0x13644634003843a) (w 0xb9e21e82e689b3 0x10c221ec177090d 0x136c569436386c6 0xce01988408863)) (q (w 0x22fa243c59d1599 0x15bc35544db8b3a 0xece28283b28d57 0x1362420c59b12dd) (w 0x14ac58844d98b32 0x10c62c98430917f 0xca32bc4ef0cad 0x166c3404033879a))))) (q (q (q (q (w 0x1aae1f086aa8d03 0x231e2c3858b0fcd 0xc0c072802f1489 0x14dc256402f8276) (w 0x18ee31d86e68607 0x1bca373c9131505 0x56206ac0d501c6 0x12e416240e381c6)) (q (w 0x80c10089cc8973 0x2682101c2c70592 0x2c376496f85ba 0xae43954a458022) (w 0x10942778a818cae 0x276c2564a9786d2 0x1dba4edc3630962 0x161444f476f8b2a))) (q (q (w 0x15841cb83da9553 0xe5e03582730aca 0x23ca2b2c4530b99 0x1ee239cc8290e72) (w 0x165c2d24aaf874e 0x15962b28306957b 0x1a9e2ca86a70e21 0x2b361e787111099)) (q (w 0x2cca39cc84d0e71 0xf445664ad182c2 0x13b40e1822695a7 0x9fe13f855095eb) (w 0x13bc2d388b11609 0x2ca6214887e9623 0x17324d3c4e1134d 0x4c00b4485890a)))) (q (q (q (w 0x79200bc0110016 0x30412041e58b6a 0x23ae47585a68483 0x29e2599ca590fd9) (w 0x29644a24a798afe 0x2c043f749459666 0x12dc2a848c7918e 0x2cce22b895a8aa3)) (q (w 0x22e448989cf0e55 0x24c0a949cf818e 0x232c4e3409382ae 0x163c2d641578b4e) (w 0x232e2c588a08b5b 0x1e22532c1cd14c9 0x10b44a64b498b06 0x1f414e84de929b))) (q (q (w 0x2d4e295885e89bf 0x2dd25abc0f310e9 0x71c117416182c2 0x2d6e16c82ce96b3) (w 0x169a095c03d0255 0xa3c57a4b61940e 0x100c07b88da95eb 0x2d8e20d83e112be)) (q (w 0x49248fc91f1345 0x5407f81f3019e 0x2d3c2d140ff801a 0x7ce27686c911de) (w 0x168a2abc5571305 0x122a364c4e90ba6 0x13a4590448b8856 0x254c1258308969f)))))) (q (q (q (q (q (w 0xc1413f85ca8613 0x1a8633f86a084ff 0x2d9e2d885270b89 0x2da6148828b11e5) (w 0x12c256acad51681 0x126454589810722 0x22ec2f684f3038e 0xb2a5b5c9cb0ca6)) (q (w 0x27022bec57d0cc2 0x31452b49c189ce 0xab42a58b4494af 0x13c446689ca968b) (w 0x24ec34148cd8b2e 0x5a426183810092 0x271c0fc81ff03fa 0x1c0c2f888c30596))) (q (q (w 0x1bdc4bf84070e0a 0xcaa261c0f307c2 0x260249dc70b01e2 0x12641b484f31362) (w 0x12640ff857c9303 0x26c60df82268afb 0x12c5b6c2910459 0x69611081a496df)) (q (w 0x1d2c46784610a8d 0x1df2110c33d087e 0x25d25b8c7ef062e 0x8824bacb711462) (w 0x169a110ca850b06 0x233c2a34b718846 0xb1c0b380fa96e7 0x66c19940fb8596)))) (q (q (q (w 0x25ba5bac35b06a6 0xa44300496f8676 0x18e40d246018516 0x2242f9807706fa) (w 0x2b4413788bd003a 0x281415d811d0236 0x238c2f88b270596 0x1a9435688c312fe)) (q (w 0x3cc06382a500e2 0xd14495887a8be7 0x25f42418882868b 0x141411d4639881a) (w 0x1944257423b80b2 0x1a9e20d86a6917b 0x25f64f4836913b5 0x101420180ef11b5))) (q (q (w 0x14ac27584ac81df 0x2dee184815491b7 0x38a5bec2df0411 0x17c45940e380c2) (w 0x21ea459c9c3010a 0x93a43dc8950c4e 0x245410483051482 0x117427141098212)) (q (w 0xd5419c89148413 0xdbc2ef424f86b6 0x247e48f8a62912b 0x228a0c0c18115f5) (w 0x230c08d8ad102c6 0x1c0c2f886f712fe 0xa3c2ed4a4181e2 0x29462998a508bb7))))) (q (q (q (q (w 0x40257dc46702a5 0xbc45ba41019282 0x2df61978b7c96ff 0xd6c1aa829f0665) (w 0x29965328664970b 0x8fe02c82f1047d 0x234a4e2c1e11389 0x15325c3ca430682)) (q (w 0xa84199463b8c76 0x2e261788b7506aa 0x18a5c5c42512a1 0x2c2e3826508de) (w 0x2a943a9406380f2 0x2a9646189c70e76 0x1b6a5c6c5d30e8d 0x104451f4b8f861e))) (q (q (w 0x1b5419d86fc947f 0x1c9c009800b0022 0x4400586f28dfb 0x13a43a347278026) (w 0x11f43a94b918e86 0x106c39d873f0826 0x442c484138dc6 0x104009800b007a)) (q (w 0x442094b93882e 0x104009800b007a 0x13dc3a34413882e 0x88c18e86da972b) (w 0xf4008819f024e 0x105c01d80130016 0x104c1f38b930e9e 0xbac09542238e46)))) (q (q (q (w 0x105c209822301be 0x2c01e8011147e 0x1bcc20b80410026 0x4ae009800b0022) (w 0x17fa111c6650641 0x13436340c38186 0xc8c53287428827 0x1cb401882530b0e)) (q (w 0x22c11545ff8e9e 0xbac09246c7952a 0x4c01e87230a52 0x1d3a294c1910076) (w 0x22e4120872d8b16 0x1bf42cb8a090df2 0x2d4104872c9413 0xec01e82eb024a))) (q (q (w 0x28243898727033e 0x4ac55e86fc8e5b 0x19fc27483729413 0x7c0c186290e8e) (w 0x46c08e838f0112 0x17c452083f70d6e 0x101c37c88b90e06 0xf84095859701e6)) (q (w 0x1bf450486f712fe 0x18a65ca871a871f 0x2d431481e71721 0x1b6c2948a45071e) (w 0x4437c88b90e5a 0x282400982b70016 0x88e2ef8222871f 0x1cb436d84650e4d)))))))) (q (q (q (q (q (q (q (w 0x4450486f91172 0x1d0a314c0130016 0x14cc29586c11542 0x4c00580110a3e) (w 0x21ec19284b8947f 0x157c2a184cf0b9e 0x124c1ea83ab147e 0x2c00886d50922)) (q (w 0x1d1c07988c30026 0x25fc38284730e5e 0x11341d7838d0dfa 0x162c3a784910926) (w 0x101c239838f0c52 0x14a452280f30e0a 0x1a6439686db0332 0x1be437f897f1172))) (q (q (w 0x2c0088a090dee 0x1bf42cb859f0026 0xf9c15b87270256 0x24321c7c3e107fe) (w 0xeae01d803d086e 0x4436a847d002d 0x1c9c39d80130016 0xcd42b24017871e)) (q (w 0x1fc2c888fe871f 0x5e00b80790102 0x12e601d803d1291 0x1c8c18885890e9d) (w 0x2c00888fd002e 0x23343a144cf8026 0x171c2fe853d0e36 0xc343a786c108de)))) (q (q (q (w 0x1c9c05a80e50622 0x1bf409580170e46 0x4c005801111fa 0xebc26644cf899e) (w 0x12441a583df0c4e 0x96c22983570926 0x1b0423785c702a6 0xc44186814f0e9e)) (q (w 0x1fc03c8041007e 0x23f437e82c10102 0x664009800b0022 0x133c00b87230e4e) (w 0x2c00888fd171e 0xd2e00b87230026 0x23fc38984431219 0xec01e80c9017e))) (q (q (w 0x2d4040807f00f2 0x2404483874e875f 0x71c1b48b210a3e 0x1be448988b9152e) (w 0x4ac00b87230b4a 0x1bea267c6fd0b2e 0x161c3a7852981ce 0x1d0c1a580170e46)) (q (w 0x1c6c5068747099e 0xec01e812505e2 0x1c4c1d5873b0332 0x50c39386af0e5e) (w 0x19430385fe8757 0x11bc0a981590262 0x1bf403c800b0e9e 0x1bdc29481990286))))) (q (q (q (q (w 0x1c9c0cc834b05f6 0x238c1d580c7124e 0x5c39185a50e06 0xeae37e85970256) (w 0xcd41aa81231269 0xd2c00984650daa 0x2c07287270332 0x5c1d583e70022)) (q (w 0x110c06d84b88697 0x11c623883568757 0xeac5228aa5064a 0x16243a7831b0d82) (w 0x440cc834b11fe 0x1fc03c80130016 0x1c9c2cf82c10102 0x1c8c2d286f7054a))) (q (q (w 0x1bf42cb812b002e 0x141431387528697 0x16243718b050e5e 0x8e403184d30a3e) (w 0x1d0c466871b0536 0x1d3c36081b50b0e 0xebc18e8319124e 0x2c008834b0db6)) (q (w 0x1c9c01f803b0026 0x244c45c870311c6 0x5c39185a50df2 0x5e37e85970256) (w 0x2c031c065029d 0x8e417c412b80f2 0x9744ac815f06b6 0x171c2c583df04b6)))) (q (q (q (w 0x1e401f803b007a 0x53c2cf86fd0582 0x4ac0a984530926 0x4ae5c6874e807f) (w 0x150201fc017007e 0x3920a7c5c70b0e 0x10fc223874f0b16 0x124c3a383df0ba6)) (q (w 0xfc36a84790922 0x4c00580110332 0x1bcc232801700f2 0xfe009800b0022) (w 0xc3c4fd83351509 0x1e439f858b0e46 0xfc36d808100fe 0x1d4c00580110026))) (q (q (w 0x187a00bc0170256 0x5c3a58041007a 0x4ae19a85ca807f 0x31c0da82bf0e45) (w 0x1d0c1598a9f016a 0x1cbc281850910f6 0x248c4b986bb148a 0x1bf401d803d05e6)) (q (w 0x2c37180170e96 0x1d2a0afc0130022 0xe2212dc0170b0a 0x12dc1c5434b896e) (w 0xe2e264887a8713 0x21ea1d5c4cd10f5 0x134443d43af8996 0x86625b82188973)))))) (q (q (q (q (q (w 0x21ea264c50110f5 0x140c43d44cb8a0a 0x133e27f887a899b 0x21ea268c4b70a1d) (w 0x153c43d42118422 0x1316262887a89ff 0x21ea1c2c38510f5 0x82c43d42138426)) (q (w 0x83e107887a8417 0x21ea10ac21510f5 0x280443d45019256 0x3f607e887a8a07) (w 0x21ea282c51d10f5 0x23d443d436186c2 0x147625b86228a1f 0x2c92294ca7710f5))) (q (q (w 0xb9443d454f896e 0xece1d9887a85cb 0x2a3a173c2e710f5 0x12dc5bc4565896e) (w 0x181e41c887a8bff 0x21ea30fc8ed10f5 0x259c43d440b8816 0x6b60d6887a8c47)) (q (w 0x21ea0eac1d510f5 0x8ec43d4629937a 0x9fe25b827e8477 0x1d2a25bc4b70c4d) (w 0x7fc2644627802e 0x71c47f8379147a 0x1bac11086d901e6 0xfc2c285810dba)))) (q (q (q (w 0x20403f80790082 0x1bb436186fd002e 0x189c01e803b1246 0x1b5400980110016) (w 0x5e00580130022 0x1bac11b858311fd 0x1fc03c86d90b0a 0x1b0c00b86bd0102)) (q (w 0xf401d89230dda 0x4c008800b0c4e 0x57a00bc6270b02 0x440fb86dd0b06) (w 0x1d1c31380130016 0x160436c4017802e 0x96c37585f3169a 0x105c37e87330062))) (q (q (w 0x1af421a86dd07c2 0x1fc22088ff088a 0x112437680790102 0x4c008800b002e) (w 0x2c00986f30c4e 0x42c208400b8022 0x4e217840c8023 0x2b1a00bcb5310c5)) (q (w 0x10a42d3403186fe 0x253c4d789408077 0x195a01ec00b08fa 0x107c4c8403f8386) (w 0xcd4542887c8083 0x1fe005808480f3 0x250a040c00b0665 0x2c49940858016))))) (q (q (q (q (w 0x57e00588ce8217 0x1a420b8c00b02e1 0x2c4a041f78016 0x96e0058a288443) (w 0x290a0cbc00b032d 0x2c4aa43338016 0x104600589c286f3 0x2a4a0a0c00b0281)) (q (w 0x2c4c2442f8016 0x141600585048c4f 0x29d22a3c00b0a8d 0x2c4a946918016) (w 0x1aee005881a8d5f 0x257235ec00b0e49 0x2c55546c18016 0x5ae005816a8d87))) (q (q (w 0x245236dc00b12e1 0x2c59b46dd8016 0x1bae00588d28dc7 0x2dd2376c00b168d) (w 0x2c5b946fb8016 0xc2600583088dfb 0x22ca389c00b16f5 0x2c084471b8016)) (q (w 0x40600581008213 0x2e12391c00b16fd 0x2c5c347258016 0x1cb60058b888e4f) (w 0x1f3a005c00b049d 0xc7418d87931296 0x1bec0c48410849f 0x12430241898e4a)))) (q (q (q (w 0x17b434382671676 0x193c329837f118a 0x2a2c32080f301e2 0x1c40638a3d124e) (w 0x99e0ff8499054a 0x2cec134808b0bed 0xb2c51581671306 0x17de0ff82a500e2)) (q (w 0x1cbe44b857f1131 0xfbc37785a70b76 0x244c33c84b11442 0x1bfc2fb863d0c7e) (w 0x1c442987450cba 0xa9415b84a70c3a 0x32c3d9854f0932 0x17d435c853a87df))) (q (q (w 0xf24316804f0b76 0x954045865b0a26 0x19e42588a211082 0x1a344c18b3b0bee) (w 0x1d141f785ed1176 0x129c30e807110a6 0x153c24c82a5056e 0x22e06587b303fe)) (q (w 0x59c134893f01f5 0x190c51589391306 0x1b1436788c3118a 0xda44c084b10096) (w 0x126415280710156 0x1d1405d808b03fe 0xadc253861d10a6 0x17da025c7b30a9e))))))) (q (q (q (q (q (q (w 0x230c2f688bb1156 0x249c5b5864f0ca6 0x187442987450096 0x153c24c82b7094e) (w 0x8dc133404b8f66 0x214c3a2854f0096 0xadc253861d0f66 0xc44127881c8097)) (q (w 0x5b404f807e8117 0x246c04fc35504ee 0x32c1b140ab865e 0xf54528416d80d2) (w 0x9562a78266849f 0x26c2133c1370db9 0x40c2084277851e 0x1e340c881868207))) (q (q (w 0x1ffc49380b50192 0x4e412d43c98752 0x644234815313e6 0x1f2c05a80c90f1a) (w 0x205c153830d0576 0x17321e4c8e30792 0x3f420643ef8442 0x171c28f88f10906)) (q (w 0x109420b86cf08d2 0x1c0c2d38a1d0836 0x1c427b885d0792 0x120e2c388790ed6) (w 0x144e4c185591081 0xc9438780e90689 0x1b5c2898b5d082e 0x193c4618a1d0b46)))) (q (q (q (w 0x32449386530bda 0x1c438185a70f1a 0xd1627b885d0792 0xd14289c58710f1) (w 0xe943b587ff0906 0xf2438185a7143a 0x217403888811106 0x2d5443f84f70ed6)) (q (w 0xe960e38512868b 0xd1643e8881068a 0x1e3418786fb102d 0x12121e4c2f10c2e) (w 0xf2436e8883067e 0x120e2a889208793 0x1dac1a283c90f59 0xb542418210868b))) (q (q (w 0xce4441896d02f2 0xd4a0bcc2df0dba 0xa640bc42d585be 0x5e6441833b05aa) (w 0x13a43828a070075 0x161c2e6887908e6 0xb560388b5d10d6 0x1c6c265805703a9)) (q (w 0xda40da8203107a 0x238c4e7892713a6 0x1bdc38186f91186 0x1e3443c84e90076) (w 0xc3418785870f96 0x1c439e882b109e 0x1b741528429018e 0xcf419a8817010e))))) (q (q (q (q (w 0xb54192833f0442 0x21f40bc87ff1106 0x21fc1a2885d1102 0x204183417996aa) (w 0x205c155878c83ab 0x14f43e5830d0632 0xb5628f8b1d10f2 0xf2637c89070cf9)) (q (w 0x5e43d683a51101 0xe9416a83c8874b 0x13dc01d870311c6 0x31c038888110fa) (w 0x21fc1a2885d0852 0xb560bc87ad16aa 0x13dc1d288af0075 0xd1442e80c700e2))) (q (q (w 0x5e43d68b5510fe 0x5e643e82d50ffe 0x5e60bc85891101 0x25ec1aa829902d5) (w 0x5ae16f891b065e 0x5e43f2858b1101 0xb5648185a682f3 0x1f2a1a2c5431611)) (q (w 0x4dc38943a5863e 0x95e1bc841104ae 0x34c3fe80d5005d 0x252c0ca81590e26) (w 0xbe3c6808100be 0xde60bc831b0f95 0x99e1a8826702a5 0x229a1e4c19b0a09)))) (q (q (q (w 0xbac586835104ea 0x1e3419a819114c2 0x5e418a831f102e 0x220c1bc87e50f96) (w 0x120e0cd822084eb 0x5e2289c8ef0b45 0xba437143a5874a 0x5e418a88170a77)) (q (w 0x1e341bc87e50f96 0x14b436f43a5874a 0x200c033853d8a9a 0x163c43c81c300de) (w 0x1a642b0859110ba 0x1be437f86431226 0x213c41589ff0e06 0x13dc0bc85d30a66))) (q (q (w 0xde43f2858510fe 0x2bda2a7c7cb051e 0x220c3ff82138426 0x1eb42a785930b2e) (w 0x1f942c2887f074a 0x21e21d2c87d06f2 0x150c25c454f8b1e 0x7d4261856101fa)) (q (w 0xfc54a86150dd2 0x146c55e81c303e6 0x21e4524828f0b2e 0xb642c787ad0ffe) (w 0x1cf459482bf13c6 0x14cc13a876b1056 0x161443f85d30f96 0x3f60bc83790fca)))))) (q (q (q (q (q (w 0x3f42acc59110b9 0x21f406983790fca 0xc7c1d283790fca 0x168207ec7cb02f2) (w 0xe962b58573150e 0x244c033806f0a79 0x1c0c37c85610c86 0x7cc21885a90dd2)) (q (w 0x6d4427882b051e 0x3f413a876b1652 0x5e43e585330ba6 0x161443f887d09d2) (w 0x1eb42a783790fca 0xc7c40b878d0a76 0xde43f287cb062a 0x1a841ed40fd82f2))) (q (q (w 0x156213ac3c306e2 0x3f61bc87e501fa 0x1a5c11680490bc9 0xde62c887e486e3) (w 0x54a1a1c34304fd 0x4ec23380930216 0x24e07e894b0de6 0x42e02f82211105)) (q (w 0x52e357814b0491 0x52c1a8810b04bd 0x77c59e814301a6 0x42e07e829b05d2) (w 0xba40a5c3110fc9 0x9f4357835b0493 0xf0e07e81790536 0x5e41e1810b0295)))) (q (q (q (w 0x42c12486c28217 0x4ec57d410b82f2 0xf0e23380e28493 0x217406a82490de6) (w 0x3f44a5829b032e 0x14ee0bc887d0ba6 0x4ec0a489c50de5 0x3f44a586af0612)) (q (w 0x3f40698b3c8277 0x21fc179835a8293 0x4ec0a487e50a76 0x50c08588171296) (w 0x1e32085c0fd0536 0x4ee0bc810b063a 0x50e1a983351105 0x50a0a4c33506a5))) (q (q (w 0xa6c09d87e505d2 0xa6c464413b81fa 0x4ec18b88168287 0x42e085878d02f2) (w 0x4ee14e829500fd 0x66c14ac69306a5 0x54008419b86b6 0x2752008c38506c2)) (q (w 0xa7607e805f0102 0x117c4ce80b712f9 0x3f4081819a8613 0x189c0ac410385b2) (w 0x34c2e286af08ae 0x1be418b87090f1a 0x14ac0818a2f0b52 0x163c5ad8879042a))))) (q (q (q (q (w 0xb6419d821315e6 0x5e42e985b310ba 0x21f42c2887f09ee 0x34e07e810b0f5a) (w 0x26ec05b83f113b5 0x171422b800302fe 0xbec29582cd155a 0x16cc2e986e509ee)) (q (w 0x1cf43b58a2f0a9e 0x1bdc461884f1056 0x1c2448987030be2 0x1ffc2cb85a30df2) (w 0x42c3d684f701a6 0x161443f85d310ba 0x22da081c17910fa 0x14ac16680a7155a))) (q (q (w 0x76c0f58a9b0de6 0xbac4c98b31036a 0x1b9418b878d0206 0x168c37c89130e12) (w 0x1cf406987ff0b2e 0x3f4129884f1056 0x5e42e985b310ba 0x21f42c2887f09ee)) (q (w 0x1832069c10b0f5a 0x1bbc4c482fd0a8a 0x2ab400384ad0d56 0x14ac24c82cd0bfe) (w 0x213c415873d094e 0x1bdc462859309ee 0x1be438486e51226 0x217408587ad141e)))) (q (q (q (w 0x5e42d9887d0ba6 0x34c2c2887f0a9e 0x1e44181790296 0x1abc208833106a5) (w 0x2bba069c725030a 0x40e0c286af0822 0x220a0a5c2eb1325 0x1e0038817071e)) (q (w 0x24a0cdc24b0609 0x7ae00380fd0786 0x9fa109c37b0755 0x40c0f5427f866a) (w 0x354049806103da 0x18600380fd1296 0xc743c68467000d 0x66c357409382f2))) (q (q (w 0x40c12440e381c6 0x38c0f886f3053a 0x1840498257005e 0x1e3440b894b01aa) (w 0x5e415b831d0622 0xde4003810b01fa 0x10ac4c84007800e 0x186235894c805f)) (q (w 0x24e00384b710b1 0x1a06ac973000d 0x3f62d780e38892 0x268a081c093099a) (w 0x20dc4268ad30c6a 0x31c0038445086a 0x16bc20b85831096 0x40c3b2858110a2))))))))) (q (q (q (q (q (q (q (q (w 0xbcc04984cd00e2 0x42e2bf88568207 0x1e1c40f80d30f89 0x167c18e83110636) (w 0x212a085c10b05ea 0x132441b82370b06 0x1604428810b0eca 0x5e608187a70126)) (q (w 0x20dc0cdc445000d 0x16bc2c1884b046e 0x1e9c2c0885102f2 0x5e608587650206) (w 0x4626484390021 0x160447189cb10a1 0x213420e87110d6a 0x160c42580c70022))) (q (q (w 0x24c1e883cf00e2 0x42c3b281030f4e 0x19b41ba41eb8ff2 0x8dc2c0885083db) (w 0x7ac41b85831096 0x1e9c085876505c6 0x169a081c1790206 0x10ac02683a110de)) (q (w 0x11f442c410b89f6 0x1c3a0bcc107081e 0x11f420780e901d6 0x21340bc87f910b2) (w 0x254420b841f000e 0x1a2434788c30e02 0x40c42a810b0eca 0x3ae03883cd079e)))) (q (q (q (w 0x174c42b819f00c1 0x2164030c84d10a6 0x67c1ab41798b46 0xc944298ac3050e) (w 0x41c3fc80610e1e 0x213423e840f01d2 0x1bfc34c86f71186 0x1c4081885502f2)) (q (w 0x1c425885900c3 0x13ec20b841f084a 0x40c42a810b0eca 0x5e603883cd079e) (w 0x238c15d80b51219 0x215403885a70e06 0x6e40f641eb8206 0xf9407481eb038e))) (q (q (w 0x18420184090af6 0xf9c42c80070886 0xee439883d1079e 0x169c37b897f104a) (w 0x186081885500e2 0x3a4083870f0ff1 0x21644a78325110a 0x1844258ad3000e)) (q (w 0x11c37b88c312fe 0xe842d3839b0086 0x42c3b280eb02f2 0xf3c1e6807109f6) (w 0x215a023c10310aa 0x1634428852b0b12 0x107c51d884c80c3 0x23bc18885a11022))))) (q (q (q (q (w 0x174c56088590dd2 0x1c4030858910ae 0x215442984f5000e 0x144c37440618206) (w 0xda42c3885081d7 0xec380868f0736 0xf3c42984f500e2 0x40c42a8425079a)) (q (w 0x2042085c0611096 0x215c18888591476 0x1bdc4bf8acd0216 0x1c1e880710076) (w 0x212c212885309ea 0x186081885500c2 0x67c396830d1021 0x1843b285fd0f8a))) (q (q (w 0x11e00380470f4e 0x213422b80b50c89 0x16401e86fd025e 0xf441e782f1088e) (w 0x57c2c4884b10b2 0x25fc3038acc80c3 0x1843b2803b0dee 0x1c4294885309d2)) (q (w 0x40c42a809307a2 0x20dc2c4884b10b2 0xe1431c4061808e 0x18603088508217) (w 0x106c3b2803d1099 0x162442580610852 0x20dc081885510b2 0xe141d5403d808e)))) (q (q (q (w 0x161c01e800680c3 0x5e62318006807b 0x2b4a0f5c5891095 0x151c572841716c2) (w 0x2164294815f08c6 0x1e9c038885309ee 0x20dc00381eb007a 0x24c0818855008e)) (q (w 0x57e21f8006807b 0x1a0ccc199000d 0x10d400341eb8882 0x7c6221800683db) (w 0x1a124c46f000d 0x11b400341938326 0xbf623e8006853b 0x1a182c479000d))) (q (q (w 0x1204003433188f6 0xdd623f800686c3 0x1a1bcc489000d 0x123400343a187ba) (w 0xf7622380068787 0x1a201c433000d 0x10b40034409886e 0x67e0cf8006885b)) (q (w 0x1a219c461000d 0x11dc003443588ca 0x6360c68006886f 0x1a0d0c1a1000d) (w 0x125c003419d833a 0x10fe24780068873 0x1a220c491000d 0x125400344438926)))))) (q (q (q (q (q (w 0x111617d8974800f 0x2dba005c2df0015 0x1664020444789f2 0x104e27384128083) (w 0x7921cbc269072d 0x166c2be41e58b66 0x80e2cd82028893 0x10e2230c59d16c5)) (q (w 0x1f7a231c3dd033e 0x1a9a01ec03d0b16 0xbda1e7c3d1079e 0x1f7a17bc8a90aee) (w 0xbf439c43d18b0a 0x119e142855088cb 0x28622080a1087d 0x1c42e980eb0abd))) (q (q (w 0x1f7c42a852b09d2 0x16342c8858310a2 0xf442b83d3079a 0x119442c40eb90a6) (w 0x14ac274855e887f 0xf442b83d3079a 0x40e08183d0879b 0x215c1e785d310a5)) (q (w 0x212c0818855007a 0x100c5b243cf81d6 0xee41e78739070a 0xef4036807500e6) (w 0x163c3ef43cf90b2 0x11e1e78837008e 0x40c42a841b087d 0x1cc1dc80eb1096)))) (q (q (q (w 0x10341de806d00ea 0x109439c8837070a 0x1cc03684170836 0x212c1de83b900ea) (w 0x16a4081885501d6 0xf3427486e911de 0x11c42888530ba6 0x40c42a803d10ae)) (q (w 0xb644fe403d8126 0xe840d08006808f 0x1ce0c6807e80db 0x5c403ac5510b9d) (w 0xba41a983550532 0x3ae4ff87708127 0x1be2081c4290b51 0x174c2d480031666))) (q (q (w 0x5c61f3842909ee 0x3a404789c905a5 0x17c4024811d0242 0x1af421741218c86) (w 0xec61d083b085a7 0x169a1dcc0831499 0x24a401d43bd884a 0xf44e643cd818e)) (q (w 0xf4601e8978879f 0x17920e8c03d03a1 0xf44da43d3807a 0x119601e8a5a887f) (w 0x1da235c03d14fd 0xf43024077807a 0x11be01e869a88db 0x178a23bc03d0d7d))))) (q (q (q (q (w 0xf42eb4479807a 0xf0601e83c088f7 0x23ca23ec03d0a59 0xf4292447f807a) (w 0x6c601e81b08903 0x25a209ac03d0269 0xf44604489807a 0x123e01e8ab4891b)) (q (w 0x136a248c03d0d55 0xf41b14493807a 0x80e01e820286c7 0x276a24ac03d116d) (w 0xf40f24497807a 0x12de01e8b4483cb 0x148226dc03d16d1 0xf430044e7807a))) (q (q (w 0x13ee01e85f289f3 0x17da12ac03d04a9 0xf40b64513807a 0xdc601e837082db) (w 0x6c201ec03d0611 0x10dc00943098112 0x28dc4348877070a 0x4e21184290226)) (q (w 0x283a290c9ff1135 0x8f2009c0130da2 0x4e009889b0da2 0x26401280cf1465) (w 0x26dc16e898b020e 0x167c46f85208133 0x37c1758128847b 0x9406886d48a43)))) (q (q (q (w 0xb840cf840b0252 0x21a408382450696 0x212420f842510ee 0x105c11e80130eee) (w 0x34636885a2804b 0x1ddc31188770b2a 0x916012823d0026 0x167c122856501a1)) (q (w 0x2682068c88d09e2 0x67c09680550d26 0x21dc122c10705c2 0x9406888690836) (w 0x8f40098777082e 0x21dc204809881a3 0x26603885950fe2 0x67c04c86d10c31))) (q (q (w 0x4c3bb888d01a2 0x26436885a081a3 0x102e0098777033e 0x21dc20d858d10d1) (w 0x8f40098777048a 0x102c012841701a2 0xb740838918804b 0x2643f88877033a)) (q (w 0x9204cc0710b2a 0x108c42d4025874e 0x41e055893c81a3 0x8f60cd81ed070d) (w 0x1c941a981a10101 0xb760cf8354848b 0x1fa02bc0570471 0x6641ab423984fa))))))) (q (q (q (q (q (q (w 0xa2414683ce84fb 0x104c4e08a4f0382 0x2d421d3c1ff009a 0x15ac2b986c91162) (w 0x14ac45f870d0b8a 0x6340d0807e8817 0x14b618288688a4b 0x243a29dc58510c9)) (q (w 0xbac0c4452d8a5a 0x14b629688688a7b 0xb4a2a3c385142d 0x16dc29f42d385b2) (w 0x15662a885c88a9f 0x153a2b2c1a10441 0x3822a7c8f90b1e 0x5bc11c40e189d2))) (q (q (w 0x168c2cb87fa82df 0x3644cc423985b2 0xc5c0cc87888ad7 0x8e4296881306b6) (w 0x162c43385d301c2 0x10bc1a488688afb 0x15f420889ab0ff6 0x162c43385d30472)) (q (w 0x9642b540e181c2 0xa5c357800314c2 0xd6c17580028473 0x171422b82390332) (w 0x1be438483170f12 0x219c2d985d301c2 0x38629688130b16 0x199c130816f06b5)))) (q (q (q (w 0x77c17481430536 0xc5c3c480e10f52 0x219c29688130a9e 0xd4a070c8630b16) (w 0x38429d416f8aca 0x1044110835281c3 0x5a0efc18d0342 0x5e47c80e10b1e)) (q (w 0x295400f839904e9 0xa3c11784b30ad2 0x1b72070c52f0386 0xba41a98355031a) (w 0x190c48980e08473 0x7cc38186f90dd2 0x2a070c4e90b46 0xd6a0f9c6930342))) (q (q (w 0xcfc11086dd0342 0x9862cb80e084b3 0x16ba13ac3350471 0x21c10143498336) (w 0x14b60c9812e8733 0x1f1c18a838f1025 0x21a42c58867002e 0xebe0fa83ae802f)) (q (w 0x14ee17e81ed0819 0x153e06b80cd0da9 0xc022b2c19f025d 0x21da180c8b91226) (w 0x16544db82111316 0x161444f82ef0b26 0x15f636888a08ad7 0x15ac25d85998b16))))) (q (q (q (q (w 0x21a42c7888d09de 0x12ee2c2889f0b22 0x1e6405a845d07f5 0x16444348205167a) (w 0x2c1459f84b28b77 0xda42dd87d50a72 0x10942c7888d09de 0x161444f859110d2)) (q (w 0x16ee37c89131172 0xfcc2f3845b08dd 0x15dc24e80210172 0x2c1422dc4b30486) (w 0x10942778369095a 0x12ec2dd88ca8baf 0x16ee22e88ca8977 0x28822f1c59110d2))) (q (q (w 0xfcc1fd80b515c2 0x164443482ef0bc6 0x232a2f1c58f111a 0x223410287d50a72) (w 0x26342f145e58b1e 0x161444f85e50f32 0x263444f45e38ad6 0x1caa2f2c56b0b0a)) (q (w 0x1d442f284ad08b6 0x22342c88869106a 0x12ca22dc5e30b1e 0x163c44682ef15c2) (w 0x116c3cc898d01b2 0x15ac2c2889f0bc6 0x227c274889a88b7 0x178e2c7888d0b0a)))) (q (q (q (w 0x2b8445e445b88b6 0x179e295889a8bcb 0xf7442445f38bca 0xf8c24a45f78976) (w 0x2d44f283f50346 0x17ca2fec8350ea2 0x168437c891305de 0x161444f858f111a)) (q (w 0x17ce2f188cb0ad6 0x126c43b84910765 0x17f427183f50346 0x23142f980b513ca) (w 0x20d43a885a10dee 0xdb42b58585113e 0x21a42c7888d06de 0xd9444d85e30b22))) (q (q (w 0x68e25d884908b6 0xece2c28599113d 0x68a22dc0d90a59 0xecc22d87990b76) (w 0x164443482ef0bee 0x68e25d884900b2 0x227c2f183b30b41 0x22e437c856b0b0a)) (q (w 0x14fc49b41a38346 0x1f5459e829b13ca 0x163c18b8823063e 0x105c22d87990b6e) (w 0x12ec42480590346 0x1caa0d1c8cb05de 0x244c45c84e90a56 0x11742f3895a85df)))))) (q (q (q (q (q (w 0xece0d187770182 0x1b74150813703a9 0xa862bf889e826f 0x208c14d83150fa9) (w 0x1e640cc86e306b6 0x226c17485d30766 0x161444f858b1142 0x1be43688abc8767)) (q (w 0x22842c2889f0766 0xece578880b0b16 0x1ddc1d984291551 0x10cc43443b38346) (w 0x12ee2c8886888b7 0xac15f43b38766 0x2cc4fc86d50212 0xb3c106893d021a))) (q (q (w 0x163c0d1897b16fa 0x19dc1d982db065e 0xecc360858b1142 0x64c1ee84388057) (w 0x4260248b6c8167 0x29ba086c07113bd 0xa2c44d41a38392 0x8360fe84f1044e)) (q (w 0x4fc389805f03a9 0x50418341d5886a 0x361978015001a 0x22ac00ac36d0929) (w 0x2ab42e28573095a 0x7e4304414196ce 0x177c1b181bb055e 0x91c13682c685b7)))) (q (q (q (w 0x191c16d81a903f2 0x14dc1e0843f092a 0x1c245b389130282 0x3b40fc85d88353) (w 0x91e28c8a15058e 0xf4c1e786850061 0x158a018c0f301e2 0x7543cc426d8a9a)) (q (w 0xc4418e8b5f1046 0x84456242db8b6e 0x286c40f43b385be 0xd541108335053e) (w 0x2a9c3bf452d86b6 0x16ee2148abc8ad7 0xc2608d83090239 0xd4a2f1c1df0d21))) (q (q (w 0x2c0f9818d0dba 0xba43ab41f385be 0xa6437545f385d6 0x17f61758b428bef) (w 0x10122ffc0f30edd 0x20721f2c3e501ee 0x95e3c987cf04ae 0x18063ad83110ee9)) (q (w 0x18160ce83a1000d 0x171a303c3a100fd 0x94c0bc86098a82 0x18762168b648c1b) (w 0x108c438462390e2 0x18d612985408c4f 0xd6231cc437081d 0x15f444f4645833e))))) (q (q (q (q (w 0x1a26064891e8cdb 0x4b234bc4850db9 0x2a34dc05907ba 0x7c409746a1833e) (w 0x11dc23a46a7833e 0xdec50544758d6e 0x15c40ce83b1025a 0x27421c419d80fe)) (q (w 0x5e422143b1825e 0x207a355c3050ae3 0xc142e846b9861a 0x1a4c36e89f48ba3) (w 0xd6219cc2df0672 0x1cc1ac46bd8342 0xa7422040738d7a 0x228235ec19303e2))) (q (q (w 0xc6c3ad46bf804a 0xb8416c87590eea 0x1b0e2c487d28d83 0x16140cf852d0fa5) (w 0x1d643ea87d105ea 0x1f1a367c7d10afe 0x8dc3e346f38b06 0x161411b87ba8df7)) (q (w 0x1b3c2c187c70dfb 0xeaa386c7cd0fa2 0x193c0fa897f13de 0x31c07989cb147a) (w 0x28443e483e1083a 0x160400887c70f9a 0x1b3c08987d10b06 0x1c4603887bd0f36)))) (q (q (q (w 0x1f3450882550de5 0x1ef43cd86cf0e3a 0xbb43dd87c30e22 0x16043e882f305c6) (w 0x160438646f38fa2 0x1f342c186fa8e1b 0x1e6c36786f30b02 0x1f4417687bb05e6)) (q (w 0x1eea2d5c7d10b56 0x1bf436746f38b0a 0x66c3e181eb0f8e 0x1bca37dc7cd0fa2) (w 0x8f4367850f1702 0x1f1c1f0819b0f86 0x1f440f687c903d6 0x143e27d8b4c847b))) (q (q (w 0x8f43de85850f76 0x1f3429586fb0f36 0x105c3e786cf0e3a 0x1f1c1f0819b0f86) (w 0x1f440f687c903d6 0x1eea11ec7d10b02 0x1c343e846f38b1e 0x1f2429d87d48df7)) (q (w 0x1eec3e380c70566 0x131c36785850b06 0x1e6c28487cd099a 0x16ac11e85af0df6) (w 0x2b12159c7cf0fa2 0x1ef4188881f020e 0x1eec3e38a1104aa 0x1e6c3e685850b06)))))))) (q (q (q (q (q (q (q (w 0x1f0c28685070992 0x16ac11e85af0566 0x41e3e886cf0e3a 0x1f44083857f0fa5) (w 0x8f60ff810c820f 0x1f3a159c2870db5 0xc142e645098a56 0x1b3e36e80728b57)) (q (w 0xce236dc30512d9 0x1f5219cc2110996 0x177408346fb8db6 0x27e04f83528dfb) (w 0x28c302844f0871 0xf741aa835b0d26 0x17bc097444f833e 0xf7403e8055033a))) (q (q (w 0x182c48b405587c2 0x1c415d81b915da 0x181629187ce8bdf 0xf2a305c5310f9d) (w 0x1eec49385c3036a 0x1f3428f84cf0b1e 0x1be445c870311c6 0x1bec3de85970b4a)) (q (w 0x24ec08643cb820e 0x8c45281d10402 0x2c5c1fa83fb0aee 0x1c7449383110b86) (w 0x1f0430583c10cea 0x238c37b88c51186 0x169437c88b90e06 0x174c1e584dd0b2e)))) (q (q (q (w 0x1bec3de879b0a56 0x1f3437981070f9e 0x29ca267c7cf0a56 0xc2457f80ed0586) (w 0x136c23f80490212 0x16cc2a5831715f2 0xf04323871d055a 0x13dc3e084790c42)) (q (w 0x17c437b81dd1186 0x165c4ff87030c86 0xb0e08386fb0f7a 0xb0c1e0c38f0f7d) (w 0x1f3c26787d50c16 0x11e60cc835a8587 0x1dea161c6050585 0x22541fb44cf94c2))) (q (q (w 0x15ee2bd82af0562 0x239a302c2b1122d 0x23ac305c59709ca 0x742310c59709ca) (w 0x265c01180fb0402 0x24c42e184e307f6 0x184458f87bb054a 0x137446188b9087e)) (q (w 0x16941e586f70df2 0x165c3e0871d043a 0x14ac16186fb0f7a 0x14c429181070ba6) (w 0x265c57641d18f9e 0x10fc37989310b86 0x27fc27b86f91172 0x14c43e681d10f36))))) (q (q (q (q (w 0x1f3c29585d30a46 0x1ef42cb87c10e3a 0xcaa0e8c1070df6 0x87c27c8b2b0ce6) (w 0x2b428b80f50ac2 0x2b9c46183e30c0a 0xb0e0b383d081eb 0xf4c09880f515d9)) (q (w 0xb2c1928167060e 0x230c148821f058e 0x1f5207acae7054a 0x3d42b085430256) (w 0x24c42cb87c10e3a 0x41c37d87bd09ee 0x111c46a40f58f7e 0xb2c1cb816706e6))) (q (q (w 0x1a740ff89ad00d2 0x11ec2f784950cfe 0x165c3e0871d087e 0x6e40e282a51186) (w 0x1bec3de84f71262 0xc442de80f5020e 0x1bdc253858f0f76 0x1a64381864311c6)) (q (w 0x256c22c88b90dfe 0x165c3cd89ff0df2 0x41c2e986fb0f7a 0x4fc3df406983a2) (w 0x126c37782ad02a6 0x1e6c4ff86f70b62 0x41c37d87bd0b2e 0x3a405640f581b2)))) (q (q (q (w 0xbac0a981290262 0x3d421f84950af6 0xfa43dd83dd01b2 0xbbc58e8aad0f86) (w 0x1a43e68b11059a 0x13dc3e0871d0326 0x22e4489870311c6 0x11743bd845908ae)) (q (w 0x1e6c4ff86f912b6 0x174c37d87bd0b2e 0x29b2034c1d1020e 0x1bec3de87d5066a) (w 0x165c4ff86f712fe 0x5c408386fb0f7a 0x1dec03487590332 0x27fc37c895b08ba))) (q (q (w 0x1e6c0e885970ba6 0x1a608386fb0f7a 0x1f3a056c2870459 0xbc4371406980d2) (w 0x16dc50f87bf00d2 0x3d63dd831d0ef6 0x1b74087836102f9 0xcd41ab88fb16ba)) (q (w 0x1dec0cc80f50faa 0x1eec50f831d0f7e 0x3d603485b70df6 0x88418b86670ef5) (w 0xba413a82390f7e 0x1b7411880fe821f 0x3d408787d481ff 0x2d40f3406980d2)))))) (q (q (q (q (q (w 0xabc11140f580d2 0x1ef43e0871d055a 0x2b845a7410f8df6 0x1be448985e507e2) (w 0x1f3c29584e90b42 0xba407a87cd0dfa 0x41c37d87bd0b2e 0x125a07ac069016a)) (q (w 0x12b445585b90c0a 0x8aa098c4590932 0x125a00dc01b0042 0x177445e413f8606) (w 0x244c03483f10a12 0x1e6c27885a70df2 0x1bec3de859701ea 0x2d3c3e74171820e))) (q (q (w 0x169c37c891302e2 0x165c07a879b09e2 0x5c608386fb0f7a 0x4fe2bb83e3027d) (w 0x1dec05b8a610eb1 0xfcc22c845d092e 0x22e43e0871d027e 0x13c42d386f91226)) (q (w 0x1ef42cb80f50f36 0x840da81070df6 0x1d620bec06902e2 0x64e05b80b9099e) (w 0x1bba0dcc5b1087d 0x1d6406081b9021e 0x64c2ef82bf05d6 0x5f41f6836d0952)))) (q (q (q (w 0x5c40da80210376 0x1c7427885a70dee 0x1a405a85970f82 0x1ef407a879b056e) (w 0x3d658f81070df6 0xcd417880e704cd 0x2d418887bf0322 0x3243bd80c70eb2)) (q (w 0x41c07a87bb00d2 0x4341618a94821f 0x5c627b85970e16 0x8bc252851514a9) (w 0xf4c4d482910c5a 0x5f407c8a6a82fb 0x13dc37d87bd0b2e 0x17643078009020e))) (q (q (w 0x1f0438e85df0372 0x5a44af8a6a8013 0xa94004870f0656 0x1efc37d87bd066a) (w 0x177c33881070622 0x157a004c7c10e3a 0x14c42a68575042e 0x3e61dd84590dca)) (q (w 0x2424b83f10815 0x1c0c321897f01f2 0x1a6438489131172 0x31c37c84f70dfe) (w 0x7e42ef86e103fa 0x1bdc461831102e2 0x1e6c08385970b4a 0x1c7437d87bd021e))))) (q (q (q (q (w 0x1eec05d87c10196 0x5c40ff806901ea 0x165c2d286f71186 0x1e6c18886fb0f7a) (w 0x1c7407a87bb021e 0x1eec03482b9020e 0x17743e787d501ea 0x41c2128009820e)) (q (w 0x32e219844080d3 0xbf447484ff0dd6 0xe3417e840d0696 0x1f242158759082e) (w 0x1a43e38107083e 0x18a034c6c30faa 0x6440978027031e 0x109403487c6804f))) (q (q (w 0x41c20b80270f86 0x9e3dd82eb14c2 0x1f1c07a858b0fa5 0x3643dd80270b22) (w 0x41c00484290eb2 0x16443e340098f76 0x28b2004c7bb0012 0xd84303402792ca)) (q (w 0x18e29284410872 0x6ec16586c70061 0x91c2ec851904e6 0x29ec59c837f0d06) (w 0x13c42cb81ff1082 0x3d61ee856480d3 0xbf45ae806d0441 0x11a430440f98806)))) (q (q (q (w 0x43e0bc814e820f 0x1dea0a7c5f70e59 0x2618b83110012 0xf020b8c48d0595) (w 0x1f5408787d30012 0x43e21686388013 0x22e421580c71621 0x2a020bec48b0df2)) (q (w 0x169c37c89131172 0x5f20c7c42509de 0x41a0bec42b091e 0x1c45c541078b0e) (w 0x71618785548327 0xa6c4f3848306b5 0x162c3be830d0012 0x16243c441d185e2))) (q (q (w 0x238c3c1871502fa 0x25ac37c88b90e06 0x3cc07c878a83fb 0x17c40fe87850236) (w 0x31c4b587030852 0x132c02b41fd8b2e 0xb1c04381f50406 0x1e141ab83250442)) (q (w 0x6d40fe817d02fe 0xa6c2c48789079a 0x1c5418680c30012 0xab42cb84e90f06) (w 0x1d5437c88b91186 0x238c37b879903a2 0x7cc3bf896b0e06 0xd6c19f86dc80af))))))) (q (q (q (w 0x162c3be40c386aa 0x15e3c7805703a3 0xc5400485e30f31 0xc5400441fd85d2) (w 0x1e5c0fe84448407 0x5bc061405780ae 0x5be17987990d76 0x12641b4836d0921)) (q (w 0x15c0b7879483fb 0x85e17582dc80af 0x28d40bb827900fd 0xd4a0bbc35506b6) (w 0x30c375833d0532 0xb8c2d7421f85e2 0xb3c14185508447 0xb8c3f8833b1242))) (w 0x111c223034e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544757697216916351233681203241),(2,990879889489035411),(3,122060287901856),(4,1409068),(5,12282306720),(6,12550856851),(8,75263565276285953167786086),(9,13873095526462532165657),(10,2150185507567232326503248452173828),(11,14228562004),(13,10920940888539839766533),(18,1693493106257633321),(19,402938189412703410889899835394244791697424),(21,17047134377),(23,13872496543862593495065),(24,267898183850559455327238934565401592238895234302394372),(25,24483551959483569500528649),(27,35667370430758766072111111),(29,13872496543862660702233),(30,19084571758758270682614641694977905835263664324606275570835462),(31,299617156803692288304012959785),(32,1693419987257712713),(35,17114259637),(37,50779016958413228938289205),(39,9740205143287027277828),(40,9740205152083120300036),(42,3813890246368334787164572014708374904375009365),(43,8412476491718071902236),(45,900812294115631236),(46,900812294652502148),(48,1044953324540182630),(49,1148538865755693230),(51,10920972448372451778596),(52,2194765611098959631999663781142547876599447844327285374980),(54,122060287844497),(55,13134563722822712401961),(56,974901),(57,104465954111662),(58,1148539963522269287),(59,1823983139865886726),(60,17114292336),(63,11678236816),(64,12819325072),(66,140200081883280),(69,89618587189301),(72,84628054184642345204613125),(73,1148522370732204135),(76,1144014920934695031),(79,104465954037911),(80,122060556402833),(85,842274297670328471),(86,10921269685947455553544),(89,990906280720965785),(94,84628054184646193965113349),(97,140200081957024),(101,122060287942816),(104,7896161293195117494297),(105,102816686645405),(106,16711753897),(112,316949224417041256591032426537),(113,16711884953),(115,995364245246484533),(117,113644635416990031920046104),(119,31240913380765589101129951235070679341565734862852),(122,905324690440093832),(124,17114521801),(125,6288235307460345269194200354848786),(126,136904768422041),(127,4624845005068351835708890711007379),(128,140202162372752),(129,13872528070709319737369),(130,999917878961758361),(131,16979951773),(132,89464680084040121072164881),(133,118761685852262),(134,1396146124611698710),(135,14430150806),(136,963870386419851410),(138,113945612425733335698423846),(144,8782738975627823879986247888961553),(149,17114710203),(152,309075810028831225529012324760200451365570206348156934),(153,99513923346473),(154,14610105065593773359110),(155,102816216850589),(157,97318390276254),(159,484582861792471199642805066482365614833668),(160,34714633593499625999969099989949468020245004435462),(161,104465752760489),(164,140200283406512),(165,99517413400709),(166,837725059920863261),(167,102816216850585),(171,2454463747326441799827081155461145),(174,98964436025403),(175,14564368585),(176,10330573032681254363144),(178,94905178111042243969409047),(181,12550856873),(182,56494238589367620699950238495420882950),(183,136900540334108),(184,421969742433676744562126997497282730000388),(185,16710795316),(187,9371783760142428012695),(188,2072797),(189,14765514911),(190,31060344272758534722626517814175236600391832641542),(192,84628054184644544429211665),(195,1139513520800637076),(196,102816686645401),(197,140202229817494),(198,1319071),(199,299617156803692288304013148213),(201,13872496525718638207017),(203,435807185773686822543255314485),(204,1319069),(205,16711885001),(206,3813721466314585450027895774428357360328826965),(207,1319065),(208,1319057),(209,89464348029135995418124293),(210,10847144907794593128457),(211,9187527986383426224180),(212,171559418097770752670808474860708755221857489365736223147762434052),(213,124825317342716425280978979),(214,8560181062994285076582),(215,8707700969090300878988),(216,1697249090063535570950),(220,1783494180170465346),(226,125356808249373),(232,139098690322460),(234,12550774941),(235,815244452360765552),(238,3383611),(239,140200081989793),(242,841836404430021536007577632788),(243,125906229469332),(245,16711885013),(246,16711885015),(247,1026915284316102803),(248,14564368537),(249,1499305),(251,131403519107230),(254,3991987215448883090003042157713701515154210820),(257,11543748667),(258,815246651652546713),(259,10847144912193109418018),(260,102763306898245296610058260),(261,92919941062758),(262,732937274511057611332675510308),(263,96218610196582),(264,100616656707686),(265,127554489729095),(266,100617059360870),(267,12752167065),(268,819750800968704103),(269,140203706007647),(271,17114144921),(272,17114325136),(273,9187451426844262858804),(282,544757697216952384430357348476),(283,3726625148993387438105),(284,12752167081),(285,60755311598653848641806438),(286,11437445226701668032534),(287,8560194570494699405465),(288,12544348967910376710169),(289,13134568228071808999492),(290,102816686669997),(292,16980353181),(295,911187040011044241652587012137),(298,17115859179572330054997606062190960646),(299,8117364591142791118876),(300,140200551841961),(301,1148513023473991824),(304,316949224232519763310613471273),(305,3514709),(310,61151911447828160451754000649919266862),(315,89464680084046718611824678),(317,2109598406346506581414622848909320),(318,12752126109),(319,17114292327),(320,105015105847459),(330,101167352119440),(334,14832803997),(336,17047724152),(340,14647012061241271173124),(341,12550856861),(345,855785095948378161),(346,101165808476311),(354,1396149973036613654),(358,107599010140682712871411717),(361,100617462063261),(362,299617156656059788919784898580),(365,17046675509),(370,1121506270660337766),(371,9187528005630316191846),(379,153825576535827972325979755803914363519044),(382,17114587351),(384,1032474637598514425730978979908),(386,2089183),(388,5679292580373135801960805626445830),(403,7221379650771432515789579843346473),(406,217903139613466025860607934472),(408,1826975),(409,842273747243368601),(412,905328540744228966),(416,102816619552941),(417,140200283398247),(418,126946029179726178468823088),(419,1148519072331587753),(420,136904768561336),(421,13423403111),(430,1603340847951945795),(431,13208400242012188368963),(432,17114587295),(433,3726688201035088969732),(435,12819325040),(440,27038940019215711862439869974381233780620670418950),(441,11953940561512800755716),(442,14967038111),(443,125357748953229),(444,14967087313),(447,179226167279687),(448,179227241021511),(449,6653437523476615024646991385231368),(450,118210990497894),(451,14362935495),(452,14362927207),(453,130857454583910),(455,2089147),(460,6287906010875685696251216376569860),(462,2393542236975084175330592359088136),(463,2190757759251544686370865824809028),(464,14027399313),(466,316949828990609012000148881444),(467,49183545469678380495379195807093956631),(468,17114259609),(469,127556637737062),(471,130857453797415),(472,66498889900994749770399889),(473,102816619503718),(474,104465350107296),(476,97318323159199),(478,13872496543862660702281),(479,107599010100150317097525289),(481,14832836817),(483,13134550210374026240036),(484,100616119722086),(486,299617156656046260526568996889),(487,163424709612943488351884935172),(488,34154478955102280763031558),(489,1783450743219552262),(493,1513254010118275088),(494,14564270233),(498,103367511432038939214929939),(501,900812295524974729),(503,17114579088),(513,14564384969),(516,14564384921),(517,316950433453541335663001280548),(520,11879686302),(521,89464311009554755215458329),(534,14564384981),(535,101167352094880),(536,36573991003988746660323369),(537,1810645),(538,1810589),(539,1827031),(540,120960776274080),(542,495233748711197223085636001940),(544,122060556402848),(545,122060556337312),(546,138550545973307),(547,10920981438528873611281),(548,302088503152099492075334344726),(549,108203214796077944535818278),(551,110513268121753),(552,139654888595501),(557,17047461972),(559,84628054382809525573066757),(560,3813592142563889999606603900427650984375795716),(561,120960239345817),(562,163424709428498565612926271492),(563,16040583271),(565,51343216404663848929828644010869293062),(566,1841997538375368710),(567,224307486228546),(568,74960411398609118300471448),(570,6896281737245131670415812564598804),(571,216061149020226),(572,12349472925),(573,213862125764674),(574,973128469445687188617907683364),(575,32039338422149743168847878),(576,51509978324425546537373823031492870148),(578,17114316959),(579,302086991478316143573624832025),(580,2324550987356571828230),(581,13872496543862459277337),(582,163424709428498568361369796612),(583,3791545930403809003447281160631158989213868038),(585,51509349569727833335590680667038547972),(586,32039338422143145293692932),(587,484582861792471196922168561006293991604228),(593,7261870238004513334668136271986729),(602,14499591243684718878724),(603,421969742433686649593598532539770254524420),(604,130855172620390),(605,17047134292),(609,4203851097823481878875399682963338270123171846),(610,131407277252710),(611,136904835653801),(612,136904835670118),(613,128106594902118),(614,136904835407974),(616,1049464070926041191),(618,279805582444985181619504783385),(620,32644797613785568709779494),(621,279806488216918093520376676358),(623,6862968011074758123653),(625,12544330956260780974100),(627,1783487582161379394),(636,14794797680813739851782),(637,844301706370777174356961468422),(638,125357748330601),(639,140203772993638),(640,972895730502123622),(641,1148545460073734246),(642,100615582777446),(647,16783288514256943777325671297853890566),(649,28319894875150207070679122471971175489453024133124),(652,14499438109751106387972),(653,4169428086949006385193),(654,17114570855),(656,7969952806079697199254),(658,1425569),(660,17114194022),(662,9408668238890092437624),(666,89464347821974261319671843),(669,140204444410054),(670,102816485318809),(675,995414279334731878),(677,11437512782895235981337),(679,1144003376331301013),(683,6003873050681486289870832510771236),(684,140202632134759),(693,101167284011036),(696,139103120785568),(702,139654889218169),(716,139650124488825),(725,2089150),(726,6678423984951788412956),(733,13872528070708044423193),(744,17114710206),(746,14351864145614343290884),(747,59157542131308132142980326755477463046),(748,14499438098204019703812),(749,89464680084042320296747013),(751,14647012050793696116740),(752,3456776133339972999802994985281808532812906500),(754,3969783123237290248107962421432676376237539416),(755,139646366228581),(756,272378244514438206082985115689),(757,109959283810345),(758,3481897),(760,3547417),(761,101716972601368),(764,2760969),(765,26599504347338682325344261),(766,855783446815154329),(767,316949223531484943365775482905),(768,1135006072344895512),(769,212947450041573385342862540804),(773,108203325463027739284398121),(774,16980410413),(776,3252503),(778,36573991008492346287743012),(779,96768365928601),(780,113643749955258444944179241),(781,3514649),(782,140202162692294),(783,1071982616738316390),(784,36574064790963392231170089),(785,1148535016256307286),(786,770025001708277362223801901076),(787,963836848227688473),(788,855785096552456294),(790,15385134061506068627506),(791,3481929),(793,3252517),(794,15906668589),(795,3186983),(797,1328622920084013102),(800,257507548283359593711190442004),(801,3547433),(802,104465954111641),(804,2393542227302386202213211216969736),(806,14905473641656705450000),(808,316950433453518819314602049624),(811,36574359961388218787110948),(812,101166412464273),(816,3547447),(817,125352446599209),(820,911162558709727164258098479149),(821,3350845),(822,139654890193025),(827,139650460254333),(828,13134568225872584024105),(830,126033911292098154030465044),(831,3252549),(832,59489240908062784699889769356160589865),(834,3252551),(836,2292162375397847256624197068423197),(838,3481959),(839,3514697),(840,140200081989792),(841,12819292304),(842,12618104422856315822087),(843,140200484675753),(844,3481969),(845,7416419872882147139734),(848,12282306713),(851,959367885968539784),(853,140204712788128),(855,11678261405),(857,3514711),(859,12544182333624451440660),(860,102262634881069),(862,122060086157465),(863,1693493114780459049),(864,1135008823205265432),(867,6003892859837550505253113956696081),(868,13872514559911377379429),(869,4722911477805097984036),(871,855785095948476574),(872,139646634795129),(874,139648849559684),(876,1026909785281298532),(877,2089143),(878,11879653534),(881,102816686612637),(882,114852675792889672456904781),(883,126034501659974905887039529),(885,11678261401),(886,428378336612154926264685862965),(888,1134996176338190460),(890,89070240825456),(898,12617996332616766644249),(899,38690090668519285766406164),(900,3416445),(901,1396149973036736550),(903,1396149973036736534),(907,8412471988114417819676),(911,14832591018),(913,102816149741721),(914,102816686645408),(915,102816619536537),(917,7221379650771543236786418746949652),(919,8322482288),(922,107599010140683813456879657),(923,8560118005452541960325),(968,963853891261898837),(984,138553834045524),(1012,89464680070535919931039782),(1018,118780098020886115820675078),(1025,13134644787066249257001),(1039,12483231802),(1056,13208364209366676987945),(1072,17114521783),(1095,102262970974261),(1096,4464575992130372706340),(1097,17047527548),(1105,846844682090604492249562013718),(1106,108203030288100962167349295),(1110,3416373),(1114,93696104843582412627001375),(1116,3416405),(1117,3481957),(1119,127244054745455832122859556),(1121,3383607),(1122,3383655),(1123,8322318388),(1125,17047134332),(1126,36573732681992429199761428),(1128,14020102025498287956060),(1131,886458763938104537794700689430),(1132,3088665),(1133,107599010140682713744089156),(1134,7896107249999589056584),(1136,7708197101385844351988185783042116),(1137,3547445),(1138,963880281621602393),(1139,886400735498763035597200613417),(1147,11474343214599618478088),(1154,97318121373740),(1156,2454463749140420897130723569901606),(1157,12544330953511867547668),(1159,17114579131),(1160,17114292378),(1161,3416421),(1166,125906564653101),(1167,279804977465557526442846486548),(1168,17114710199),(1170,170428463505415),(1171,1387138925356941332),(1174,3088681),(1175,103366957998189880329822233),(1179,8707705475438841536675),(1186,8322482228),(1187,12550791341),(1192,13872496543861586862121),(1195,104466155413667),(1197,1032480683002407275170045272084),(1199,12618117933655130808342),(1200,17047609531),(1201,1135023666812846133),(1205,206718655995932),(1206,17114579127),(1207,1148536114761867417),(1211,702632468759388188),(1215,3383639),(1219,11437445230550093021225),(1223,299617156803705809000379121700),(1226,102761941677051505598177305),(1229,84628054328766330044620820),(1231,107599010140683813457141833),(1233,12544240881519320178708),(1234,7221379649562506678158901750562836),(1235,13134590743870720811049),(1236,10256772556582583205911),(1237,1693423836756508727),(1241,886458763938104537795170590761),(1243,139650191532151),(1244,4464580490782332067860),(1247,1400686012485402712),(1248,89464311009550906924777497),(1251,11437373172956055093273),(1253,11363649243207575085076),(1256,963872583227981877),(1257,11363649259700249575429),(1259,102262634881053),(1260,101167217803285),(1262,7951551351285401217082552576704534),(1264,32644797613767974040444964),(1266,1144013822027309205),(1268,114852675792889671651598413),(1269,963836848227688533),(1270,84628054247692739853574152),(1272,113643749955255696165109847),(1275,36573843380488864300179485),(1278,17114267831),(1279,13872514559911377379369),(1281,125352715067437),(1282,103367511405016791560798230),(1289,140200283340960),(1291,121510532145350),(1292,101165808410761),(1293,98967590248507),(1296,107598235323379625314517013),(1297,117659958976631),(1298,13134626775416653520932),(1299,124826092412248034099478578),(1301,11437445230550093045801),(1304,102265051390005),(1308,74960116241694540334104728),(1315,117659959255191),(1317,89464237222574612355031048),(1319,89464347821972611783745544),(1321,93998336303003415255498774),(1322,111225898279994892218408969),(1323,102762089264516543759458309),(1324,16711122996),(1326,846844688030451579284428832793),(1327,2150098839976533167854894152990724),(1328,99516809453721),(1329,107598567364772951415431204),(1331,13872514559911041343529),(1332,128457186454244464937205808),(1336,954873080286224409),(1340,16979525732),(1342,1071974373085733030),(1345,107598382910851810972770345),(1348,17114579007),(1349,31133566412661804620914708),(1350,1261056275853246471),(1352,1337635617702215768),(1356,17114316911),(1357,13134590746069945851940),(1358,7822230220408129495172),(1361,12349341745),(1364,17047134328),(1366,13134568226422339739683),(1367,139649252008041),(1368,562205623273948927328412147479558953918485),(1369,15237830327094399754299),(1371,17047724132),(1372,10921269685947455553572),(1373,114852675792889672457035868),(1374,1693423836756377655),(1375,11695532999000167858180),(1378,102816686727334),(1380,4381530368342878032642343640907921),(1381,10920940892388331929605),(1383,9371423412789482602512),(1384,10330573032681254363156),(1386,93701159931524692765384726),(1387,84628054220671142089334792),(1388,819754096349077556),(1389,89464347776934416151093256),(1390,12147621988),(1391,6937054557281139471574780321914962),(1393,12751994929),(1396,16979460148),(1397,1513254009849815056),(1398,119988322805682997972582406),(1400,17047134308),(1401,140200082071702),(1402,10920981453922304860198),(1403,140200014946470),(1404,11437512782895236112425),(1406,140200014946464),(1408,138550612820068),(1409,89464348029139843910148101),(1410,7221379654700699738004498948890644),(1411,881516071130456509336536031252),(1413,11437445230550361497641),(1414,17114292394),(1415,99516003680280),(1417,1032473428561955796012945801221),(1418,2596457950851226167821371431362580),(1419,12544200349672429264915),(1420,1032473428561955796012945842181),(1421,102762089264516544363667481),(1425,16980353052),(1427,11437373172956055117849),(1429,1396170314471628838),(1430,15385071002865149321257),(1431,1032487029973717286405496569941),(1434,1117018063188656233),(1436,11437512780695071825939),(1440,11437445230550092947478),(1444,136899667329052),(1445,911162558709727164254541455369),(1448,107598567396306946577735716),(1451,9298122851643283415063),(1452,89464348029142593159110664),(1453,104465887043750),(1454,17114521790),(1459,14020102025498220863580),(1464,13872496543862660718617),(1467,139654957080604),(1473,623990696393527666154492207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f74118c0f90fe1 0x196c36984a2848f 0x166c2d982ad0c5a 0x9fc40f42678932) (w 0x5cc1f087f104ce 0x1e74269859f128a 0x16bc28387e70a1a 0x16bc0d382470fc6)) (q (w 0x91e11187d70fba 0x9f2133c06d07dd 0x207c1db83350136 0xfcc3be84b706ca) (w 0x22e458c8241162e 0x1ad435880870cc2 0xd841bc870500fe 0x18c22b826708e6))) (q (q (w 0xf842ce80f309da 0x1f8c3f38529083a 0x1fc4008858102e6 0x1f6c2cf81a714b2) (w 0x88c3eb87eb0fba 0xbcc3ce82f50eb6 0xab419041a7848e 0x3cc1f082410892)) (q (w 0x19940dc80f90fc6 0x1f6c3908b170bbe 0x2ab458c88b90a36 0x126448984ad06da) (w 0x96a0dcc4e10a56 0x1df403e80830332 0x2422b845d00c6 0x150c0188ad480fb)))) (q (q (q (w 0x210445281090346 0x166c32d86d30c7e 0x9d624c84e103fe 0x6e420e80f90fc5) (w 0x1f43f841b98fe2 0x6e413a87f080fb 0x1f743ed872100fa 0x1f5c28d82f50eb6)) (q (w 0xbcc3ce81a70446 0x29640b987eb048e 0x69e34283d280fb 0x1f603e85810fcd) (w 0x1fc20dcc8030011 0x251417a819f0a5a 0x2c2c3ec42238b3e 0xb2415687d8848f))) (q (q (w 0xf3a13ac325066a 0x231447388d70942 0x9e60ff859b1186 0x11cc14cc3d50885) (w 0x25fc34784050746 0x116424b86c50d9a 0xda41f083f308ae 0xf642bc81708587)) (q (w 0x47c1d188db02c6 0x17c431788bb080a 0x1a9435686a912fe 0x3043be81990586) (w 0x13419680c5016e 0x3cc1f087db0e42 0x58e1b484eb0b3a 0x173428183610d9d))))) (q (q (q (q (w 0x1f9a0b8c4cd05e6 0x5c43ce858102c6 0x7ac3f084170fd6 0x167413a819b0fba) (w 0x5c60f687e301e6 0x1604489899f0fcd 0x1fac0b8892f0d62 0x66c3ee81eb0fc2)) (q (w 0xd8a0b8c1ed0fc6 0x236c06280b708b2 0x22e448989a307e6 0x5c213ac36907c2) (w 0x1f9c52c82750cb6 0x105c3f587210b02 0x66c3ee81eb0fc2 0x1f5a0b8c1ed0fc6))) (q (q (w 0x13120b8c1710db6 0x1f9c29581f509b2 0x25142d782cf1242 0x167c171833b0b02) (w 0xb0e0b8807d0fd6 0x16043f382751289 0x167c390892f0d62 0x5c403e84210fd6)) (q (w 0x58a167c2c30fae 0x9d43ce81638cb6 0x1c842d78945099a 0x1f421087eb0b3e) (w 0x16043f382c30fae 0x58a167c171059e 0x2964210872104ea 0x1f9c16782f30f3a)))) (q (q (q (w 0x1fac16187d70b02 0x47a0b1c17100fa 0x58c0b9411f828a 0xda429582f6828b) (w 0x14ec3f3837b09d6 0x115c1ea8581128a 0x8840d080a1000e 0x160c3f084270b9a)) (q (w 0x1f43f5859f05fa 0x1f60a287e302e2 0x1f603e82230eb5 0x4fa0a2c13f07e5) (w 0xe8c34589131632 0x13cc213836904f6 0x2c640a24163809a 0x109c1b488b91226))) (q (q (w 0x1f43f8414589e6 0x5ce217800882e3 0x1f7421182310fc5 0x88e0b887ed0856) (w 0x125405b8ad10611 0x1c2458c89e908ba 0x9ee37b89aa8463 0x1fba161c69700e5)) (q (w 0x14cc2b042cf862a 0x2bac2b142dd8ba6 0xa2c2a4869d1382 0x2ab425683cf0baa) (w 0x126407680350a56 0x7fc27681a30212 0x31c20e839c85df 0xc1413342f781e6)))))) (q (q (q (q (q (w 0x271c20e8a5284cf 0x472181c3e101e6 0x277208ec0f3083a 0x2062183c0f30fea) (w 0xc6c004831103aa 0xd8e18e832d8f1e 0x78e28581e3047d 0xef211fc3dd00d9)) (q (w 0xe14206437989ea 0xce619c8628872f 0xa0c3f4852515c5 0x257c07482d703ea) (w 0x1bdc381897f0c86 0x13a403887570b4e 0x24843b885870eda 0x1da44b684730676))) (q (q (w 0x1dcc3bb88610f22 0xa0e2c487670afe 0xa0c16f83470585 0xa0e3ad87770676) (w 0x284161c3a10899 0x15fc1ff81790d56 0xa1429282210b12 0xb5e18285cd0b92)) (q (w 0xda41cd83d50ae1 0x10543b1841706f6 0xb5c3b480f9081e 0xc9429282c901d2) (w 0xc142e485cd050a 0x1bdc38088c30d1e 0x13a42c4876700e2 0x1dcc3b885870eda)))) (q (q (q (w 0x1d8a16bc2a50afe 0x169c3c8842501f2 0x16243b3807105ae 0x1dc42c3876d09d2) (w 0x110216bc57f0ee6 0xb5c3bb4347886e 0x162c3ad82830eba 0x96612c82388507)) (q (w 0x3aa16bc28f0cd1 0x165c42088c50dee 0x3ae58782830eea 0x1d521cdc2830ee9) (w 0xc743af800901a6 0x87417c86010636 0x1dd43ad82c10b3e 0xd8a069c28301d6))) (q (q (w 0x168c37b88c51082 0x221a075c4e50b2e 0x221a1b1c8c51082 0x16fc1b186c50cf2) (w 0x180a075c0eb0ba6 0x8aa1b1c9c11596 0x176416581bb0232 0xe41bf86830a32)) (q (w 0x5a08cc1a31672 0x68e21482230b22 0x221c06984990c42 0x51c32840eb81d6) (w 0x8c1d181830aba 0xdfc115842b1336 0x18ac34280450036 0xa2c27c83d3079e))))) (q (q (q (q (w 0x1d0407980f106c6 0x235c26081090942 0x2ce41af860b1082 0x23142f886430d1e) (w 0x1bdc38187011186 0x165c07585d313fe 0x3ae06981ff09ca 0x10ac01788d90179)) (q (w 0xd5c1bf878f02fe 0xf4c1e7868504fa 0x20b4143828b0522 0x2cac19284a10e82) (w 0x15e416580f101e6 0x2232017c59703fe 0x1bfc01d885f0c3a 0x21b401783630bda))) (q (q (w 0x165c59c82cb01e6 0x1d0441681ff09ca 0xbe1bd84a10af2 0x2234211861d10d9) (w 0x1bdc01d85a710be 0x165c1bd802f1186 0x3cc436402f89ca 0xc943308b5d0596)) (q (w 0x13042f4888d0dae 0x13942cb8579005e 0x165c5b8402f83fe 0x217a0a3c8c50dee) (w 0x231437b803b0b12 0x165c445802f0c16 0x3e4538402f89ca 0x16240c1c85b10d2)))) (q (q (q (w 0x3e435f41bb8852 0x1bdc0dd884710ea 0x188446281470856 0x139401784991082) (w 0x13942cb85a6805f 0x21040178886873b 0xede06980eb118a 0x34c01785891131)) (q (w 0x45c54543bb81d6 0x209c3f08119021a 0x1b5c33083bb002e 0x10ac21188871082) (w 0x18f437b803b073a 0x165c075802f076e 0xbe06981ff09ca 0x3ae214858d10c5))) (q (q (w 0x45e27285971521 0xba08cc0f91135 0xede44c839d8b0e 0xdfc078828b034d) (w 0x235c250803906c6 0x2ce41af860b0982 0x4242cb88c3118a 0x11fa0d3c4e503fe)) (q (w 0x8c1c183bb87ae 0xa2c1e982790d0a 0x2704209849f01e2 0x1a3c30588d7009a) (w 0x1c0446188c5034e 0x7fc08b81090dee 0x1d342d384e501a6 0x13942cb839d1066))))))) (q (q (q (q (q (q (w 0x16340c14383876e 0x34c1c18429005e 0x8c1dd83a28307 0x2704209828b04f2) (w 0x3c424f842b009a 0x182c08481a7006a 0x190c34788d706be 0x1c0c38088c3118a)) (q (w 0x13942cb89ff0dee 0x1dc32641a783fe 0x18c415c81d280ef 0x23c4cd801b0baa) (w 0x139420983a700ee 0xd432185f103fe 0x2b5a13cc26901e2 0x176423680450036))) (q (q (w 0x9e41bf86830d0e 0xd8c13480f10be2 0x13940ff8643006a 0x13044d984a101d6) (w 0x2ce446b835f0c16 0x1bdc38188c3118a 0x129c0ff84e50b2e 0x34c0c181a7005e)) (q (w 0xd2c07c8388805f 0x4c01d88630c46 0x165c0c181a7005e 0x235a017c0d309ca) (w 0x3cc2118147137e 0xbc0ff84e50b2e 0x6d455c402f81a6 0x168a01aca610bfa)))) (q (q (q (w 0x13942cb88c30dee 0x3ae462827a81a7 0x51e06984e51366 0x1f820c1c01b0a25) (w 0x27dc3c741a7802e 0x102134c4570492 0x1f74020c37d022a 0x224442d41158fc6)) (q (w 0x12c2c3888684f3 0x2ba410e858910c6 0x1394075884084f7 0x190c0c189ca8707) (w 0x71c36b88e30cc2 0x22620c1c1ff1082 0x18c44d427b84f6 0x28ac1928357052e))) (q (q (w 0xc6c37b80091186 0x165c20d80e70b4e 0x1004260438989ca 0xe7646188c5021a) (w 0x1d140c1858d110d 0x44c2cb81ff0082 0x218a1dbc4e5005e 0xf740cf83b70712)) (q (w 0x7fc020802f1086 0x9ec438859709ca 0x244c34881b88713 0x21041c186d30da2) (w 0x9ec3f5888705d6 0x6e6017819f0712 0x2d406c82090f25 0x22e416580e90252))))) (q (q (q (q (w 0x1bdc37c85791186 0x218c20d85a70c42 0x1fac1ee82eb0b1a 0x13940ff80411086) (w 0x6e4017819f0b2e 0x6e6438838904f6 0x9ee2c6858f0fc1 0x9ec3f382eb0c89)) (q (w 0x177c00d80231216 0xe0c01780f715da 0xd7c37c88b9064a 0xa1c115860b0942) (w 0x235c0b3829107a6 0xa2c2e9814701a6 0xe43818643045a 0x27fc37b88c50982))) (q (q (w 0x165c27281ff0372 0x65c2c6885a8037 0x21b407d800103a6 0xf4c30986330036) (w 0xa4427c828b0012 0x8ac1168287051e 0x182c25085790706 0x34c46b81670072)) (q (w 0x190c37b88c50982 0x51c2cb89ff0e06 0x7fc08981b90ba6 0x6017819f09ca) (w 0x216c49385910fc5 0xe442b382d5044a 0x238c2e983950726 0x27fc37f86990e06)))) (q (q (q (w 0xa445a5401b8b2e 0xf6c2fc80268047 0x15842b385310726 0x1942013c5d30046) (w 0x174c2ae83db078a 0x157c29884da81ef 0xd7c1bf840101ee 0x1a8c343860b093e)) (q (w 0x190c013828b08da 0xe401781130e06 0x1bfc34c80230982 0x1bdc46288d702ce) (w 0x7fc272859713fe 0x8e2e9814701a6 0xdf407d80a90035 0x9c27c86130046))) (q (q (w 0x15dc01c81670002 0x182c26088d70af2 0x1bfc46286430d32 0x34c0a386f70e06) (w 0x13942cb85d313fe 0x6e4017811303fe 0x6e2c3886c8003 0x1bfc2d1402390ea)) (q (w 0x9e27285970bda 0x22841108305047d 0x106c42f40a9908e 0x1bdc0c185a70046) (w 0x28ac2f488c30072 0x44c2728597054a 0x188207bc001005e 0x1f843f3841b0932)))))) (q (q (q (q (q (w 0x162407b87e301f7 0xc9417580a90b0e 0xbc0cf835706b6 0x9e20e9c2870002) (w 0x1040118589038e 0xbac08a422589ca 0x1394112819f06b6 0xbac3484225871a)) (q (w 0x894020887484f3 0x13942cb828703a6 0x74e000802f03fe 0x10441a6836100e9) (w 0x1d60cf8691052e 0x10403a80a906ad 0x21d4272859703fe 0xbc000819f1142))) (q (q (w 0x18f41ce811680eb 0x7fc272859704ee 0xcfc1dc80728153 0x242442340738106) (w 0x20e0f883dd10ce 0x219c116841b022d 0x4a409680df0086 0x1fbc175819f03a6)) (q (w 0x6e403a80090152 0xbc00088750106 0x8962cb84e503fe 0xab402188f70595) (w 0x24440678821025e 0x8940748a470222 0x1fbc17580730106 0x67c03a80090152)))) (q (q (q (w 0x165c16088751142 0xbc0ff84e5043a 0x1d60e981b90002 0x100446b40838b16) (w 0x45c46188c50982 0x7fc27285970c7a 0x4b4057812e822f 0x60c2c3883e815f)) (q (w 0x7fc1ee81150082 0x74c01b802f0226 0x45603a84e50b2e 0x10c08a819f015d) (w 0x7fc0418117045a 0x20e27281d3005e 0x23144d9832506a9 0x67c272863d1186))) (q (q (w 0x230c2f04225805e 0x188437b85790942 0x105c1ee883b12a2 0x8b45658043015e) (w 0x20c414819f044a 0xbc08981ff014e 0x13942cb81d3006e 0x188424c80228107)) (q (w 0x1ec042427b8002 0x4b420b827a80f7 0x8b4021807b0222 0x13941608877044a) (w 0x20c0e9802f03fe 0x4b42c58114810b 0xbc160807b0222 0x8b4021808300ea))))) (q (q (q (q (w 0x13940ff8085022e 0x2424424407b83a6 0x7c41ee8115002e 0xbc0ff84e50b2e) (w 0x4b415a8110844b 0xbc160807b044a 0x45c11680430106 0x74c27281ff010a)) (q (w 0x1d203dc02f033e 0x2bd43f340838b0e 0x21608b81ff0152 0xc9413483b500c5) (w 0x3dc41f888d10be 0x21400480fb0306 0x44c0ff80410106 0x165c0e980370372))) (q (q (w 0x4540cf807509ca 0x1624017807b05d6 0x1fa4011403780ea 0x2314420801a8047) (w 0xbac3f180230c7a 0x74c03a807b006e 0xbc0ff81b90002 0x231421b86808003)) (q (w 0x4204863d1186 0xcf42ac401b805e 0x161c4468b5d05fa 0xbf428e84408047) (w 0x10240cf80231142 0x174c000802f0047 0x1b4c2ad8b2c806f 0x7fc01b88410fd2)))) (q (q (q (w 0xb6c011401b8036 0x1bdc462868105fa 0x6c06983831356 0xbc000840909ca) (w 0xdec50b401b9136 0x8e32e868d0982 0x2a244c3403789ca 0x165c17e8441006e)) (q (w 0xa94000840903fe 0x6e00d802f033e 0x2d741928335048d 0xde00d80010fe2) (w 0x69c21280f90fb9 0x169c1bd87f10c3a 0x230c34686f70982 0x13942cb80370cba))) (q (q (w 0xde00d800103fe 0x3ac46b40418b32 0x8b4021812d01d2 0x9c1928359050e) (w 0x7fc2728041028e 0xbac0cf80010812 0x231a013c02f006e 0x34c34688410da2)) (q (w 0x6e00d80270cba 0x8c5a080e90315 0xc940ff84e50b2e 0x172414286eb0882) (w 0x102400d82fd16ba 0x1fc2000c02f0002 0x13943cc80350622 0xc940ff87030c86)))))))) (q (q (q (q (q (q (q (w 0x1bdc15688c3130e 0x10441ab401b862e 0x9e18682ce8047 0x173c1b080231435) (w 0x9e4101402f833e 0x150c00d802f033e 0x230c4c383250002 0x1e2a00dc6f7055a)) (q (w 0x9f4017c75501e6 0x173c17e83610822 0x2444d8543006b 0xde18b8325062a) (w 0x13943bb8109159d 0x42a2864303fe 0x1b9418a8009006a 0x150c18b801b006e))) (q (q (w 0x1be438487030002 0xc940ff82cb15f2 0xab446189870652 0x6e2cb85b30dee) (w 0xc5400483170069 0xb2c4c383250a86 0x1bdc0ff82ad1186 0xbbc2c6888c806f)) (q (w 0xdc3bb88691136 0x244c38186430002 0xb2c37f86990df2 0x2acc15688c303fe) (w 0x165c16085b30dee 0xa402d40378036 0xff409383ad013a 0x7c414e80db0872)))) (q (q (q (w 0xa4290877c8053 0xc440d3819f03e2 0x230c16580e9043a 0xdc18b82ad0dee) (w 0x6e2cb81ff0036 0x261c1928a990001 0xa615686f71186 0x226c14387e91119)) (q (w 0x85c3f883570b0e 0x190c0cf80291142 0x230c4c383250e06 0x6c0ff82ad0dee) (w 0xde2c482348053 0x22843cc8b770332 0x66412480368083 0xdc5ab8774806f))) (q (q (w 0x1042e782fd005e 0xc3c2c587f0806f 0xa401b85d11142 0x42a1821d0036) (w 0x165c0ff82cb05f6 0x1bdc4618987064a 0x88c3ad4029855a 0x165c01485a2806f)) (q (w 0x22c37a404189ca 0x18e12f800880b7 0x1c2a03ac5d30815 0x1c8a03dc27104e6) (w 0x92c0044083829e 0x15fc18e8898810b 0xc3448284788117 0x167c3c986e3103e))))) (q (q (q (q (w 0x1faa045c08b05e6 0x2262045c08b0b0a 0x1bb4004409d8b16 0x75c07f86168153) (w 0x6441028a6103ce 0x34c18d87ea81a7 0x34c482861681a7 0x54c0ba86dc81a7)) (q (w 0x2264124861706aa 0x210a069c19101a6 0x147c34d81cb0cae 0x171c0bb8905110e) (w 0x87c04186170b0e 0x1c406d88630492 0x3643f586a10322 0x3ae045889701a6))) (q (q (w 0x334075805b1131 0x34c06c87eb01ae 0x25c032405b85e2 0xb61fe8439005a) (w 0xba43f583111131 0x9f2032c589103a 0x194066c13706ce 0x34e02f854080cb)) (q (w 0x33440e82e902b9 0x39426f854081d7 0x161c0aa81590162 0x171c2c380d30b8e) (w 0x16c03282210492 0x3ac44c80cd05d2 0xc34482405b9136 0xba43f5805b06ae)))) (q (q (q (w 0x16e0cc80cd103a 0x226c02d81990185 0x19618787ea80b7 0x2072058c0c11371) (w 0x16c3c98899062e 0x33607c88708187 0x1e4c061858b00c9 0x110202dc81d00b6)) (q (w 0xe6404040658812 0x1e402d4081864a 0x24dc004405b9136 0x30e0c4800880f3) (w 0x6a2069c1790b8d 0x1d14443866306de 0x165c02d87b3105e 0xfec18b831f0b1e))) (q (q (w 0x1be446188b9162e 0x165c21485a50dee 0x2072075c45d0182 0xbf418b80f7921e) (w 0x163c33180b110e2 0x1b4422e805b0f66 0xea058c86301d6 0x165c02d87b30266)) (q (w 0x47402285d881d7 0xac41c083070d06 0x3cc2618a05055e 0x1c0c2f886f712fe) (w 0x20bc3a2838d019a 0x165c02d87b30852 0x3de15680f6819b 0x5841ab848d0159)))))) (q (q (q (q (q (w 0x2d72056c481064a 0x20bc05680870442 0x1ecc02685970852 0x2b617e80f700b6) (w 0xa6205bc0b713d9 0xdac52b83a308ae 0x230c0cc82fd015a 0x1be445c86430dee)) (q (w 0x2dc2f587010d1e 0x1e4c0668843009a 0x2c407587030be2 0x218c214805b0f66) (w 0x11cc07b8a5c815b 0x25fc05688710e0a 0x218c07586f71186 0x221c501803e815b))) (q (q (w 0x2c62cb805b0f66 0xf4a056c0ad1135 0xa3414485df02c2 0x270452781c11682) (w 0x7fc0268413074e 0x1c140b4832a816f 0x15e415684bf06fe 0x336139866f0d06)) (q (w 0x3c41e7828d06e1 0x176413980cd0596 0x6dc0ff8b390382 0x12fc079837e81d7) (w 0x1a0c0758b2b058a 0x2ce40e081b70bb2 0x146406640eb83fe 0x1140188b410596)))) (q (q (q (w 0x3ac11586c700ce 0x25fc0008429016e 0x1c0c32185f1118a 0xec37b88c31672) (w 0xc62cb81ff09ca 0x3343fa80910bb1 0x7fc59c82cb055e 0x2b2c0478076808b)) (q (w 0x1a456e408f88be 0x11407980f1011e 0x25fc000842904e6 0x1c0c32185f1118a) (w 0x139401d86f71186 0x1ecc018859703fe 0x1163a2882f00b6 0x1a0c135808f0bb1))) (q (q (w 0x3cc078837f06c6 0x2cac16282af097e 0x42148045130e 0x1c0c32185f1118a) (w 0xec37b88c31672 0xc42cb81ff09ca 0x1d14417805b0f66 0x5141b48130808b)) (q (w 0x1be40228add1226 0x2b4272803b0dee 0x1ecc41787450b2e 0xfda022c86300b6) (w 0xb4c3c94069827e 0x114402886308ba 0x256c02386d0811f 0x276403484ab011e))))) (q (q (q (q (w 0x22e44178745036a 0x163c4438b191226 0x10a4022880505b2 0x218c2c9803b0df2) (w 0x11e02d87b309ca 0x1d1424a808f162d 0x218c45c8429105e 0x89c033829280d3)) (q (w 0x1a40fd84bd011f 0x276409084770c96 0x190c37b88c5105e 0x10a458c84990e06) (w 0x11c51285370a4e 0x139401d86f91226 0x221c02d87b30b26 0x201416c80090b1e))) (q (q (w 0x23a034c863008a 0x192c0fd84bd0d8e 0x164c2728477092a 0x76c0f486f5014e) (w 0x2894293853700d2 0x221c24c8b19008e 0x20bc3a280090b1e 0x190c37b88c50852)) (q (w 0xec37c89130e06 0x1ecc431859309ca 0x200c56e404780b6 0xec37c8913008e) (w 0x16c3d984e50b26 0xacc113404790c6 0x2b140e181f5042a 0x20744438663065e)))) (q (q (q (w 0xc7c18a858f0f26 0x16c3d987030c86 0x2ac579406985b2 0x2072047caf705b2) (w 0x1a4009808f062a 0x22034c05b0f66 0x11c034808f85a6 0x210a023c045100a)) (q (w 0x514034c8710232 0x11c3c9845d0482 0x20bc3a286f91172 0x1ecc431858f110e) (w 0x27c57b404780b6 0x4c048c33b15e6 0x11440282d9008e 0x2b6a009c05b0f66))) (q (q (w 0x100c28040458092 0x4e009809c808f 0x1264898b2f0bc9 0x165404c896f10e1) (w 0x20142c788870c32 0x26602d87b3157a 0x169a04ec19f15f9 0x27440285970266)) (q (w 0x16c3d980990da2 0x13fc10d40999132 0x1540ce84610442 0xf741b2836f10e2) (w 0x210c55684b301f2 0x2c450181c31006 0x1cc40280090b2e 0x20bc3a2809d04f2))))))) (q (q (q (q (q (q (w 0x198c443819f05d6 0x163c44d805b0f66 0x22e437b897f1132 0x1dc404c86f91226) (w 0x1ce29e800880ab 0x154212841b00d1 0x4e43180130b16 0x2202ac29f0011)) (q (w 0x784004406983b6 0x27613280088133 0xa8a055c1af0011 0xa6c00440ad84a6) (w 0x2de12680088163 0x22066c25d0011 0x17c00440eb852e 0x3c61a0800880bf))) (q (q (w 0x2207bc25b0011 0xccc00440fb832e 0x426208800881ff 0x2208ac6910011) (w 0x94c0f7411792ae 0x4864a380088233 0x22096c7250011 0x1c9c004413188e2)) (q (w 0x4de0a180088267 0x2209dc13b0011 0x94c1dc413f8296 0x51e12280088287) (w 0x220a5c1d50011 0x94c360414f83be 0x41e129810682bb 0x220b0c1e30011)))) (q (q (q (w 0x8c004416984f2 0x2601a80088047 0x2692016c2530059 0xfd201ac36f018a) (w 0x55a05cc3e30172 0x16c3d940c58b2e 0xe40e3825482af 0x143a01cc0c71516)) (q (w 0x5c20bac42107c2 0x60e18881778b0a 0x21d4404817502ed 0x28c20bac7750e9a) (w 0x3fa0c4c31b0186 0x15fc3cb418b8792 0x1e6413f8a31032f 0x6742c2807c833b))) (q (q (w 0x2b4423a407d8f32 0x1c1454d83e1083a 0x98c45d878b164e 0x44461897f0c36) (w 0x1e1432786550ca6 0x31c38b82371396 0x1d543c182ed02e2 0x1e3c276807d0efe)) (q (w 0x5bc3bc87930b02 0x14940848a12833b 0x28c4487852906c2 0x5c42c487970636) (w 0x1f40ce87890f32 0x1f617a82e30b0a 0x8dc5a441898312 0x6760b787790eaa))))) (q (q (q (q (w 0x1e1403e84c90691 0x16043c78189033a 0x278414381488313 0x1f43bf81891462) (w 0x1e643c9852b0e2e 0x5bc3bc85810f1e 0x5dc03e879913fa 0x1c5c1e6407d832e)) (q (w 0xb643c0877d054e 0x135c2c989fd0686 0x1e6403e87950f1e 0x3ac1a94149843a) (w 0xb840b986eb066e 0x244c37c896a82df 0x5243aa816f134e 0x52603e87950f1e))) (q (q (w 0x62600085571449 0x244c0c481c703a1 0x25ac38186f90c86 0x1f43ca81490efe) (w 0x4ac3cc41498f1e 0x3b455f41898a86 0x31c0e6811b0646 0x284c049817f0efa)) (q (w 0x16dc3c18715066a 0x25ac38185f10852 0x5ac3bf80830eaa 0x2c403e87950f02) (w 0x62422582010f32 0x25ac37b88c50b26 0x5ac3bf807d0f2a 0x1df2049c7790f02)))) (q (q (q (w 0x171c2c584571636 0x289401a81fd0a3e 0x135c3c187150962 0x1f43ca84290932) (w 0x162c0e5877c81db 0x112c10080ed0126 0x231445c89130312 0x1dfc4b586f70df2)) (q (w 0x1e04041816b0eaa 0x164c0a4877900ae 0x24e3c7807d0f2a 0xc941978a2b0efd) (w 0x1e544b586f71186 0x24c3c940ed80fa 0xadc22240938b0e 0xdcc1fc41498126))) (q (q (w 0x295415c85c30a62 0x111c11682271596 0x1e4c2e983d10e6a 0x184400481131352) (w 0x122419586710cfe 0x28ac2a1807b02ce 0x1dfc00081ff047a 0x1e5c38a87990686)) (q (w 0x190c37b88c30126 0x1be448988b90e06 0x13944b586ff0d32 0x1de4076807d0f2a) (w 0x1dfa004c1490f02 0x14945ae80f1005e 0x5243c08799066a 0x17c40bf84290236)))))) (q (q (q (q (q (w 0x1d54063896b0e06 0x24c3cb80a9033e 0xbe004807d0f2a 0x2401785d300b5) (w 0x1f43ca80930f2e 0x2604987970636 0x1e52017c95f0f15 0x24c3cb807d12ee)) (q (w 0x1e0419a835480f7 0x1e5c0cf8115062a 0x53c09640a98126 0x1c5401480310f02) (w 0x2a43aa85bb0f06 0xa603d807d0f2a 0x1df401482590ef1 0x2443bf40298012))) (q (q (w 0xa6004877d0052 0x43c085430255 0x25ac3bc877f0036 0x1ec01482e905b2) (w 0x24c3cb807d0f2a 0x263cc80090efa 0x6e190866b08dd 0x21c110848501ed)) (q (w 0x1e0c38a85df07a6 0x243cc85290dd6 0xbfc0d540298eaa 0x244c37b8ab103f2) (w 0x5425840318df2 0x59401440158ae6 0xa63c1871514be 0x21c2398101005d)))) (q (q (q (w 0xb2419281350b9a 0x1bdc4bf88c30e2a 0x14a403e879512d6 0x54014402f8012) (w 0x289a00ac7830e2a 0x2be43bf40298b6a 0x230c3cc80150752 0x1be448986f703ba)) (q (w 0x1f43ca84f112d6 0xf344e9830d0eaa 0xaec51080290176 0x244c278870311c6) (w 0x25ac37b81c70df2 0x1f43ca8071054e 0x1dfc1d48798802b 0x1f43ca84f10062))) (q (q (w 0xea4017877e8053 0xa42ef80150f32 0xf3415d87550176 0x1e0c38a84f1038e) (w 0x1c0c47189d300e2 0xa9c03e879512d6 0x1de402b8792802b 0x1df42c3878f002a)) (q (w 0x1e6200ac7810b16 0x234200ac015071e 0x1c2448983bf0a72 0xbe1b081088053) (w 0x149418d810901f5 0x174c2e6852906c2 0x1e0419a80090f26 0x1e5400a87970622))))) (q (q (q (q (w 0x1e02004c79900fa 0x1e5c18a8031871e 0x284a03dc799002a 0xcd429285cd005e) (w 0x1ec017cb0d010a 0x242d6877c810b 0x24600a87970f26 0x24e004858f0ef9)) (q (w 0x1e2a054c19f02d1 0x3e42cb82ad0986 0xf416c87850efe 0x1de4001817f029e) (w 0x1c54049878f00ae 0x1c0c2f883e70f06 0x1ec05487551226 0x171422b80090efa))) (q (q (w 0x2143c085b30122 0x174c4b586f90e12 0x1e5c03e87950f26 0xba412c4015802a) (w 0x10a400a84f70ef2 0x1f43ca80a90eaa 0x1ec004877d0f26 0x2c40b040098f32)) (q (w 0x242c88788802b 0x1e242c48444807b 0x1e6401882b70012 0x2401e877c8013) (w 0xbc4175879c8013 0xf6187814c8063 0x5343d082e90fb1 0x14ac22e814080af)))) (q (q (q (w 0x2ab431d820680f7 0x244c57a806700de 0x70c38186f90c86 0x29541ed407d8a5e) (w 0x7d414385690452 0x2b141a8869f1136 0x208c0cc8477065e 0xc5422c800906d2)) (q (w 0x1bc014831f0966 0x190c41a81c30a72 0x1a6437c89130e06 0x4cc3bb40298dfe) (w 0xc5c02488230852 0x14ac047800908ba 0x9427880290df2 0x2bc444d88a105b2))) (q (q (w 0x2aea014c8a10da2 0x16cc024c89b0da2 0x52c047c823010b 0x1ee401286f90e12) (w 0x1b52048caa90056 0x10a405b8777027e 0x1ec05380b90e3e 0x22e427888350ea2)) (q (w 0x9437c87091226 0x115c554802b0f72 0x1b4433b845b0012 0x2aa445080911136) (w 0xa425d409188ae 0x24e554802b0f72 0xc5c053c1990011 0xac3dc88230006))))))))) (q (q (q (q (q (q (q (q (w 0x1ea05dcaa90da2 0x52c004845d0172 0x10a444d86d10176 0x13c441a87510eee) (w 0x1be438489131172 0x2aa401587b9004a 0x1644039807b90d2 0x117404788a10122)) (q (w 0x1ee401286f90e12 0x16444348aa90056 0x64400240739142 0x279436a80730012) (w 0x2442c8807b027e 0x1c2404240059142 0xac3dc80250df2 0x114c1cb40739552))) (q (q (w 0x4840d9830b0432 0x10ec0398823016e 0x2d422e820910ee 0x1a453082bf0012) (w 0x21a403d82eb000a 0x22e404980910b22 0x1ee445080250df2 0x162c58aa90056)) (q (w 0xf7407a8a190251 0x66417580d900d3 0x12041e7823080e7 0x10a410686d10092) (w 0xdbc0398777008a 0x202c4db88350ea2 0x190c2f886f71186 0x2ab403787090e06)))) (q (q (q (w 0x15cc2bc81c30966 0x9437c89131506 0x13c42c588a10a72 0xac3dc8aa9000a) (w 0x226c36882608093 0x124554802b0f72 0x14405858b1142 0x162c0144049911a)) (q (w 0x1ee4024859110d2 0x232a024caa90056 0x140248009063e 0x14e401f4005911a) (w 0x6d4530807a8093 0xc9c259800908ae 0x13c441a87510bae 0x9437c89131172))) (q (q (w 0x22341b4802b0f72 0x21245548869084a 0x26dc02485e7000a 0x22342c888690052) (w 0x1ee445080051092 0x163c2c58aa90056 0x1418e87f0800b 0xaa427384ae804b)) (q (w 0x1d440e382bb0af2 0x1fc405f84f7106a 0x6455b8029800a 0x343bb81170daa) (w 0xc644118133065e 0x1be44718913061e 0x1c427b85a30e06 0x9445080050fe2))))) (q (q (q (q (w 0x2282006c89b1016 0x143f882a1063a 0x1418c87f0804b 0x3600680248057) (w 0x15fc012c2db1141 0x1fc2024c0050fe2 0x208a039c00505b6 0x29a03dc30d0556)) (q (w 0x1ec3f84085801a 0x202c0068009000a 0x52c2348002811f 0x22842c48085011e) (w 0x24024889f00e6 0x1ec0b74085801a 0x202c00287f1010a 0x113a006c00d0012))) (q (q (w 0x115c1d8407b85c2 0x106448f83f3016a 0x1b3443b826307c2 0x298c1b4850505ce) (w 0x3f42c0888d09a2 0xb8444d866d01c6 0x6fc10e807b1092 0x240cc80050fe2)) (q (w 0x195c446407b8056 0x227c2c3851f1092 0x15fc5bb85c7089e 0xb8400287f100e2) (w 0x143f881bf00f6 0x114c0a8407b8056 0xa740f886bd005a 0x66403d886901b6)))) (q (q (q (w 0x19b2016c02b0012 0x1fc203dc5890b06 0x110a042c00508a2 0x28c0aa808f88a6) (w 0xd541ad8693012a 0x240cc808516ee 0x1b9c44640858056 0x161c2bc86f90a3e)) (q (w 0x2ddc1e6803b0b8e 0xb8c44f866d09ee 0x226c03d8869010a 0x6fc038802d0eee) (w 0xae01580050fe2 0x238c4898b130051 0x223443487030df2 0x13dc2c385890b4e))) (q (q (w 0x1ddc05f889b0cda 0x1c40a581330012 0x1fc4024889f0056 0x13c41e64029800a) (w 0x1ddc4468869038e 0x1c40b785870b12 0xa9c2be80050fe2 0x1fc4024889f0056)) (q (w 0x6ec336402d800a 0x4cc01487770846 0x12444f802d1046 0x36405800d0056) (w 0x1fc2014c29d0011 0x202a012c005004a 0x3600687b903e6 0xae18c81070011)))))) (q (q (q (q (q (w 0x2c430b830f0011 0x1fc40418823061a 0x1624450402d800a 0xb4557407b80e6) (w 0xe144b084b88107 0x169c0fa841b10ee 0x22b42f686f904ee 0xc3441180830ca6)) (q (w 0x14bc32b88490a36 0x1c403d88691136 0xb43dc81bf001a 0x61a041c0050fe2) (w 0x3404189cb016a 0x1cc450802d0f72 0x208c18c80090322 0x2adc00287f1061a))) (q (q (w 0xa02041c0731142 0x1fc011854f019a 0x114c198815302aa 0x67c05984410742) (w 0x147c32b884907ba 0x11a444685c7038e 0x143f880710b0e 0x1ec434802d0f72)) (q (w 0x8e04180731142 0x21dc0cf8179068d 0x3446684170836 0x1cc450802d0f72) (w 0x1fc401180090192 0x8e03d8869000a 0x2232016c0731125 0x2232011c02d0046)))) (q (q (q (w 0x1624434402d805a 0x7f40234025804a 0x1c3c316887701d2 0x208c19281e5138e) (w 0x6f4004814b04fa 0x1bdc46288c3039a 0x72c46687b90162 0x1cac254817d1092)) (q (w 0x20d438188e3091e 0x1be445c89130ea2 0xf3406384290076 0xb42748071004a) (w 0xa9401187771136 0x11e00287f1001a 0x20438584cb075d 0x14942a98131064a))) (q (q (w 0x212402381c50242 0x230c47188b902fa 0x1be40e581cd0f72 0xf3446686f70e06) (w 0x9406384290076 0x226c01684a709d2 0x1d442cf80230eee 0xa941608071106a)) (q (w 0x1600287f1001a 0x160028049113d 0x2b22006c0db0011 0x30a011c053015e) (w 0xbc002402585ea 0xc5c18f87a1005b 0x11e0388ad8805f 0x12609d809900c5))))) (q (q (q (q (w 0x12029c5ab0009 0x39c4314063860a 0x12039c7eb1132 0x4c039407b8b9a) (w 0x2060b887ec80e7 0x20e26b8593131d 0x21620483750209 0x24606080bf0fc1)) (q (w 0x1f72049c42901a1 0x19204cc7e7160a 0x16344454065886e 0xadc0d140b389d2) (w 0x239420b8266816f 0x2744089833516ba 0x44c05b80370846 0xdc2c48874806f))) (q (q (w 0x3e401bc4230126 0x149427f85ce8127 0x10cc05084410442 0x24c538861d0696) (w 0x1420b803705fa 0x24e21a8008806f 0x2205bc315103d 0x2a400240b982b2)) (q (w 0x2ee18b881e8153 0x1203cc53f00f1 0xe3c00240bf8256 0x21b44b788008187) (w 0x16542cb87e7000a 0x87c00240cd80e2 0x36e36d800481a3 0xb645ad809f05a1)))) (q (q (q (w 0x3b63578008813f 0x2cd207bc09707bd 0x16741f240f980b6 0x40616f833881fb) (w 0xb5a025c05b0095 0x8dc01c410589da 0x41e20e84fa8073 0x17fa01fc597007d)) (q (w 0x1c417b4115883a 0x4a62ce8302822f 0x63a062c4230189 0x106413a412b86d2) (w 0x26604c8080825b 0xc22099c59d0985 0x1a540774135951a 0x4ee2ce830681df))) (q (q (w 0x1209fc07102f9 0xcd400241418676 0x52e27f80048293 0x120a6c33d0009) (w 0x173c002414f867e 0x5662e5800482a3 0x22002c5c90009 0x4e4004413d827a)) (q (w 0x36606c80088273 0x220b0c1910011 0x35c0044165832a 0x17e02f800881af) (w 0x220b3c1850011 0x554004415382a6 0x55607b80b88013 0x1104050816700fd))))))) (q (q (q (q (q (q (w 0x14233807a82d3 0x16bc263840c82d7 0x5420b8c1ed086e 0x150c0ac417d8a86) (w 0x61e18f8028830b 0x626006802907f9 0x220b5c06302d5 0x5841ad418f80be)) (q (w 0x2dc44e419185e2 0x6560a0807a816f 0x44204cc099034d 0x44609781250812) (w 0x1fe0a7814d00fd 0x211a0cbc0a706b5 0x22743db888b007e 0x69c1b4839e8333))) (q (q (w 0x6762b6856f00e2 0x68e0c483770171 0xa9441083b31011 0x18dc0d241a9854e) (w 0x249c165867b04de 0x17ec471866106e6 0x4a450281170d6a 0x84c06383e101e6)) (q (w 0x31c08386b71216 0x1ec4211859507c2 0x1fbc08081a91012 0x1edc3a687750b1e) (w 0x211c030887509ee 0x13a444584d309ea 0x764378406189ba 0x35a080c23b0e6e)))) (q (q (q (w 0x40410586f10632 0x540cf80f5015e 0x1fbc02c83dd05e2 0x13dc3db84dd09a6) (w 0x13d442384e91116 0x56274888b0b1e 0x12d202cc4e91601 0x17d41f089950d6e)) (q (w 0x2242c6805110ce 0x1924493811b003a 0x22e445682a51116 0x43432f861b0cb6) (w 0x2cc433401d81e6 0x1fbc00a8775018e 0x108c00e405180b2 0x100c085401d8b2e))) (q (q (w 0x1fbc028801d10ea 0x7d4108880900b2 0x211c00a877500c2 0x137427b84f50f6e) (w 0xb840b9401589d2 0x1461868820803b 0x134245892d1495 0x2224275884480b3)) (q (w 0x1ea030c4fd01f2 0xcc436e4089886e 0x202418a87f2815f 0x35e2c5888a8167) (w 0x4060a483151031 0x1fc083c1a10cb1 0x50c0fb81588217 0x40411c835306aa))))) (q (q (q (q (w 0xd540758524821b 0x534292411786a6 0x4a602a807e8237 0x45c08d814386b6) (w 0x42414a410d821a 0x46e0b9816702ca 0x158204fc141013d 0x1bfc34c8a03030a)) (q (w 0xb64400859713fe 0xa3c2c288890ba6 0x221c08682e90f5e 0x424198807a82cb) (w 0x52c0ac417386ae 0x48440c8041030b 0xba43d782d91002 0x222444385d3021a))) (q (q (w 0x5940b985250b0a 0xc5c0d8845e8083 0x3a4087885f0852 0x152c57c82c90902) (w 0x1bdc38188c30be2 0x1ebc416874113fe 0x1fc043859705d2 0x206415680c510da)) (q (w 0x222402083250292 0x43416c88010b0a 0xba43d78663110e 0x1062c28889021a) (w 0x422034c19f00d1 0xafc068843d0202 0x1043b680d905d6 0xbac0cf835500d2)))) (q (q (q (w 0x406020876d01b2 0xd6a04dc09b07d5 0x1db40cf82eb0202 0x62c0d641018082) (w 0x25fc203831f06fa 0xe1c37b881907c2 0x217c2d0831710da 0x144407484170812)) (q (w 0x49409786a7107e 0x221c2e980cd01ea 0xbac15f8101033e 0x1db406887af0cc6) (w 0x3d62c288890082 0x1c0c3218aa3045d 0x67c44385d31356 0x198c17582bf036a))) (q (q (w 0x1043b680d10f5e 0x3d402185851112 0x206418f80fe8087 0x67c0218801062e) (w 0x10e08080410eda 0x3344ff80d10f5d 0x1db444385851112 0x42403c40cd8082)) (q (w 0xc7c4368819010a 0x16dc45c84e3062e 0x1b6405a85851112 0x217c22e80dd019e) (w 0x1043b6804301be 0x1be406640418202 0x2002020c0d70082 0x52403d404381b6)))))) (q (q (q (q (q (w 0x216031844080f3 0x48c1ad40cd87ba 0xf7407b81090172 0x115422084430272) (w 0x206418780cf80c6 0x1f9c0bc819f0186 0x47206bc76d0082 0x17c41528133009a)) (q (w 0x35c02180c70e06 0x1d04436841b0b4e 0x1043f38071105a 0x217c3d78a790cc6) (w 0x67c03240d78b12 0x3763b6806582f2 0x5ec053810906b5 0x5e40618117038a))) (q (q (w 0xb0417c80410fce 0x35c06e81130b3e 0xac021804114f2 0x12e2015c0410fce) (w 0x944024404394fa 0x2e4072800f801e 0x684187813d00be 0x52403f814d1032)) (q (w 0x18c03d845502f6 0x16240bc80410fce 0x34c31a802b01a2 0x1260a585248057) (w 0x34659186350b8d 0x29c069c14902e5 0x7c400681a281af 0x4a41aa40dd8052)))) (q (q (q (w 0x58417a835b01bf 0x3d6171811a81cb 0x1f9c015832d1115 0x5241aa40f78082) (w 0x29c00540ff814e 0xac18e888a8017 0xae07b80410fce 0x10605f804901a5)) (q (w 0x1102024c3310329 0x16cc00d40f78126 0x23842e28b6706da 0x291a00dc7091226) (w 0x4062208127086e 0x1f5c023812b0fed 0x11ec31881ce821b 0x90c010849d02da))) (q (q (w 0x13bc58384b3095a 0x10a010c42506d2 0xf5421b85630a86 0x19e404984390882) (w 0x1cba021c52f09da 0x19f208dc02b09da 0xf3437c86150b86 0x1c406384290076)) (q (w 0x20c55680ee823b 0x1d6a041c59509e2 0x119411840ef8b22 0x89c033806f0902) (w 0x2c642cb80450a6a 0x230c2f886431226 0x1bdc38186f900fa 0x10a42d483a50c2a))))) (q (q (q (q (w 0x14e42e986cb00ea 0x70c45f86e905ba 0x14ac58a404589e2 0x23413640678ba6) (w 0x17d436f804f00d6 0x12cc00f847d009f 0x244c34c822f00de 0x1c0c37c86ff0c86)) (q (w 0x106c2d386570862 0x14bc0e184f10b2a 0x1ae1ea8006803f 0x8203ec331000d) (w 0x22e4489830108b2 0x672010c36909de 0x1be401d85a90b82 0x8627784290042))) (q (q (w 0x1a2201dc5d313e1 0x13a407c408d8396 0x27629f809c81f3 0x2274092c0d3111d) (w 0x39604080a701ca 0x1dcc0698183103d 0x39605380e50eea 0x3942c280a90ee5)) (q (w 0x204053812481cb 0x152c57c8134824b 0x230c30d80f3083a 0x44327865510ea) (w 0x2e0c06388471396 0x1edc44e88670072 0x1c4069881f024a 0x44c053802b0102)))) (q (q (q (w 0x1aa038c2c101ca 0x1a2c38283a308e6 0x1341b4812d0d62 0x1d240898845089a) (w 0x1ae2768873083a 0x189424e86b30275 0x10744e384870cbe 0x49e1f080f30892)) (q (w 0xe34093832502e5 0x49e3a48831014e 0x21cc093806b112d 0x1ae3da80a70056) (w 0x11041ea845702c5 0x642404007800e 0x514052865b00ba 0x44c22b83c3033a))) (q (q (w 0x21c21384ed0a56 0x2e415e809c8033 0x42402f81970032 0xac192814f00fe) (w 0x1c03d8017014e 0x1d2441880a7108a 0xab42d9806b086e 0x39400b80d7103e)) (q (w 0x16143da802b113a 0x100c07b400780e2 0x225a00cc437014e 0x16cc0358019000e) (w 0x227406b881f055a 0x3940388585002e 0xd5c0248108800f 0x3d440440198282)))))))) (q (q (q (q (q (w 0x27c4034049913a 0x1c02481250b0a 0x54c1d68100800f 0x3406e81890872) (w 0x3601480a703e2 0x3417c81430261 0x12605385910b06 0x1e05380070032)) (q (w 0x1ae200cc31b0101 0xe6c17a805d81fe 0x6604080070032 0x1ae040831b000d) (w 0x7d445d86990085 0x272c320819b0ca6 0x2e0c063828f108e 0x1edc433811b1132))) (q (q (w 0x72c053801900d6 0x204152802b000e 0x10e18d889c8033 0x6600380810032) (w 0x442035c2b702ed 0xd5408c843d0136 0xbac15f819700d2 0x2da034c0a701b2)) (q (w 0x1c00c806b0186 0x2024171805c8033 0x20400c80070636 0x17600380810086) (w 0x27c2b582ed100d 0x21200cc01900ba 0x64053802903d6 0x164400380810086)))) (q (q (q (w 0xc7404040078032 0x1dd401289d68033 0x10742354025800e 0x207c008887507c2) (w 0xe411b8041108e 0xb044e580250226 0x3243a687b70056 0xb8c08b4011800e)) (q (w 0x219c00888090282 0x4604080070032 0x4200cc0db1011 0x161400380810632) (w 0x9629283568023 0x2274014c02d0175 0x227418f80070022 0x462c180070022))) (q (q (w 0x4444e8029000d 0x1c008889d063e 0xab445a8492800f 0x3ec16687d90fc6) (w 0xd7437b88c30ba6 0x165c4ff86f91226 0x1f82008c52b09e2 0x10240b4402992c6)) (q (w 0x6c0088457086e 0xd6c17c802901f6 0x1fc0a68109010e 0x167c1928149029e) (w 0x244c1ae85d3014e 0xb042cb89ff0df2 0x5f2008c52b09e2 0xa1c08485610662))))) (q (q (q (w 0x1a6400883570053 0x174c4ff852b0dfe 0x4627880a70b2e 0x63c091845302d1) (w 0x24c01cc05f0172 0x534084835b05f2 0xb042cf814f00fe 0xc4412b4043814e)) (q (w 0x10c1ab87eb00e6 0xd6a008c0a70022 0x1fc0a681090072 0x33a021c0a7029e) (w 0x1ea43ce875701ce 0x1c01580a70022 0x6a008c2c10092 0xc37c801b88ae))) (q (w 0x13c42e989ff0a56 0x17617587610026 0x165c0a78109032e 0xb400b82b7014e) (w 0x1ac02e811680d7 0x5c15b80a70b2e 0x5d805a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,544757697216916351233681203241),(2,1949918),(3,138553767297144),(4,990879889287643164),(5,12282306588),(6,1026937825243897884),(7,56221470840213115388338220),(8,5111731775185995631887333539938328),(9,116560380239984),(10,1134975283939385449),(11,14228562004),(12,16912449590),(13,4650006204776176535797493591841324309774958620),(14,100616052613164),(15,20106865598622250424895178037638012952),(16,2364049152334470708808145085115833222145712134),(17,534854781291855228594036088977),(18,12752126126),(19,138550545178669),(20,911181299421195502186694246444),(21,1867876),(22,1531948),(23,92367365668893),(24,101715093651496),(25,24483551959483569500528649),(26,7221379649562506678158899602989061),(27,8120901657),(28,544749536524912095268618731548),(29,113643639274791253907800151),(30,102261359812637),(31,299614134230816770506826817577),(32,12550193196),(33,990896931649978396),(34,170161290326067853376948231745363364749318),(35,100067638714487),(36,8412674664399018229788),(37,4132534598803600629813),(39,4371446973333645960333074117303954684543836164),(40,1135009369000681517),(41,190),(42,11879456812),(43,6863022016880246587421),(44,299617156545311750139668668441),(45,1384560),(46,35228213313960115138176057868070125592),(47,79724055724060),(48,136354744303721),(49,223),(50,16980304025),(51,2535600816101957646814683576573972),(52,68915487148120595033858076),(54,122060287844497),(55,13134563722822712401961),(58,37783396483985288825479204),(59,33851730937318614556082182),(60,1818811),(61,1818814),(62,118761215754399),(63,1564816),(64,12080578612),(65,2182529576029539434772245727333081180227116807284047683588),(68,1761470),(69,16711491696),(70,279804977465557526443383431197),(71,120960239009947),(72,954862078995406869),(73,1810460),(76,59157542396258736274244873745527635988),(78,9298185930632684732460),(79,1499317),(80,122060556402833),(83,1318940),(84,12147957804),(85,8707700969090300608556),(86,797232802831663149),(87,14966726825),(88,11879653420),(89,1135009372893003821),(92,990879888884989980),(94,84628054184646193965113349),(95,1949883),(98,36573843357957120254689305),(101,122060287942816),(102,120959769247897),(104,139103522103324),(105,12550668332),(106,16711753897),(109,183),(111,101166949335084),(112,316949224417041256591032426537),(113,16711884953),(115,995364245246484533),(117,11879702572),(118,11678261276),(119,117108189331480),(120,102816619552812),(124,1117018060034482277),(126,12617996333166656675859),(127,12550864924),(129,13872528070709319737369),(130,111225898279995991528939561),(131,12349415569),(132,11879563308),(133,12819300521),(134,495231028480317437057855823926),(135,14430150806),(138,38690090763120170735427609),(139,12752191532),(142,309521583664766088884068319257),(143,84628054130599149676175368),(144,12550791212),(152,74960411398609117427990572),(155,104465752727596),(159,3791545931733118128869704503130093097589088262),(160,1564855),(163,102816686669868),(164,1564859),(165,16040452198),(166,1564847),(167,1564831),(168,15973728446),(170,8117508754716224552988),(171,917544),(172,1949886),(174,1135008823204225048),(175,14564368585),(179,10805829660),(180,999920078052245532),(181,103),(183,12282175532),(184,136903627571369),(185,12751994924),(186,5111783778944031715052418071437385),(188,2072797),(192,84628054184644544429211665),(194,12752117862),(195,121510330081325),(198,1319071),(199,8117288053044708474908),(200,96768365895708),(201,13872496525718638207017),(202,1818807),(203,12349472796),(204,41875712469367666014513712629421629485),(207,1319065),(208,1319057),(211,14227767348),(226,125356808249373),(248,14564368537),(249,1499305),(251,131403519107230),(263,96218610196582),(273,98962019614745),(284,12752167081),(287,122059280818321),(295,911187040011044241652587012137),(304,316949224232519763310613471273),(321,16979787800),(353,74961407666921881294012561),(358,107599010140682712871411717),(366,911161652310523872563188596781),(370,1121506270660337766),(408,1826975),(418,126946029179726178468823088),(430,1603340847951945795),(444,13872496543863264682057),(451,14362935495),(453,130857454583910),(461,10201563160),(464,14027399313),(469,127556637737062),(479,107599010100150317097525289),(483,13134550210374026240036),(486,299617156656046260526568996889),(494,14564270233),(513,14564384969),(534,14564384981),(539,1827031),(544,122060556402848),(545,122060556337312),(561,120960239345817),(574,973128469445687188617907683364),(576,51509978324425546537373823031492870148),(603,421969742433686649593598532539770254524420),(618,279805582444985181619504783385),(653,4169428086949006385193),(658,1425569),(675,995414279334731878),(677,11437512782895235981337),(749,89464680084042320296747013),(760,3547417),(761,101716972601368),(774,16980410413),(778,36573991008492346287743012),(783,1071982616738316390),(787,963836848227688473),(801,3547433),(844,3481969),(848,12282306713),(868,13872514559911377379429),(878,11879653534),(899,38690090668519285766406164),(1012,89464680070535919931039782),(1039,12483231802),(1095,102262970974261),(1105,846844682090604492249562013718),(1116,3416405),(1119,127244054745455832122859556),(1121,3383607),(1126,36573732681992429199761428),(1134,7896107249999589056584),(1137,3547445),(1161,3416421),(1166,125906564653101),(1170,170428463505415),(1171,1387138925356941332),(1215,3383639),(1251,11437373172956055093273),(1264,32644797613767974040444964),(1269,963836848227688533),(1279,13872514559911377379369),(1297,117659958976631),(1308,74960116241694540334104728),(1331,13872514559911041343529),(1332,128457186454244464937205808),(1358,7822230220408129495172),(1391,6937054557281139471574780321914962),(1393,12751994929),(1396,16979460148),(1404,11437512782895236112425),(1409,89464348029139843910148101),(1425,16980353052),(1448,107598567396306946577735716),(1452,89464348029142593159110664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1742f980df032d 0xac05380490022 0x1f62008c2c1000e 0x52402ec03d062e) (w 0x67c069406b8056 0x167c02e811705f2 0x44015806b0582 0xf43ec405d800e)) (q (w 0x4241ea807c80d7 0x7c457183570ad2 0x52408b82f9033e 0x1bfc34c831700d6) (w 0x167c2e989ff0a56 0x1c627882c10b2e 0x1ce0f880630195 0xb405483170ebd))) (q (q (w 0x10a008c01100ba 0x1760cf81730126 0x2a43f781490079 0x22443a403d8736) (w 0x1f606488cd0836 0xf403e807310cd 0x67c05487ef00ba 0xac00887b70736)) (q (w 0xc543ec4011800e 0x52418d82c100d2 0xf418a875e807b 0x93c231403d8292) (w 0x1d445f84570dd2 0x1fac0e184f10ba6 0xc6c0d3803f0fba 0x3402ec02b0a72)))) (q (q (q (w 0x3600382c100d2 0x8bc03782cd009d 0x1ba4321891308fa 0x27fc45f87030df2) (w 0x1dc40e184f10a72 0xfc1ab828713c2 0x70c29c85970ece 0x3ba01fc761014e)) (q (w 0xf4006803f0636 0x360158011000e 0x4a01ec5d301c1 0x1740d3845d00ea) (w 0xfe01581c30636 0xf418d85910fd5 0xac2cb803f07ce 0x1d43b8403f800e))) (q (q (w 0x1dc2027c1c308ba 0x3401f804f007a 0xac00880070b2e 0xf618d879c801b) (w 0x1d5c01e831f00d1 0x3600882c1001a 0x21d201fc19f0199 0x7c1ee803f0a8e)) (q (w 0x20cc2cf88670332 0x146c297828f0736 0x343db802b0022 0xe6c0cf8073000e) (w 0x360068899001a 0x5043f983110fad 0xf740b440118292 0x1fec29580e7021a))))) (q (q (q (q (w 0x1f5c02488050662 0xd5c170810901d6 0x1c0158011022e 0x1f5a008c0a9033e) (w 0x2a40cf831d003a 0x22fc1a240118022 0x1dc40a885d30a56 0x13c414381090662)) (q (w 0x7e0538356803b 0x1d6c0e3801d063a 0x443ae8141013e 0x4600680070056) (w 0x763cf816f0ead 0x441cd816f1011 0x2ca008c00d003a 0x4400681490282))) (q (q (w 0x13e03487d6803b 0xc6c027815d06a9 0x74008819f001a 0x1d6a00ec011063e) (w 0x743ae831b013e 0x3400c8011001a 0x12407f8812801b 0xc7418882f9023a)) (q (w 0x44c2cf82b7038e 0x28e2008c02b09e2 0x6c00140198b3e 0x5242e98049034e) (w 0x244c1ae807f0342 0xe015852b09e2 0x108c00dc0f31145 0x762398437102a)))) (q (q (q (w 0x10a422e80c100cd 0x684065404f89e2 0x13408f870680bb 0x57c40a880f01e6) (w 0x5c01b805d085a 0xc18b801d009e 0x1be4461897f0be2 0x165c4ff86f70e06)) (q (w 0x4401585d30226 0x5e03f8149064a 0xc0d386f90205 0xac27881130092) (w 0x1fcc18b80110ba6 0x4240d08019002e 0x44c0a4814f00fe 0x1bfa001c007001a))) (q (q (w 0xcc42d4815114d2 0x69c14381090852 0xac2788049003e 0x662c88070802f) (w 0x6401683170fe5 0xc00b804f034e 0x1c2e9800d0022 0xca001c02b0a56)) (q (w 0x15a42b0815b04e2 0x4243f48b59078e 0x1ba43218913050e 0x1d438186f9003e) (w 0x71c533831d117e 0x4629585d309e2 0x1ac00bc0f10049 0x1a64014801f062e)))))) (q (q (q (q (q (w 0x4411185a90dfe 0x14ac0018141013e 0x1c01584f10ba6 0x4c3f54003801a) (w 0x2c0c41784808023 0xab42a58af900ee 0x230c3218925103a 0xdc2d386f70e06)) (q (w 0x52419284f10b2e 0xac402807f010e 0xd5c09085248033 0x36c00c8052803b) (w 0xe00680070006 0xc940a0801b0f3d 0xbc00f40198846 0x1bdc461897f0032))) (q (q (w 0x4243d584230076 0x662398331086e 0x843d2840300d9 0xc5c3d58049034e) (w 0x1e7c15680c50622 0x5240a0807f0f42 0x13a438c87a3064a 0x6e01580190a56)) (q (w 0x7c00e83170f41 0x1b2437f86990052 0x13a42e9879f0b2e 0x6400d81950a56) (w 0x1c00181570056 0x1141304003801a 0x50440687290fe6 0x174c18a828f0292)))) (q (q (q (w 0x1ba4082854302b2 0x660e185d3117e 0x230c40289c710e1 0x189c2d386150dee) (w 0x640e184f10a72 0x50421b8a23064a 0x10b40c380a08037 0x3143f588710026)) (q (w 0x14e430a88050636 0x6c01b81c309e2 0x64192814100fe 0x10142bb83be8027) (w 0x1bdc37c897f1226 0x21c421180f30b4e 0x10dc51184f1100a 0x1ec015801908e6))) (q (q (w 0x2b7a00dc02b0026 0xefc3f5857705b2 0x1be44bf89130636 0x108c2ca85a70dee) (w 0x11cc21b84f110e2 0x6c01580130032 0x654003800d0006 0xc00680070036)) (q (w 0x1e742c887a88027 0x55c2e9831b022a 0x6623984370f56 0x6418a80790f41) (w 0x1e7c04f803c8033 0x1c00180130032 0x2f425b4003801a 0x740c0817f1042))))) (q (q (q (q (w 0x3f4192801f06ae 0x230c4bf85f11146 0x3cc2d386f70e06 0x10dc08488750846) (w 0x1edc41984730662 0x219a009c8090b2e 0xd400cc0e9021e 0x244c24082c90392)) (q (w 0x1be443a88c31172 0xab42d380c50dee 0x1fc4108087006e 0x13c441983250292) (w 0x4c00dc07b0b2e 0x1edc01584f11012 0x4e00680070006 0x42400f80170389))) (q (q (w 0x27c3f781410662 0x4c0ca80030026 0x2d442bb80828027 0xa3c29785db00b2) (w 0x190c37b897f0386 0x169c37c89130e06 0x22642ca84f10846 0x20cc239843710ea)) (q (w 0x1c00187b70056 0x2022009c013001a 0x4c0ca87b70036 0xac003800d0006) (w 0x38c17880228007 0x6340fb40078342 0x63a006c35506a6 0xc6c3ec401388a6)))) (q (q (q (w 0x14fc0554017862a 0x27200dc05f0dba 0x7602f80a50466 0x53c03f814d0035) (w 0x5a00dc0030292 0x52400d810705d2 0x15a00bc07f0006 0xac083821d062e)) (q (w 0x5c03f81490006 0x1c0ba401780a6 0x160c433814100fe 0xbcc0b880d5108e) (w 0x67c0ba4007913a 0x211c17980b106b2 0x29c1aa401b81aa 0x8e44e82f30043))) (q (q (w 0x8c04685850101 0x160c433808b0036 0x5c443a80d5108e 0x1e003889d05e6) (w 0x1a8417284d50ee9 0x211c43a80070016 0xbcc06a886702e2 0x1e44e808b0b06)) (q (w 0x22e4164813f0031 0x1c0c37c88c311c6 0xe842d388470dee 0x31443a801d006e) (w 0x20cc3a6805b09d2 0x1dd401580070b2e 0xba43f782a505e2 0x1fc19280170006))))))) (q (q (q (q (q (w 0x1440e2834d069e 0xc17487ef0292 0x5c4048053002e 0x1c0858002800f) (w 0x51c0e287ee8017 0x5c0588137003e 0x6600580070006 0x8418c82390fdd)) (q (w 0x5c003800b0032 0xe00181f30006 0x15fc17c830d0085 0x207c591858b0102) (w 0xc3c04040078292 0x52440f82eb0017 0xbe2003c003000e 0xc003858b0afe))) (q (q (w 0x5e5918038800f 0x662cf80f90055 0x7d43ce80010755 0x1bdc46182c7061e) (w 0xde446e4001855a 0x6e1c380010b4e 0x169a00ec30f034d 0x74000801b13d6)) (q (w 0x1f5a000c387008e 0x150c000401b861e 0x6c0328589000a 0x1ac031823f0a22) (w 0x524192802b002e 0x167c1a7814d00fe 0xbac00180070032 0x207428d87a0800b)))) (q (q (q (w 0x146c1868030802f 0x6c0258ae88037 0x6c431401d802e 0x1aa00bc017003a) (w 0xe2c2a180d10002 0x524192802b002e 0x1417580190b12 0xc003859f0a22)) (q (w 0x1fc031823f070e 0x1fcc18687d68003 0x1417581490002 0xbe2000c00300ca) (w 0x1c2cf80010b16 0x606d80530006 0x5e405082c30885 0xbcc03f834f00c6))) (q (q (w 0x16029858905e2 0x1e0c78a9d0171 0x22e4489830f0131 0x2c02385a70df2) (w 0x3c00380570122 0x105c201809700c2 0x171c05084430a3e 0x1fc0a6834f02f2)) (q (w 0x10dc0448149029e 0x8740158589000a 0xa0c16f82f305d2 0x1834001800105e2) (w 0x2bc00f40018006 0x23c004400580f6 0xc4c03540099646 0x25400480550056))))) (q (q (q (q (w 0x684000835b0146 0x26001814900fe 0x22005c00d02b1 0x4001800b0b16) (w 0x1fc0b383548003 0xa1c07683568007 0x2fc0c2854305ba 0x2c40c840098292)) (q (w 0x15400181088017 0x16340004003832e 0x160a48004801b 0x200bc79d0fb2) (w 0x160400040198b1e 0x762c380008037 0x2010c91d0001 0x60a5820f0c3e))) (q (q (w 0x17c0078093000d 0x34098814f00fe 0x6002800101da 0x1e3f78315002d) (w 0x1c02880050041 0x1410e8001000f 0x4003800a8003 0x7a000c21d000a)) (q (w 0xcc4009810900fe 0x48c0aa4005814e 0x33400284410886 0x29c00182f90126) (w 0x1f6434c80088007 0x27fc27b83150dfe 0x11c00680030022 0x1600087ef0f3a)))) (q (q (q (w 0xf343ba8093007d 0x226400a82a5037e 0xc6c43388090f6e 0x2540564007801a) (w 0x24c05a81850172 0x20844938149003e 0x6fc381802711c6 0x202442387b70326)) (q (w 0xc003831b10ce 0x40068047014e 0x14940694001800a 0x1f640a4831f030a) (w 0xe00087ef062e 0xc7418780411041 0x6400080030632 0x5244474001803a))) (q (w 0x204000806300f6 0x64000889d0002 0x5ac00d80db003a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h58 h63 h96 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z2179,Z3386⟩,⟨⟨(R u71 Z328 71),(R Z4151 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),Z2418,Z3641⟩,⟨Z522,Z1473,Z2681,Z3863⟩,⟨Z769,Z1788,(R u122 (R u121 Z2974 121) 122),Z3964⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,Z2232,Z3446⟩,⟨⟨(R u71 Z369 71),(R Z4167 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1225 96),(R u57 Z2503 57),Z3691⟩,⟨(R Z572 u28 28),(R (R u30 Z1521 30) u32 32),Z2754,Z3903⟩,⟨(R u96 Z804 96),Z1843,(R Z3073 u58 58),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4109,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z2261,Z3512⟩,⟨Z453,Z1341,Z2619,Z3769⟩,⟨(R u109 Z644 109),Z1590,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3927⟩,⟨Z876,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R u30 Z3174 30),Z4003⟩⟩,⟨⟨⟨Z290,Z4135,Z290,Z290⟩,(R Z1124 u94 94),(R u109 Z2356 109),Z3579⟩,⟨Z483,(R u96 Z1426 96),Z2654,Z3821⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z2881,Z3946⟩,⟨Z902,(R u57 Z2067 57),Z3323,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z2195,Z3403⟩,⟨⟨(R u7 Z339 7),Z4155,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1183,Z2463,Z3652⟩,⟨Z538,(R (R Z1497 u94 94) u125 125),Z2688,Z3874⟩,⟨(R u96 Z790 96),(R (R Z1814 u97 97) u103 103),(R u122 (R u121 Z2978 121) 122),Z3971⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,Z2239,Z3471⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),Z2551,Z3712⟩,⟨Z595,Z1565,Z2760,Z3907⟩,⟨(R u1 Z828 1),Z1854,(R (R Z3078 u28 28) u58 58),Z3990⟩⟩,⟨⟨⟨Z158,(R Z4113 u63 63),Z158,Z158⟩,Z1050,Z2268,Z3525⟩,⟨Z459,(R Z1364 u28 28),(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z680,Z1598,Z2813,Z3933⟩,⟨Z880,(R u37 Z1911 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4139 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),(R u109 Z2365 109),Z3603⟩,⟨Z493,(R u96 Z1431 96),Z2658,Z3828⟩,⟨(R u7 Z725 7),Z1726,Z2885,Z3952⟩,⟨Z907,Z2122,Z3328,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R (R Z2220 u105 105) u123 123),Z3425⟩,⟨⟨(R u7 Z343 7),Z4159,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1201,(R Z2484 u128 128),Z3661⟩,⟨Z545,(R u30 Z1507 30),(R Z2699 u120 120),Z3895⟩,⟨(R u96 Z796 96),Z1822,(R u122 (R u121 Z2982 121) 122),Z3975⟩⟩,⟨⟨⟨Z88,Z4097,Z88,Z88⟩,Z1008,Z2253,Z3488⟩,⟨(R u65 Z418 65),(R u57 Z1251 57),(R Z2565 u58 58),Z3718⟩,⟨Z599,(R u96 Z1581 96),Z2767,Z3917⟩,⟨(R u65 Z849 65),Z1866,(R u57 Z3110 57),Z3994⟩⟩,⟨⟨⟨Z164,Z4120,Z164,Z164⟩,(R (R Z1075 u69 69) u117 117),(R u109 (R u101 Z2311 101) 109),Z3564⟩,⟨Z470,(R (R Z1390 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨Z700,(R u96 (R Z1653 u94 94) 96),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3937 u63 63)⟩,⟨Z887,(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4143 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1148 7),(R Z2381 u102 102),Z3609⟩,⟨Z499,(R u96 Z1437 96),Z2662,Z3835⟩,⟨(R u71 Z740 71),Z1734,(R u57 Z2922 57),(R Z3956 u120 120)⟩,⟨Z914,Z2135,Z3339,(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,Z968,Z2225,Z3436⟩,⟨⟨(R u71 Z365 71),(R Z4163 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1213 96),(R u57 Z2490 57),Z3668⟩,⟨Z555,(R u30 Z1517 30),(R u37 Z2716 37),Z3899⟩,⟨(R u96 Z800 96),Z1831,(R u57 Z3013 57),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,Z2257,Z3505⟩,⟨Z447,(R u30 Z1305 30),Z2613,Z3750⟩,⟨(R u109 Z629 109),(R u96 Z1585 96),Z2771,Z3923⟩,⟨Z866,(R u37 Z1873 37),Z3166,(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z187,(R Z4130 u63 63),Z187,Z187⟩,Z1114,Z2346,Z3572⟩,⟨Z478,(R u96 Z1421 96),Z2650,Z3803⟩,⟨(R Z704 u94 94),(R (R u96 Z1657 96) u128 128),Z2868,Z3941⟩,⟨Z894,Z2030,Z3319,Z4018⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4147 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),(R u109 Z2411 109),Z3620⟩,⟨Z512,Z1444,Z2666,Z3859⟩,⟨(R u71 Z749 71),(R (R Z1763 u97 97) u102 102),(R u57 Z2927 57),Z3960⟩,⟨Z919,(R Z2142 u58 58),Z3359,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,Z2191,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R Z4152 u48 48) u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R u109 Z2420 109),Z3644⟩,⟨Z525,Z1487,Z2682,Z3864⟩,⟨(R (R Z782 u32 32) u48 48),Z1791,(R u122 (R u121 Z2975 121) 122),Z3966⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z976,Z2233,Z3449⟩,⟨(R u71 Z370 71),(R Z1231 u120 120),(R u57 Z2506 57),Z3696⟩,⟨Z588,(R (R u30 Z1524 30) u32 32),Z2755,Z3904⟩,⟨Z811,Z1844,(R (R Z3074 u28 28) u58 58),Z3985⟩⟩,⟨⟨⟨Z141,(R Z4110 u120 120),Z141,Z141⟩,Z1041,Z2262,Z3515⟩,⟨Z454,Z1358,Z2626,Z3773⟩,⟨Z652,Z1592,Z2806,Z3928⟩,⟨Z877,(R u37 Z1906 37),(R u30 Z3178 30),Z4005⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4136 u120 120),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R Z1126 u94 94),(R u109 Z2358 109),Z3589⟩,⟨Z484,(R u96 Z1427 96),Z2655,Z3823⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2882,Z3948⟩,⟨Z903,(R u57 Z2074 57),Z3324,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4049 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,Z2205,Z3408⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,Z2465,Z3653⟩,⟨Z540,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2689,Z3875⟩,⟨Z791,(R (R Z1817 u97 97) u103 103),(R u122 (R u121 Z2979 121) 122),Z3972⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4089 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z994 u28 28),Z2243,Z3472⟩,⟨(R u1 Z398 1),(R u57 Z1245 57),Z2560,Z3713⟩,⟨Z596,(R (R Z1577 u32 32) u63 63),Z2764,Z3908⟩,⟨Z833,Z1855,(R u122 Z3093 122),Z3991⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,Z1051,Z2269,Z3546⟩,⟨Z460,(R Z1365 u28 28),(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z689,Z1605,(R Z2831 u63 63),Z3934⟩,⟨Z882,(R u37 Z1913 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4140 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),Z2367,Z3604⟩,⟨Z494,(R u96 Z1432 96),Z2659,Z3829⟩,⟨(R u71 Z733 71),Z1727,(R u57 Z2919 57),(R Z3953 u48 48)⟩,⟨Z908,Z2124,Z3331,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R Z2221 u123 123),Z3427⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1206 u32 32),(R Z2485 u128 128),Z3663⟩,⟨Z546,(R u30 Z1508 30),(R u37 Z2703 37),Z3896⟩,⟨Z797,Z1825,(R u57 Z3001 57),(R Z3976 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1010,Z2254,Z3491⟩,⟨(R u65 Z424 65),(R u57 Z1253 57),(R Z2567 u58 58),Z3722⟩,⟨(R (R Z621 u5 5) u45 45),(R u96 Z1582 96),Z2768,Z3919⟩,⟨(R (R Z859 u89 89) u113 113),Z1868,(R u57 Z3112 57),(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z184,(R Z4124 u120 120),Z184,Z184⟩,Z1076,(R u109 (R u101 Z2317 101) 109),Z3568⟩,⟨Z472,(R (R Z1391 u89 89) u123 123),Z2647,Z3786⟩,⟨(R Z701 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z3938 u63 63)⟩,⟨Z889,(R u37 (R u7 Z1974 7) 37),Z3275,Z4015⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4144,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),Z2382,Z3610⟩,⟨Z503,(R u96 Z1438 96),Z2663,Z3841⟩,⟨(R u71 Z742 71),Z1735,(R u57 Z2923 57),Z3957⟩,⟨Z915,(R Z2138 u58 58),Z3351,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z2226,Z3437⟩,⟨⟨(R u71 Z366 71),(R (R Z4164 u63 63) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1219 96),(R u57 Z2493 57),Z3670⟩,⟨(R Z569 u28 28),(R u30 Z1518 30),(R u37 Z2719 37),Z3900⟩,⟨(R u96 Z801 96),Z1839,(R u57 Z3014 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,Z2258,Z3506⟩,⟨Z450,(R (R Z1312 u28 28) u58 58),Z2615,Z3752⟩,⟨Z631,(R u96 Z1586 96),Z2777,Z3924⟩,⟨Z868,(R u37 Z1876 37),(R u30 Z3167 30),Z3999⟩⟩,⟨⟨⟨Z190,Z4132,Z190,Z190⟩,Z1118,Z2347,Z3574⟩,⟨Z479,Z1422,Z2651,Z3806⟩,⟨Z705,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2874,Z3942⟩,⟨Z895,(R Z2033 u48 48),Z3320,Z4020⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4148 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R u109 Z2412 109),Z3632⟩,⟨Z515,Z1447,Z2667,Z3860⟩,⟨(R u71 Z751 71),Z1765,(R u57 Z2928 57),Z3961⟩,⟨Z921,(R Z2143 u58 58),Z3382,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4046 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,Z940,Z2193,Z3390⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4153,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u71 Z1175 71),(R u109 Z2424 109),Z3645⟩,⟨Z526,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2683,Z3866⟩,⟨(R u96 Z787 96),Z1799,(R u122 (R u121 Z2976 121) 122),Z3968⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,Z2237,Z3469⟩,⟨Z386,(R u57 Z1239 57),Z2511,Z3707⟩,⟨Z593,Z1553,Z2757,Z3905⟩,⟨(R u1 Z814 1),Z1850,(R (R Z3075 u28 28) u58 58),Z3987⟩⟩,⟨⟨⟨Z155,Z4111,Z155,Z155⟩,(R Z1046 u5 5),Z2266,Z3521⟩,⟨Z455,(R Z1362 u28 28),Z2627,Z3775⟩,⟨(R u30 Z664 30),Z1594,Z2807,(R Z3931 u120 120)⟩,⟨Z878,(R u37 Z1907 37),(R Z3179 u58 58),Z4006⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4137,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R Z1128 u94 94),(R u109 Z2359 109),Z3601⟩,⟨Z490,Z1429,Z2656,Z3824⟩,⟨(R u7 Z716 7),Z1712,Z2883,Z3949⟩,⟨Z904,(R u57 Z2080 57),Z3325,(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R (R Z2217 u105 105) u123 123),Z3410⟩,⟨⟨(R u7 Z341 7),(R Z4157 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,Z2472,Z3656⟩,⟨Z541,(R u30 Z1505 30),Z2693,Z3876⟩,⟨(R u96 Z794 96),Z1818,(R u122 (R u121 Z2980 121) 122),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z995 u28 28),Z2250,Z3477⟩,⟨Z410,(R u57 Z1248 57),(R Z2562 u58 58),Z3715⟩,⟨Z597,(R (R Z1578 u32 32) u63 63),Z2765,Z3913⟩,⟨(R u65 Z840 65),Z1857,(R u122 Z3094 122),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,Z1054,Z2273,Z3550⟩,⟨Z467,(R Z1366 u28 28),(R (R Z2644 u113 113) u123 123),Z3782⟩,⟨Z696,(R u96 Z1637 96),(R Z2832 u63 63),Z3935⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4141,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),Z2368,Z3606⟩,⟨Z496,(R u96 Z1433 96),Z2660,Z3830⟩,⟨(R u71 Z736 71),Z1729,(R u57 Z2920 57),Z3954⟩,⟨Z909,Z2126,Z3335,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨⟨(R u71 Z363 71),(R Z4161 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1209,(R Z2486 u128 128),Z3665⟩,⟨Z548,(R u30 Z1509 30),(R u37 Z2706 37),Z3897⟩,⟨(R u96 Z798 96),Z1827,(R u57 Z3002 57),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4101 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1017,Z2255,Z3495⟩,⟨Z440,(R u57 Z1254 57),(R Z2590 u113 113),Z3724⟩,⟨Z626,(R u96 Z1583 96),Z2769,Z3921⟩,⟨Z864,Z1869,(R u57 Z3123 57),Z3996⟩⟩,⟨⟨⟨Z185,Z4126,Z185,Z185⟩,(R u30 Z1091 30),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3569⟩,⟨Z473,(R Z1392 u123 123),Z2648,Z3789⟩,⟨(R Z702 u94 94),(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2862,Z3939⟩,⟨Z891,Z2011,Z3317,(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4145,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1158 71),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3611⟩,⟨Z505,(R u96 Z1439 96),Z2664,Z3854⟩,⟨(R u71 Z745 71),Z1737,(R u57 Z2924 57),Z3958⟩,⟨Z917,(R Z2140 u58 58),Z3352,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4061 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z2227,Z3439⟩,⟨⟨(R u71 Z367 71),Z4165,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1220,(R u57 Z2497 57),Z3689⟩,⟨(R Z570 u28 28),(R u30 Z1519 30),Z2722,Z3901⟩,⟨Z802,Z1840,(R u57 Z3015 57),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,Z2259,Z3508⟩,⟨Z451,Z1328,Z2616,Z3756⟩,⟨(R u109 Z632 109),(R u96 Z1588 96),Z2797,(R Z3925 u48 48)⟩,⟨Z873,(R u37 Z1880 37),(R u30 Z3168 30),Z4000⟩⟩,⟨⟨⟨Z191,(R Z4133 u48 48),Z191,Z191⟩,Z1121,Z2348,Z3577⟩,⟨Z480,Z1423,Z2652,Z3811⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),Z2875,Z3943⟩,⟨Z897,Z2055,Z3321,Z4022⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4149 u48 48) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2414,Z3633⟩,⟨Z519,(R u30 Z1452 30),Z2676,Z3861⟩,⟨Z754,Z1773,(R (R u57 Z2929 57) u58 58),Z3962⟩,⟨Z922,(R Z2165 u105 105),Z3384,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,Z2194,Z3401⟩,⟨⟨Z334,(R Z4154 u120 120),Z334,Z334⟩,Z1182,Z2427,Z3651⟩,⟨Z529,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2687,Z3868⟩,⟨Z788,(R (R Z1813 u97 97) u103 103),(R u122 (R u121 Z2977 121) 122),Z3969⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z992 u28 28),Z2238,Z3470⟩,⟨Z387,(R u57 Z1242 57),Z2541,Z3708⟩,⟨Z594,Z1564,Z2758,Z3906⟩,⟨(R u1 Z821 1),Z1853,(R (R Z3076 u28 28) u58 58),Z3988⟩⟩,⟨⟨⟨Z157,Z4112,Z157,Z157⟩,(R Z1047 u5 5),Z2267,Z3524⟩,⟨Z456,(R Z1363 u28 28),Z2630,Z3776⟩,⟨(R u30 Z668 30),Z1597,Z2810,(R Z3932 u120 120)⟩,⟨Z879,(R u37 Z1910 37),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4138,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1135 7),(R u109 Z2362 109),Z3602⟩,⟨Z491,Z1430,Z2657,Z3825⟩,⟨(R u7 Z722 7),Z1723,Z2884,Z3951⟩,⟨Z905,Z2117,Z3327,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨⟨(R u7 Z342 7),(R Z4158 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1195,(R Z2482 u128 128),Z3658⟩,⟨Z543,(R u30 Z1506 30),(R Z2696 u120 120),Z3881⟩,⟨Z795,Z1821,(R u122 (R u121 Z2981 121) 122),Z3974⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4095 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u28 28),Z2251,Z3479⟩,⟨(R u65 Z415 65),(R u57 Z1250 57),(R Z2563 u58 58),Z3716⟩,⟨Z598,(R u96 Z1580 96),Z2766,Z3916⟩,⟨(R u65 Z843 65),Z1861,(R (R Z3103 u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z163,(R Z4118 u48 48),Z163,Z163⟩,(R (R Z1072 u69 69) u117 117),(R u109 (R u101 Z2304 101) 109),Z3563⟩,⟨Z469,(R (R Z1389 u89 89) u123 123),(R Z2645 u123 123),Z3783⟩,⟨(R Z699 u94 94),(R u96 Z1638 96),Z2850,Z3936⟩,⟨Z885,(R u37 (R u7 Z1971 7) 37),(R (R Z3262 u123 123) u128 128),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4142,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1146 7),Z2371,Z3608⟩,⟨Z497,Z1434,Z2661,Z3833⟩,⟨(R u71 Z739 71),Z1732,(R u57 Z2921 57),Z3955⟩,⟨Z913,Z2132,Z3337,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4058 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z964,Z2223,Z3433⟩,⟨⟨(R u71 Z364 71),(R Z4162 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1210 96),(R Z2487 u128 128),Z3666⟩,⟨Z550,(R u30 Z1510 30),(R u37 Z2712 37),Z3898⟩,⟨Z799,Z1830,(R u57 Z3003 57),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1018,Z2256,Z3498⟩,⟨Z444,Z1288,Z2594,Z3746⟩,⟨Z628,(R u96 Z1584 96),Z2770,Z3922⟩,⟨Z865,Z1870,Z3158,Z3997⟩⟩,⟨⟨⟨Z186,Z4128,Z186,Z186⟩,Z1105,Z2329,Z3570⟩,⟨Z477,(R (R Z1393 u89 89) u123 123),Z2649,Z3792⟩,⟨(R Z703 u94 94),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2863,Z3940⟩,⟨Z892,Z2023,Z3318,Z4017⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4146 u63 63),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1161 71),(R u109 Z2409 109),Z3613⟩,⟨Z509,Z1440,Z2665,Z3858⟩,⟨(R u71 Z748 71),(R (R Z1761 u97 97) u102 102),(R u57 Z2926 57),(R Z3959 u63 63)⟩,⟨Z918,(R Z2141 u58 58),Z3353,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z2231,Z3443⟩,⟨⟨(R u71 Z368 71),(R Z4166 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1222 96),(R u57 Z2499 57),Z3690⟩,⟨(R Z571 u28 28),(R u30 Z1520 30),Z2753,Z3902⟩,⟨(R u96 Z803 96),Z1842,Z3052,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z2260,Z3509⟩,⟨Z452,(R (R Z1335 u89 89) u94 94),Z2618,Z3763⟩,⟨(R u109 Z635 109),(R u96 Z1589 96),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z3926 u48 48)⟩,⟨Z875,(R u37 Z1883 37),(R u30 Z3173 30),Z4001⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R Z1123 u94 94),(R (R Z2353 u45 45) u48 48),Z3578⟩,⟨Z482,(R u96 Z1425 96),Z2653,Z3820⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z2880,Z3944⟩,⟨Z901,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3322,Z4023⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4150 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2415,Z3635⟩,⟨Z520,(R u30 Z1456 30),Z2677,Z3862⟩,⟨Z758,Z1787,(R u122 (R u121 Z2973 121) 122),Z3963⟩,⟨Z926,Z2170,Z3385,(R Z4043 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
