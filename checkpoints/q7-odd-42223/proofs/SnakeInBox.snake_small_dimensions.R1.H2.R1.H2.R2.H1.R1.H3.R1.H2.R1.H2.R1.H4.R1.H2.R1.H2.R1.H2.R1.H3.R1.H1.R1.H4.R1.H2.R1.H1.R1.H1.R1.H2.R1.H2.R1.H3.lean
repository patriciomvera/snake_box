import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (lf 155653) (lf 15906218149) (lf 123709890977949) (lf 3293455)) (node (lf 927837191354318982) (lf 1126004372998013082) (lf 1071984270166769830) (lf 1695879)) (node (lf 7969822186296669536392) (lf 15638143173) (lf 139104396091565) (lf 125355869110316)) (node (lf 55528088969221) (lf 1728659) (lf 8389615723) (lf 139653412798566))) (node (node (lf 4630683653) (lf 12819226791) (lf 1576312102422429726) (lf 3326251)) (node (lf 1812111379) (lf 69823216705583) (lf 16175145191) (lf 92369177608216)) (node (lf 2214846491) (lf 1679555) (lf 110620845065368920025317422) (lf 1695811)) (node (lf 8412490009117514285188) (lf 14564253847) (lf 9372081034554964132026) (lf 8412490009117514285188))) (node (node (lf 22541666230281) (lf 132503030849709) (lf 1859683) (lf 3178833)) (node (lf 10537312403) (lf 4161142816) (lf 16040943787) (lf 102265050841116)) (node (lf 2214846493) (lf 7315496973) (lf 508967238012370992) (lf 17047249022)) (node (lf 26940786663433) (lf 123709622493337) (lf 572024230805094462) (lf 26940786663433))) (node (node (lf 95117487743109) (lf 12752191654) (lf 468429893160960036) (lf 3187075)) (node (lf 10671562903) (lf 15369609413) (lf 68726792429645) (lf 11274936360)) (node (lf 2617548835) (lf 1513254010252525584) (lf 974899) (lf 125358553464916)) (node (lf 10994736874783114616866) (lf 14698569883) (lf 3187075) (lf 10994736874783114616866)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 139103322218709) (lf 3195163)) (node (lf 3288473609) (lf 12550774941) (lf 7047274597) (lf 1835143)) (node (lf 50031738707987) (lf 1044953874766020744) (lf 130307497500845) (lf 139649520484396)) (node (lf 11342749859) (lf 414379549934632980) (lf 8523833435) (lf 11342749859))) (node (node (lf 13221666949) (lf 3288719405) (lf 17114603743) (lf 3309887)) (node (lf 10403111059) (lf 12819325087) (lf 132506789388457) (lf 13087473688)) (node (lf 4228112411) (lf 1925327) (lf 140203907735787) (lf 14228676692)) (node (lf 56628003282983) (lf 118761350283414) (lf 8389607532) (lf 56628003282983))) (node (node (lf 9731907717) (lf 132503030833297) (lf 6913024035) (lf 3244381)) (node (lf 10537345173) (lf 680003) (lf 62129722712165) (lf 13892812828)) (node (lf 2214797329) (lf 15906611405) (lf 132507192107185) (lf 1835215)) (node (lf 468400752277356552) (lf 6376104027) (lf 141304358756543) (lf 468400752277356552))) (node (node (lf 647199) (lf 1515689) (lf 1044961022799544484) (lf 10469212167)) (node (lf 1302679) (lf 15369543813) (lf 110016382146554406048989228) (lf 125355600674856)) (node (lf 11476967587) (lf 132506252353741) (lf 811059) (lf 139652204838996)) (node (lf 1053944579064430763) (lf 68725718605909) (lf 3285391) (lf 1053944579064430763)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 139103322218653) (lf 3277089)) (node (lf 10805715085) (lf 2072733) (lf 7047274537) (lf 15436144742)) (node (lf 837756402579759250) (lf 745549) (lf 1957999) (lf 13893058618)) (node (lf 15369281699) (lf 117112149942421) (lf 16980599019) (lf 15369281699))) (node (node (lf 319495) (lf 62125695672361) (lf 17114587295) (lf 3227973)) (node (lf 46730922074131) (lf 17114325167) (lf 7449976939) (lf 15033630744)) (node (lf 14966595743) (lf 1053962173398220994) (lf 140203773485287) (lf 15302418532)) (node (lf 11745435815) (lf 5973385241) (lf 16980599021) (lf 11745435815))) (node (node (lf 92919001391241) (lf 3959840803) (lf 15772475619) (lf 3318163)) (node (lf 14295474325) (lf 1728707) (lf 59930565189677) (lf 126454307012636)) (node (lf 123705863954585) (lf 647239) (lf 9445818464107210014928) (lf 15436734566)) (node (lf 128105521160359) (lf 6376087579) (lf 1153061708313116862) (lf 128105521160359))) (node (node (lf 1302673) (lf 1531963) (lf 61029808365607) (lf 11543085063)) (node (lf 144128933447761928) (lf 1630279) (lf 132507057873069) (lf 139649252048936)) (node (lf 15235113123) (lf 132506252353681) (lf 2056403) (lf 16913268860)) (node (lf 59926672416781) (lf 51132995575837) (lf 3227913) (lf 59926672416781)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 9298167940976811344028) (lf 3227943)) (node (lf 11879587985) (lf 4228341791) (lf 7584161833) (lf 16912539772)) (node (lf 144131132739452940) (lf 745539) (lf 69826572574767) (lf 126456320278586)) (node (lf 125905424130181) (lf 990910679573217428) (lf 17114816731) (lf 125905424130181))) (node (node (lf 1368199) (lf 7583703081) (lf 9445746397716005191840) (lf 3244363)) (node (lf 10182981046450943836164) (lf 4161142816) (lf 16040960235) (lf 138548666662936)) (node (lf 12819095703) (lf 7315529805) (lf 62129856946225) (lf 16107724912)) (node (lf 15503515811) (lf 1843417) (lf 16980484317) (lf 15503515811))) (node (node (lf 6198790635083801870468) (lf 1351829) (lf 1876069) (lf 3285391)) (node (lf 17044108140563) (lf 55531042021381) (lf 62129722662957) (lf 94569274638376)) (node (lf 123705863905425) (lf 1695943) (lf 9445818464106941382832) (lf 16913129596)) (node (lf 8560118009301034123400) (lf 16846135515) (lf 141304358904033) (lf 8560118009301034123400))) (node (node (lf 1433735) (lf 549471593488007194) (lf 4353927054535982366758) (lf 548871)) (node (lf 396334361072533512) (lf 15637995717) (lf 139104396091621) (lf 11543371820)) (node (lf 55528088969251) (lf 1745107) (lf 974951) (lf 138553766936676)) (node (lf 11879686315) (lf 12839492372788972978204) (lf 3162383) (lf 11879686315))))) (node (node (node (node (lf 548869) (lf 8707655931444491223180) (lf 139103053766869) (lf 3326223)) (node (lf 1187857) (lf 1532077) (lf 1071983720075411622) (lf 14227767303)) (node (lf 7969822190145161576584) (lf 1044953874766020804) (lf 132507057627309) (lf 126455380754476)) (node (lf 55528357404677) (lf 14698569875) (lf 8389615707) (lf 138554572243056))) (node (node (lf 4630814725) (lf 16040452263) (lf 15101321435) (lf 3178801)) (node (lf 1812127763) (lf 69823216705567) (lf 132506789404841) (lf 94568200896536)) (node (lf 4228128799) (lf 1794253) (lf 110621361578709332567638062) (lf 1597519)) (node (lf 1368103) (lf 14967005383) (lf 2072701) (lf 1368103))) (node (node (lf 9739988966106397196292) (lf 132503030849705) (lf 6913040483) (lf 3211601)) (node (lf 117108525670547) (lf 393248) (lf 15772442795) (lf 10469531676)) (node (lf 2214846489) (lf 14027432133) (lf 508966138500743216) (lf 14227767375)) (node (lf 216195324652584968) (lf 14564368537) (lf 572024230804963390) (lf 216195324652584968))) (node (node (lf 112709673787525) (lf 12752191638) (lf 486445941139210276) (lf 3219847)) (node (lf 10671562903) (lf 13758931077) (lf 68726792429613) (lf 13892911144)) (node (lf 2885984291) (lf 15101206733) (lf 1007715) (lf 126458065109076)) (node (lf 102815948431523) (lf 16846119067) (lf 3195139) (lf 102815948431523)))) (node (node (node (lf 1204357) (lf 4228243499) (lf 123709890928797) (lf 3244315)) (node (lf 5435957257) (lf 16980074669) (lf 57731273498665) (lf 15301640199)) (node (lf 10404368998033204142098) (lf 1044953874766004360) (lf 139104127393965) (lf 12482797626)) (node (lf 125905424130211) (lf 396363501956268052) (lf 8523833403) (lf 125905424130211))) (node (node (lf 13221798021) (lf 3288719401) (lf 15101321375) (lf 3350935)) (node (lf 945840594210685075) (lf 17114325179) (lf 15638241449) (lf 10201194520)) (node (lf 6375596055) (lf 1794243) (lf 140203907735783) (lf 1835075)) (node (lf 10847144907794593103878) (lf 122060287819926) (lf 8389607516) (lf 10847144907794593103878))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 15504023779) (lf 3277149)) (node (lf 10268876933) (lf 811075) (lf 68727060930667) (lf 116558702215196)) (node (lf 10625473221738958618640) (lf 8707854109071898083468) (lf 132507192074449) (lf 15301640271)) (node (lf 97318121824421) (lf 6241869907) (lf 1153061709118554334) (lf 97318121824421))) (node (node (lf 647215) (lf 1515673) (lf 1062975421309026468) (lf 10470088732)) (node (lf 1253401) (lf 125908377247941) (lf 110016824881924623630434348) (lf 126455112319016)) (node (lf 15235063971) (lf 132505178579089) (lf 679987) (lf 15302656100)) (node (lf 1417261) (lf 51133398294557) (lf 3326211) (lf 1417261)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 139103053717709) (lf 3195173)) (node (lf 10805715081) (lf 138550948757660) (lf 7584161893) (lf 16107044871)) (node (lf 981871590655615122) (lf 876621) (lf 69826572574827) (lf 116560715481146)) (node (lf 11611218085) (lf 119311307415701) (lf 16980599003) (lf 11611218085))) (node (node (lf 581639) (lf 3288702993) (lf 9371954918371161129118) (lf 3342663)) (node (lf 15944596496389) (lf 17114325151) (lf 7315742819) (lf 125354526933016)) (node (lf 10671579287) (lf 1679437) (lf 8855513644349823500462) (lf 15435874371)) (node (lf 127005338443943) (lf 15101272277) (lf 16980599005) (lf 127005338443943))) (node (node (lf 10268844169) (lf 3959840787) (lf 15504007331) (lf 3342687)) (node (lf 14295408773) (lf 1859779) (lf 68726792478765) (lf 131951865233436)) (node (lf 88521223381137) (lf 778319) (lf 9445818464107210014896) (lf 16107044943)) (node (lf 6789194545579406164104) (lf 6107586587) (lf 1148555359906676926) (lf 6789194545579406164104))) (node (node (lf 1433745) (lf 549473243359494186) (lf 4353927054535982596166) (lf 11543830572)) (node (lf 396334361072549908) (lf 1468216364241534982) (lf 139104127639781) (lf 102266124582956)) (node (lf 1017906985415508131) (lf 1728595) (lf 1859795) (lf 17047486590)) (node (lf 216197523944275980) (lf 68725718556701) (lf 3178765) (lf 216197523944275980)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 9298154428528259072156) (lf 3309863)) (node (lf 14027071633) (lf 8523341883) (lf 132506789404901) (lf 17046683655)) (node (lf 414348759850500116) (lf 876635) (lf 69826438324327) (lf 131953878499386)) (node (lf 11611185285) (lf 972894631594852500) (lf 17114816699) (lf 11611185285))) (node (node (lf 1630343) (lf 7583703057) (lf 9445746397716005126304) (lf 3260747)) (node (lf 86321931657363) (lf 507952) (lf 15906726115) (lf 139648178307096)) (node (lf 14966579351) (lf 6241755205) (lf 508967238281003088) (lf 16912449603)) (node (lf 15503581351) (lf 15101272217) (lf 1153060609606910172) (lf 15503581351))) (node (node (lf 9887797112474236461060) (lf 12349374612) (lf 59930162274341) (lf 3309935)) (node (lf 1252017190627065862) (lf 11953868503918561476612) (lf 68727060930637) (lf 102265856147496)) (node (lf 725166411895472272) (lf 1827023) (lf 9445818463007429755056) (lf 17046683727)) (node (lf 8560118009301034107016) (lf 14967070931) (lf 141304224686305) (lf 8560118009301034107016))) (node (node (lf 1433759) (lf 4501284809600976371738) (lf 1071984270166999238) (lf 1597575)) (node (lf 84122774184073) (lf 13356277897) (lf 132507057823949) (lf 13892943916)) (node (lf 55528357404707) (lf 14698586323) (lf 8523800679) (lf 139653278580836)) (node (lf 15906218155) (lf 105181121517887267174711324) (lf 3211535) (lf 15906218155))))) (node (node (node (node (lf 548883) (lf 3288719403) (lf 121510733455517) (lf 3227925)) (node (lf 1140957193) (lf 1532061) (lf 1908841) (lf 14228185172)) (node (lf 7969822190145161560200) (lf 1044949476048404616) (lf 139104127590605) (lf 131952938975276)) (node (lf 10773348923200854310916) (lf 1744981) (lf 8389615675) (lf 139654083887216))) (node (node (lf 10000343173) (lf 16040583343) (lf 140202833862875) (lf 3326257)) (node (lf 3025491222364862709779) (lf 11732696719070832476190) (lf 15638257833) (lf 102264782405656)) (node (lf 6375612447) (lf 1925325) (lf 110621361574202983892762670) (lf 1695939)) (node (lf 25841275035683) (lf 122060287918278) (lf 68727732019293) (lf 25841275035683))) (node (node (lf 9740061023700435124228) (lf 97318390276241) (lf 7181475939) (lf 3244369)) (node (lf 14295408787) (lf 565315) (lf 9224444023324234498218) (lf 13087506460)) (node (lf 2214830105) (lf 14832738501) (lf 141303419363565) (lf 14228774996)) (node (lf 468400752277372964) (lf 15101272217) (lf 572024230268092478) (lf 468400752277372964))) (node (node (lf 385041) (lf 12349390998) (lf 1062977070778040516) (lf 10200743943)) (node (lf 1253527) (lf 15369674949) (lf 59930162339885) (lf 116559507521576)) (node (lf 2886000675) (lf 16174948557) (lf 1007699) (lf 131955623329876)) (node (lf 837765199746654370) (lf 9224371956933029675162) (lf 3227907) (lf 837765199746654370)))) (node (node (node (lf 1597573) (lf 7449468971) (lf 139103322218701) (lf 3277083)) (node (lf 3288604689) (lf 1417373) (lf 7584161895) (lf 15301927012)) (node (lf 10404369013426501148690) (lf 647245) (lf 8855504637150434525356) (lf 13087752250)) (node (lf 11611185315) (lf 414379549934518292) (lf 8255135803) (lf 11611185315))) (node (node (lf 73735) (lf 7583703087) (lf 140202833862815) (lf 3178821)) (node (lf 1220629) (lf 140200551866543) (lf 16175145129) (lf 13892780056)) (node (lf 10805829783) (lf 1925315) (lf 132507192058031) (lf 1835203)) (node (lf 11342766243) (lf 122059885166742) (lf 8389492828) (lf 11342766243))) (node (node (lf 10268778629) (lf 797232803100295312) (lf 15772459235) (lf 3211615)) (node (lf 14295441557) (lf 1614019) (lf 62129722712109) (lf 15033663516)) (node (lf 88521357631641) (lf 1695823) (lf 132507192074417) (lf 15302516836)) (node (lf 128104447402149) (lf 8255152219) (lf 1153061709118554302) (lf 128104447402149))) (node (node (lf 9961593105864873607174) (lf 12416524441) (lf 1062977070777794724) (lf 11274616839)) (node (lf 18143619768329) (lf 125908377182341) (lf 132507057873125) (lf 131952670539816)) (node (lf 11476983971) (lf 16175079633) (lf 549504032302579762) (lf 15436873830)) (node (lf 59926403964965) (lf 68725718605853) (lf 3350935) (lf 59926403964965)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 121510330736797) (lf 3227941)) (node (lf 11879456905) (lf 1564735) (lf 62129454227497) (lf 16107233392)) (node (lf 1286173) (lf 745551) (lf 69826572574823) (lf 15033909306)) (node (lf 11342749829) (lf 121510330671253) (lf 16980598971) (lf 11342749829))) (node (node (lf 1122439) (lf 7583703085) (lf 9445746397716005191888) (lf 3162443)) (node (lf 46731190542357) (lf 1144019321196232862) (lf 7315742763) (lf 126454038577176)) (node (lf 12819095707) (lf 5436448837) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 15503532199) (lf 1777877) (lf 17249050861) (lf 15503532199))) (node (node (lf 11342585993) (lf 1515685) (lf 15772442787) (lf 3309933)) (node (lf 7822122132367603810436) (lf 1613893) (lf 68727060930661) (lf 138548935098396)) (node (lf 123705863938201) (lf 909391) (lf 8892402629997261095088) (lf 16107823216)) (node (lf 8560118009301034123428) (lf 14967087323) (lf 141304359002353) (lf 8560118009301034123428))) (node (node (lf 1695889) (lf 549473243359494170) (lf 4353927054535982596134) (lf 12482723847)) (node (lf 396330512580509704) (lf 1892551) (lf 130307900350637) (lf 11543273516)) (node (lf 1351717) (lf 6107603027) (lf 16779067602) (lf 126459138850916)) (node (lf 486415151055323172) (lf 68725718491165) (lf 3195149) (lf 486415151055323172)))) (node (node (node (lf 2483134469) (lf 12819226795) (lf 9298167940976408625308) (lf 3326247)) (node (lf 14027202705) (lf 8523341871) (lf 15638257893) (lf 17046757502)) (node (lf 414348759850500108) (lf 12175328519692063703106) (lf 69826438324271) (lf 138550948364346)) (node (lf 15369347237) (lf 990909030104334484) (lf 16846250171) (lf 15369347237))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 9445746397715736690848) (lf 3293515)) (node (lf 10268876947) (lf 507936) (lf 16040943843) (lf 92369446043676)) (node (lf 14966841503) (lf 7315497029) (lf 508967238281003056) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 1777817) (lf 2089087) (lf 8486285992611741450374))) (node (node (lf 9887797121270329483268) (lf 12819161239) (lf 486445941139456068) (lf 3342703)) (node (lf 10268893331) (lf 11953940561512599404548) (lf 68727060930605) (lf 11274838056)) (node (lf 1008894837821505688) (lf 1958095) (lf 1007735) (lf 17047347326)) (node (lf 32438613270563) (lf 16846151899) (lf 141304291885296) (lf 32438613270563))) (node (node (lf 1695903) (lf 12819325099) (lf 1071984270166999206) (lf 1695751)) (node (lf 6789122479188201341064) (lf 14027382921) (lf 132507057823917) (lf 116559775957036)) (node (lf 24741763391493) (lf 14295916691) (lf 2056315) (lf 131956831289446)) (node (lf 11879686309) (lf 123709890978005) (lf 3244303) (lf 11879686309))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 123709890928845) (lf 3277079)) (node (lf 2214731785) (lf 2072763) (lf 62129454243941) (lf 1835015)) (node (lf 50031738724379) (lf 1044953874094915720) (lf 139104127590573) (lf 138550008840236)) (node (lf 95119098552483) (lf 414379549934633028) (lf 8523833451) (lf 139654889193596))) (node (node (lf 13221568645) (lf 1450033) (lf 123710025195679) (lf 3277119)) (node (lf 10134659219) (lf 12819325103) (lf 16175145189) (lf 10201096216)) (node (lf 2080595991) (lf 1794255) (lf 132507192090855) (lf 14227767363)) (node (lf 56627600613411) (lf 122060287918230) (lf 68727664902236) (lf 56627600613411))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 6778806307) (lf 3195229)) (node (lf 86321931657349) (lf 581699) (lf 1941613) (lf 10469629980)) (node (lf 2214830097) (lf 15906480325) (lf 132507192107217) (lf 1835087)) (node (lf 468400752277372936) (lf 1794139) (lf 572022031244836926) (lf 468400752277372936))) (node (node (lf 647185) (lf 12752044182) (lf 1062977070778040484) (lf 10201653272)) (node (lf 1237139) (lf 14295801989) (lf 68726792233005) (lf 15033761832)) (node (lf 11208532131) (lf 14027432081) (lf 811091) (lf 138552693194836)) (node (lf 1053937981860438178) (lf 1810525) (lf 3252619) (lf 1053937981860438178)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 123709890863261) (lf 3178785)) (node (lf 5436088337) (lf 2072749) (lf 62129454243881) (lf 15435874311)) (node (lf 102814874558611) (lf 630851) (lf 9298226494919463764140) (lf 12482895930)) (node (lf 125905692565667) (lf 119311307530437) (lf 17114833147) (lf 125905692565667))) (node (node (lf 188423) (lf 3288703017) (lf 17114587355) (lf 3195205)) (node (lf 15944596496403) (lf 140200551866527) (lf 1925227) (lf 116558433779736)) (node (lf 12819112095) (lf 1925339) (lf 140203907735727) (lf 15301640259)) (node (lf 127004935774371) (lf 1777753) (lf 17249050875) (lf 127004935774371))) (node (node (lf 11342520453) (lf 1080961229026328720) (lf 15369789603) (lf 3277151)) (node (lf 10537312389) (lf 1630403) (lf 68726792478821) (lf 125354795368476)) (node (lf 123705863954589) (lf 663631) (lf 141303419347121) (lf 15435874383)) (node (lf 101716705222823) (lf 6241869851) (lf 1153061709118423230) (lf 101716705222823))) (node (node (lf 1187975) (lf 12416524441) (lf 1892455) (lf 11275395112)) (node (lf 18143619751945) (lf 8412670172895966150788) (lf 139104396091627) (lf 138549740404776)) (node (lf 15235080355) (lf 15101206673) (lf 2056419) (lf 16107962480)) (node (lf 26941055082509) (lf 68725718556749) (lf 3178761) (lf 26941055082509)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 139103053717661) (lf 3211559)) (node (lf 14026940553) (lf 4228341807) (lf 7047258153) (lf 16912449543)) (node (lf 51129237069845) (lf 876623) (lf 62129856897071) (lf 125356808634426)) (node (lf 15369314469) (lf 990910679573217476) (lf 17114816747) (lf 15369314469))) (node (node (lf 1237127) (lf 3288670225) (lf 8302034753247350751392) (lf 3195211)) (node (lf 46730922074117) (lf 4228259873) (lf 7449960491) (lf 131951596797976)) (node (lf 14966579355) (lf 6241787981) (lf 1974385) (lf 16107044931)) (node (lf 11745419427) (lf 14564368537) (lf 17249050845) (lf 11745419427))) (node (node (lf 11342651529) (lf 1515669) (lf 8634112179769926238370) (lf 3211631)) (node (lf 1237015) (lf 55531042086981) (lf 62129722662989) (lf 139648446742556)) (node (lf 123705863938193) (lf 1712335) (lf 9445818464107209818288) (lf 16912449615)) (node (lf 8560118005452542083208) (lf 14832853203) (lf 141304359002337) (lf 8560118005452542083208))) (node (node (lf 1302663) (lf 549473243359428634) (lf 4353900032388126785574) (lf 12483354682)) (node (lf 396334361072549896) (lf 14027382981) (lf 139104127639725) (lf 13087637548)) (node (lf 24741763391523) (lf 5704933395) (lf 1040503) (lf 131956697071716)) (node (lf 486415151055323148) (lf 12839352759550854397980) (lf 3326221) (lf 486415151055323148)))) (node (node (node (lf 2483200005) (lf 16040452267) (lf 1826911) (lf 3309867)) (node (lf 7674638256168252833928) (lf 8523341855) (lf 128108608659625) (lf 85772107743256)) (node (lf 414348759850450956) (lf 1695949) (lf 69826438291503) (lf 139650460008506)) (node (lf 15369281669) (lf 990910679573102740) (lf 16846119099) (lf 15369281669))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 9445746396616225063072) (lf 3342667)) (node (lf 117108257235091) (lf 4161142816) (lf 16846282987) (lf 94568469331996)) (node (lf 1318945) (lf 7315628109) (lf 508967238280806448) (lf 17046683715)) (node (lf 1384489) (lf 15101272277) (lf 572024230805094494) (lf 1384489))) (node (node (lf 86321394720901) (lf 104465954029718) (lf 486445941139456036) (lf 3252619)) (node (lf 10268893331) (lf 14295867589) (lf 62129722466349) (lf 13087604776)) (node (lf 1008894837687255184) (lf 1712209) (lf 974931) (lf 15034122324)) (node (lf 58827831877675) (lf 14967070875) (lf 141304157569248) (lf 58827831877675))) (node (node (lf 1695919) (lf 16845889723) (lf 1044962122311188646) (lf 1105999)) (node (lf 7969822190145161576596) (lf 15637995657) (lf 139104396091597) (lf 15033794604)) (node (lf 55528357437477) (lf 1794259) (lf 8523849851) (lf 138553901154406)) (node (lf 15906250925) (lf 139103322218715) (lf 3260687) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df23c4c2350575 0x1dda3c5c4930912 0x1e2e3c58775091a 0x623c6c2e5072d) (w 0x53c040432d865a 0x1984311478f82ae 0x16142d446238bf2 0x1e4e197841a8f23)) (q (w 0xcc23cac4090b75 0x17923cbc3ff081a 0x179e00385e58bce 0x6823ccc16b08ad) (w 0x10ea005c00b0026 0x67423341a186e2 0x17b4301479b89fa 0x180e31985ed80da))) (q (q (w 0x16aa319c1590101 0xdf41cc479d87e6 0xde41d240bf817e 0x1e8606082928f3f) (w 0xb0a3d1c379074d 0x1e9e11787a5828a 0x1ea6225849f08f9 0xe623d5c4090731)) (q (w 0xe3c23447ad8816 0x198c31b438f8ae6 0x1b418e85fb0f5f 0x4de09b81128f63) (w 0x75a3d9c4550ae9 0x1ed6255826f032e 0x1c3638686770031 0x2023dbc36d087d)))) (q (q (q (w 0xc223dcc6850e8a 0x1ca400c47bb86da 0x1ef60c987008e53 0x18223dfc2e108d5) (w 0xb9423546098cc6 0xd5c1ac83088f83 0x4be09780808f87 0xb3c18347c5842e)) (q (w 0x11823e3c019059a 0x9923e4c4430912 0xb9423447cb835a 0x1f3e2c285aa8f9b) (w 0x15fc3e8c4e30b51 0x1f5617a83a88fa7 0x17323ebc59b0501 0x163c2dd47d98a56))) (q (q (w 0x1f7629780808fb7 0x1f7e1a383450b75 0x76a3f0c2b304c5 0x119a3f1c193048e) (w 0x112c23247e589f2 0x1fa60c581d68fcf 0x2023f5c24303b1 0xf1421f47ed8362)) (q (w 0x164c19847ef86da 0xd8c21f47f18b22 0x1fce155826286c7 0x173a3fac571074d) (w 0x1fe62eb87f78852 0xab615682af0101 0xc72157c19704b5 0x113c23347fb8c6e))))) (q (q (q (q (w 0x1ffe17284648ffb 0x1562400c3e70739 0x1d7a401c52f0486 0x9ca402c7650bb6) (w 0x15742e248078b16 0x21c16045c58b8e 0x1c40af45c78112 0x4d4088415d82ba)) (q (w 0x4d62bf85a88223 0x1f520afc44308bd 0x18d418e480981ca 0xbd41d546358bc2) (w 0x20360da847c9017 0x203e02682e7060d 0x2046276844d08c9 0xe5a409c2430101))) (q (q (w 0x4fc15e481586f6 0x20662778550902f 0x13fc2a8481b8a52 0x207e2118434903b) (w 0x112c172849d08d1 0x208e1bd839c9043 0x202412c2eb072d 0x75a413c1310132)) (q (w 0x13542d448298332 0x17fc32c86269057 0xd82313c06d054a 0x1b42fc85e10c82) (w 0x208e20188228bc3 0x20b622f85630b51 0x11fa417c49f03a9 0x20c622582f5093a)))) (q (q (q (w 0x18ca419c0e504c9 0x35c079463382a2 0x11a241bc265106b 0x1e5c2dd483985d2) (w 0x18ea41dc56f089a 0x192c2f4c31d0bd2 0x20f60be81c88c77 0x98241fc2eb08d5)) (q (w 0xf141b14841835a 0x210e256855a86c7 0x98a422c49f08cd 0x119a423c0e504da) (w 0x1e02424c56f0956 0x394131484b8af2 0x213e11a82c2909b 0x159e23085670715))) (q (q (w 0xea2428c1a30389 0x110c22e485381ca 0x215e0a282bc90ab 0x99231cc6390639) (w 0x126c233485981ce 0x14f4288880c90b7 0x1c22406c56f046a 0x1294406885d851e)) (q (w 0x20362c7815f0f02 0x163c40684d910b9 0x5141b186ba901b 0x6d41304363827e) (w 0xa5442fc26910bb 0x14d43b983630572 0x15442ad8219044e 0xa442d785b30dae)))))) (q (q (q (q (q (w 0x1fc41b284ff0b22 0x163c25687410eba 0x163c40687850573 0x1b5c1b182c2901b) (w 0x176c2ad8291044e 0x13fc1b287730f2e 0x203424284930f0a 0x1d043ae87f10b22)) (q (w 0x85c15a43658b1e 0x6b4132826101c2 0x74a10bc5950b1e 0x32c00c8217035a) (w 0x15c137825b017a 0x5d42c7869d0e82 0x213c3c2421786ca 0x1c240a282b906cb))) (q (q (w 0x1aec148828f0dae 0x212210bc58f042e 0x1dea15cc505032e 0x1d743f882b9042e) (w 0x98210bc58f0e82 0x71414a82b98346 0x203613588328f2f 0x8bc16148498346)) (q (w 0x85c378870910c3 0xa5442642178b1e 0xd8c147821690c7 0x163c3a0875d0fe2) (w 0x1b5c3b985b30b5e 0x1b5a10bc2910b1e 0x110c23943638522 0x17ee2fd806c8b5f)))) (q (q (q (w 0x1fc6147884f0e11 0xe22311c62300d9 0x88409748658aca 0xf92097c26504c6) (w 0xed41cc48678806 0x18fc18e486986f2 0xeac1bf84328c7f 0x114c2ba44338752)) (q (w 0x21b6295847a90d7 0x18c22f8c65f0be1 0x9740ec46318cbe 0x92c02a81d890df) (w 0x21ce26081e690e3 0x21b233bc6770101 0x15fc2d548758896 0x20a6027882890ef))) (q (q (w 0x106620e83230831 0x1dda20ec4a708c9 0xe1a43cc4e309ba 0x156243dc5ab0aca) (w 0x1e4a43ec35d06ae 0x3940814325864a 0x21fe1b7843c8f27 0x220615882b30101)) (q (w 0x12fc13081b50a65 0x12fe2e885cf06ba 0x220e16682cf0605 0x212a442c5710b95) (w 0x20c4359484b8aee 0x12e41984887836a 0x22262ac855b0692 0x98c13080e10fd9))))) (q (q (q (q (w 0xd741ac84808fdb 0xee43fa85ce9117 0x45420d47f58852 0xbbe16682ee8837) (w 0x170a441c8831111 0x140c2ab48898afe 0x17fe32c85fe911b 0x11e2309c6630c25)) (q (w 0x14c42e646598a2a 0x17e4330860e911f 0x13f4236489180da 0x22562bf85a69127) (w 0x41244bc5290b99 0x1c4433b489980ae 0xdc01c825e8cef 0x226e07283aa84bf))) (q (q (w 0x12fe25f81b104c1 0x227601b803904cd 0x195a44fc0e904c5 0xc7429086370cc6) (w 0x1c2f2860a8c6f 0x42c13c45e58216 0x92412080808c17 0xdb41dc84348483)) (q (w 0x3fa450c4290caf 0x39c13148a3878a 0x229e2278172914b 0x1a04cc0990f89) (w 0x1ebc32645e38bc6 0x174a3d7c421063a 0x17fc03647c58b36 0x11ea454c6070bff)))) (q (q (q (w 0x10a421c48ab85ea 0x14542218474915b 0x21ce10f8872915f 0x115a29ac35d0a69) (w 0xb4c3cc445785a6 0x14ce1ae85328f33 0x1620dec0390379 0xd6c4134059806a)) (q (w 0x1f1615587c4904f 0xd8206dc02f01b5 0xcc1794361869e 0x10e016804285e7) (w 0xb6a022c02d0089 0xd4c21042db858a 0x14961aa85248843 0xb72290c3550a41))) (q (q (w 0xd5429142dd858a 0x6ae01881aa8a47 0x57a3dac0570f69 0x175440d48b18912) (w 0x203e1e1880e9037 0x21c2433c37b10cd 0xb4c41d4871895a 0x18de1aa86369077)) (q (w 0x1fb2441c87d1105 0x17ac00347ed84da 0x17ae2fe806c800f 0x1b22fcc5f900d9) (w 0x18f418e406d8c02 0x17e633085f8863b 0x18ba2fac6630be9 0x198c32345fd8cc6))))))) (q (q (q (q (q (q (w 0x178e33185e28c03 0x1812317c6630ff5 0x197c30a46058cbe 0x186632f86188c2b) (w 0xc72036c65100d9 0x18ac2fb431d8ca2 0x1876315861c8bef 0x1892310c62b0c41)) (q (w 0x18ac00346258c56 0xb4e1698018800f 0x62166c2cd0031 0xb4400c43218642) (w 0xb3e167801885a3 0x62195c32b0031 0x1c9400c462b8e46 0x191e37b80188c7b))) (q (q (w 0x62328c6df0031 0x1cc400c465f8e82 0x198e36280188cc3 0x62362c7350031) (w 0x1cf400c46a98d52 0x1bde39680188dbf 0xcc200cc7390031 0x341984015802a)) (q (w 0x5e00b8330801b 0xbca198c67b0661 0x18f2179c351058e 0xec167463d8d02) (w 0x18ae33f862a859f 0x219a198c6810661 0x19cc323467b8b26 0x194633786508c8f)))) (q (q (q (w 0x198232fc69d0cbd 0x19ac33146618d1a 0x19ae34886c48cc7 0x1aa2339c6850e51) (w 0x1a6436f467f8cce 0x1a2634486f68d03 0x19ca00cc6950031 0x160431c468d802a)) (q (w 0x16b42d483ed07ea 0x1b16223856c8d53 0x197a023c047013d 0x27e2bb884b0372) (w 0x15d236fc2ab0fad 0x114426246f7889a 0x17b432944c58a62 0x4941e48421011a))) (q (q (w 0x222415e82bb0b56 0x132c3d847238afe 0x125c3734725845a 0x14c423d47298ed6) (w 0x57e0bf815e8a63 0x1a32396c64f0841 0x54331468d802e 0x543864731802e)) (q (w 0x8bc15d4735802e 0x1cf611c82c08e73 0x191a3a0c5730749 0xb423ebc015002e) (w 0xec1bf8381002e 0x14823fdc3ab074e 0x83425b806d0cb6 0x8362c585c104f6))))) (q (q (q (q (w 0x198213dc3d10215 0x343eb43d1802a 0x1bec38284ff096f 0x1cd600687348faf) (w 0x1702425c0b50da9 0xaea433c57b0a2a 0x162c43348b38536 0x6f611081bc916b)) (q (w 0x14ca45bc1450d99 0x5fc22f48b98972 0x1b440af86ce9177 0xa7c2f5415f8d7e) (w 0xb407a48bd853a 0xd0c25b48bf805e 0x15bc2c8859308ca 0x1bec27c855b0b76))) (q (q (w 0x3439843438e0a 0x230614d88568e63 0x1192346c00d0d19 0x15d2461c2e1093a) (w 0xb8420e48c586fe 0xa8e15185c2883b 0x231e28984c90a79 0x2326264844508bd)) (q (w 0x232e28a857b0b7d 0x1942466c29b1169 0x233e0068017002a 0x233a468c29b0b85) (w 0x14642e048cf8dc6 0x16fa150c58b0542 0x170a469c35506a6 0xa8a46ac123024a)))) (q (q (q (w 0xe22151c58b0256 0x3ca46bc3750792 0xb02095c1430256 0x3ca46cc2370292) (w 0xa8e2c588d50546 0xaea106c10b0419 0x3d246dc22b052e 0xb74000803f01b6)) (q (w 0x17e42ff862d0c0e 0x176c3a94001917e 0xa6415e48dd8e8e 0xb141c548df8286) (w 0x235c21048e18592 0x1cb62ff872c91c7 0x15dc2c588d30542 0x1cb646b872c91cb))) (q (q (w 0x239e2f4864b07f1 0x23a61c4833b0715 0x23a42b583770419 0x108432686090c5e) (w 0x2394396851f0a3a 0x170446c885711ae 0xa8c470829b0b86 0x15dc2c588d3117e)) (q (w 0x8c0e4420d8762 0xddc06d451d807e 0xb4416985748c9b 0x2396283877691b3) (w 0x17fa475c2390585 0x23b61fc864b11b6 0x23be14782910d7d 0xb741b0854309b2)))))) (q (q (q (q (q (w 0x23c62fc86410c5a 0x8e428e8145052e 0x23ce11c838b0576 0x23ac0a288bf11e1) (w 0x8e424c83b10a3a 0xdd4476838d11b6 0x22fc475814511e6 0x1932476c3b10932)) (q (w 0x3cc39e82971152 0x712326c3b1117e 0xfc2f1816302ca 0x42c06d827901ea) (w 0x17ec2ff86090c0e 0x3d60a288bf052e 0x150c19b83350719 0x193407a82ba82c7))) (q (q (w 0x23a42b5856506ee 0x8e447088ed0622 0x1cf207ac3b10932 0x15020b2c2990286) (w 0x3d41c6c34f06aa 0x3d624c823902ca 0x19362eb85d50edd 0x19343c285db0ee5)) (q (w 0x3e2476c0f51153 0x23ce02088f18292 0x8361d8820d11da 0x23b6017802d01ed) (w 0xa4436685d70dad 0x23de14d873891eb 0x3bc16048f991de 0x23e447a48fb8392)))) (q (q (q (w 0x19fa106c20d016a 0x1ac247ac0c1019e 0x239a47ec6bb0bae 0x8e415d48e791d2) (w 0x23f4480c29b11ff 0x1adc2ed86b091fb 0x5d40e248fd91fa 0x83610688fc9207)) (q (w 0xa4437987a70d81 0x241635288fd851e 0x117a483c14501e5 0x834482490982f2) (w 0xec447980f4841b 0x7240bb85e281eb 0xb0c0a480ef0bf6 0x1b0c363816511b6))) (q (q (w 0xa4447782390cd2 0x2d405880b70932 0x238c2e140f581ea 0x24162f686530536) (w 0x13e414a87d902bd 0x1b5c47786d30e72 0x131c148828f042e 0x173c21287d682bf)) (q (w 0x1c2438286ff09de 0x215c1618295045e 0xa3c10b815f028a 0x1b3a0afc2170b76) (w 0x1c023ecc6d309f2 0xd0e113822f0686 0x242e38284f90e01 0x12140a283430585))))) (q (q (q (q (w 0x57c24b87d9092e 0x85c2dd828f0522 0xd0e1b6843a82bf 0x57a472c50111c9) (w 0x341e840f581ea 0x1ddc3a684ff002e 0x3400a801882bf 0x14141e8c755002e)) (q (w 0x142c1e8490d89f2 0xda421d43d18a02 0x23e646088f88a17 0x3d20afc90d02bd) (w 0x13e42dd40f591f2 0x83407a88fc91f3 0x1ce414a87f681eb 0x85c14786a30d62))) (q (q (w 0x23dc35148fd8d76 0x3d435288fd051e 0x1d1434640f5841a 0x1a3647b86fc841b) (w 0x213a47ec8f70ed1 0x107c2e1490f828a 0xebc3db875e9223 0x1bf43d386ca9227)) (q (w 0x3d4357828f0522 0x3400a868081eb 0x179a48ac759002e 0x11c40d3856d04a6) (w 0x17ac32d85250af2 0x292238c21100da 0x179c07682530212 0xa5c0d282c111f6)))) (q (q (q (w 0xd8432286410bf2 0xfc02084710a82 0xc4411c81c50392 0xe2a084c58d0636) (w 0x18fc00383770162 0x69626b84c908b6 0xec405880d901e5 0xc462bc847281b3)) (q (w 0x14f445888c90a49 0x11c611884d902fe 0x7d40fb817d00b5 0x8c418984cd03be) (w 0x58e26f816283bf 0x4241c5817d05b9 0x17b40b1863f06ea 0x1b432d84710c5a))) (q (q (w 0x17e42f981df11ee 0xb0c0a488db02ca 0x4261d882310f4a 0x24120b1c1ab038d) (w 0x23cc11585770b16 0x1a5c3b885d90f0e 0x5f63c183b10eae 0x1dc20efc5770545)) (q (w 0x11c63c382a38bb2 0x13260e48161038d 0x2c405b80ef0bce 0xa342f587070212) (w 0x1e9416186d50292 0x1a5c084c23911b6 0x11c2266c7570e76 0x5f2238c2bb0536)))))))) (q (q (q (q (q (q (q (w 0x8bc383828d1096 0x237c266878308e2 0x3d435c87670e3a 0xa8c47b878682fb) (w 0x11c63cd87068547 0x12643c184850546 0x1de4248877f0896 0x3d438e817d092e)) (q (w 0x10a41dc843882fb 0xfc0c081c88547 0x1e0c0b28108899b 0x1c743ab873b0d2e) (w 0x10a43b841098d72 0xbd423d856f0b96 0x135e3c3852b0942 0x10a40d088810ba1))) (q (q (w 0x15e426b877e89bf 0x10a421d44d78aee 0x1dc43c3858d86da 0x7cc1a0805a9097) (w 0x7ce0bb81dd03ea 0x4221a0c44f08d5 0x3d43b3817d1096 0x107c1a187709097)) (q (w 0x212c2c5829b0b86 0x5f4084871d09ae 0x17aa084c0f50ece 0xfc41e417d8292) (w 0x20f617a886c89af 0x11c447b87830f0e 0x1de43bf844b0f06 0x121424b84910932)))) (q (q (q (w 0x3d607a871d0212 0x42637885d70dcd 0x170c39685c711e1 0x162c150829b03be) (w 0x19b437081090aee 0x42637683b10dde 0x2d40efc2910d79 0x42635086ef0212)) (q (w 0x1bbc08485db0dcd 0x243c35e41098dca 0x1bbc14782910db2 0x10942e742a18d42) (w 0x233c42b82950dce 0xa4427f84ef0d7a 0x11c637882170b76 0x1bb423888c103bd))) (q (q (w 0x42435086ef0542 0x77e11a86d88213 0x3d607a81090db5 0x1d2c397868b0f61) (w 0x19c437a87b08213 0x23843d842a18df2 0x18540c24471917e 0x72401881610bd6)) (q (w 0x11c405b80ef038e 0x136c26583e9071a 0x236c2d485ab09ba 0x20ac0b282c30292) (w 0x58611c85850762 0x16a426e828d0df9 0x8e42c287a50d96 0x1274233416582c2))))) (q (q (q (q (w 0x111c48445c78896 0xb7628e82dc888f 0xb2616482c5070d 0x169e1f784db0b4d) (w 0x1a2230ac0ef0991 0x212e36680c1019e 0x3d231dc63b07ed 0xa6c2e0486d82ca)) (q (w 0x17643bd48c98aee 0x2478c7770ed6 0x157c139838b0532 0x61d888f30ac2) (w 0x113c2afc4a708cd 0x1b3414686fe8ac3 0x1b4c146870491e7 0x241614686d691f7))) (q (q (w 0x23cc47d85d90e12 0x161426984b11192 0x23242ec875a9213 0x245e1aa87470ea6) (w 0x8dc48cc1490585 0x1a1c39587b09237 0x1a4c39b87b0923b 0x1a6c39f87b0923f)) (q (w 0x1c8c33c87ae9243 0x24842bb829b0b86 0x246c48e891f0bb2 0xfa448488df122e) (w 0x16a42d583f3067e 0x19523d7c58511b6 0x245e2748909863a 0x23243af85d90ed1)))) (q (q (q (w 0x247e2c285a90962 0x1da42bb829b1111 0x18fc1e4875f0bb2 0x16ac2f6833f123e) (w 0x236c46f891b0b52 0x1d0c39386830b0a 0x3d443687af0eca 0x247e074808090db)) (q (w 0x1374491c28d0d45 0xfcc34f85a9124b 0x1ec2493c5850b56 0xaec25888d5046e) (w 0x15dc14d88c9057a 0x249c35b85d90d76 0x16ac19f83e90d62 0x1a9c2c288db0b52))) (q (q (w 0x159a493c6ab0cca 0x1aba2b3c2d90302 0x21b607a886d124e 0x190e317864306c1) (w 0xfbc0a182130f61 0xb0c15d85810b06 0x14f448d85a90b5a 0x1c3c38586750472)) (q (w 0x6e423e49278d4a 0x1c52494c4a108a6 0x4d4495c71f0bb2 0x1c4c07a89270e36) (w 0xa7415d492790da 0xa7c15e492d8456 0x24b4497c7b10286 0x1c542ec871f1263)))))) (q (q (q (q (q (w 0x1c3c385867507d2 0x21dc49549339236 0x24d626986f29257 0x1bcc0a2828d0d81) (w 0x24de11c84dd0586 0x1b04499828d1269 0x24dc38d83f3067e 0x249c49b871b1256)) (q (w 0x21b4352871301ea 0x249e3c880f490db 0x182e2b583770c15 0x9dc495c2b701f1) (w 0x179c085803f0a3a 0xe2c2b6825104a6 0x17ac2ff860d0c16 0x61d888bf0002))) (q (q (w 0x137a28ec25104f1 0x1b0c3d8460b8a56 0x42c28e48bf8cd2 0x405880b70bce) (w 0x12cc25a84cf0c1a 0xa84000c5eb0bfe 0x161437c86710dea 0x42e1f783e907e6)) (q (w 0x19a43618001117d 0x237c085828d0d8e 0xfcc2c2891b11b6 0x3d449383ef07d2) (w 0xd54464875a8003 0x232625888c88217 0xc422b0c1910ac1 0xb1c16581ab0a46)))) (q (q (q (w 0x1b43d8861b0cb6 0x3bc26481c70062 0x1d3a291c3b108e2 0xd44220844b0622) (w 0xae40e2431186aa 0xc442af817504aa 0xb0c14a85230ea6 0x8bc47b87390212)) (q (w 0x134c48d88db11be 0xfa41f7800109c6 0x3d44938161098e 0x14a42cb85ca8003) (w 0x161400085aa82c3 0x20c43be400181ea 0x148e222845c8573 0x9d230dc2090c6d))) (q (q (w 0x16143ce49278242 0x84410481c49267 0x94c1bb856c8423 0x1da430587628adb) (w 0x1a143a285770af2 0xfc49584cc8c17 0x9dc13c82530bce 0x94436244cd83c2)) (q (w 0x8400f84608d0b 0x9e42b482530172 0x182c34281e1099a 0xfb41e583cf0ebe) (w 0x161426784e30f62 0x17ac302833f0e4e 0x1a0c3a1806d0c3e 0x11d42e38762803f))))) (q (q (q (q (w 0x5143d280f90382 0x192c3af83f70c16 0x246c46f88db0bfe 0x2e634187430eca) (w 0x2bc08b851d0bcd 0x2e414686cb0166 0xc6c25884b3096a 0x1c9c37e84e9033a)) (q (w 0x1954263833f0bd6 0x1d0c48d88db00da 0x2be3b088df0d06 0x3b4059c1ed0391) (w 0x29612980a504f2 0x2ca05cc1f30bc5 0x94c052827901de 0xf2c1e784d70172))) (q (q (w 0x8bc3d882c30f4a 0x1c9c00f80af09a6 0x16a42d5833f0bf6 0x236c2fc85f30b0a) (w 0x237c34187431236 0x5943b289130eca 0x6000886d01ea 0xaf200fc9250d3d)) (q (w 0x1f72052c299124e 0x199c13384df01d2 0x71c35d81a30d5a 0xaec04382950536) (w 0x1ec404182370586 0x1a9c35888db0cca 0x48413b40af8d56 0x1ce415e825103c2)))) (q (q (q (w 0x18840578299014a 0x236c35586a70c7e 0x2942698922814b 0x1a7c2d4801f0d6e) (w 0x16ac1f783e91266 0x21b400086af0b0a 0x20c438b400181ea 0x29622288ba803f)) (q (w 0xe2a057c91b1261 0x5dc16e800706ee 0x83c0e381c501de 0x18fc0a1862d0f62) (w 0xb0c15d84d70c6a 0x1bcc11784d309c6 0xfa41f786c1051a 0x3d42d585a907e6))) (q (q (w 0x246c387870b0cea 0x435287130762 0x1ec410581f68167 0xaec26b814300b6) (w 0x2e6379822f0586 0x1bcc11786150585 0xa342f980b881db 0xfcc1f786c10c6a)) (q (w 0x1c3c38586750b5a 0xa3407640b99236 0x2c431f86c1000e 0xe2419e8021016a) (w 0x160c05c85a510f6 0x3d405985650b02 0xec4387870b0cea 0x600086a50e26))))))) (q (q (q (q (q (q (w 0x1542003c44b0f35 0x1dd4394836d0a56 0xdbc48f4021890a 0xee417a84370756) (w 0x1df415c81bb0852 0x1d542ef85dd0eee 0x21d2059c5a30d2a 0x17643b680b985ea)) (q (w 0x3b605985bd11e2 0x121405c858d0ed9 0x45e3a3891c81df 0x154c1b882150499) (w 0x112c295847d0aa2 0x1bfc26981168243 0x1ccc26987b082cb 0x484381874f0d1e))) (q (q (w 0x246c46d88df02ca 0x124424b84850042 0x23243844165898e 0x134c49041778542) (w 0x237c085817711ee 0x42e2c2891b11b6 0x23dc35d416582ca 0x112c3cd86a3107a)) (q (w 0x5de35986b50d6e 0x13ec27684250419 0x23f42ec81210686 0x112c3cd875f0dfa) (w 0x4863b087630eca 0x7060f5893311f5 0x1c1447b82a30f09 0x2ce059876f0382)))) (q (q (q (w 0xfa414680210215 0x16ac36784c7067e 0x16143d789330b52 0x125c24884990166) (w 0x121407680ee8043 0x3b624c8491092e 0x1b44077c3f310ed 0xa343cd844b0f02)) (q (w 0xcfc1f481648217 0x42c3d785a90b56 0x1614059802101da 0x121424b84910932) (w 0x12140bb80f50002 0x424c8491092e 0x124424b84850242 0x15d2010c0010932))) (q (q (w 0x21dc38f40b38706 0x13b439a40b98172 0xd0c2a8842509f6 0xdb438885d90a56) (w 0x16a426980ae81db 0x1c54076871f0afe 0x1bcc05c83e907de 0x1c3c38586750f36)) (q (w 0x1c5c38c871b0896 0x126401087130d4a 0x424284970922 0x8e43d2400181ea) (w 0x39c1c087d48043 0x2e60cf8646815f 0x224a076c44f0f35 0x138c45d410b833a))))) (q (q (q (q (w 0x5962b9839a8243 0x11a20bbc4290f3d 0x22320e0c2e502ca 0x9920f0c24906d6) (w 0x134405241ed84d6 0x7ce1b6830a814b 0x11cc0d4860305e5 0x17d42fd421588ea)) (q (w 0x46c08f812900ba 0x9e612588128493 0x5b610d816d03cd 0x1c320f3c4a90fc9) (w 0x11b210dc1950312 0xed43c642a3868a 0xb7626c853c8573 0x156c2a882190a69))) (q (q (w 0xcf62c487b085e7 0xcf21a1c379072d 0x4f444f433d8b0e 0x16aa1b5c3ab0866) (w 0x121c45743cb87ce 0xeac2e48262879f 0x68c23c43f781ca 0x11162c085a88867)) (q (w 0x8b611687250f62 0x1ec2222c4cb0889 0x117223cc29d053e 0x160c2d544b58ac6) (w 0x135e1f487b0899b 0x137e05880b70bc5 0x1c5a274c0d10f59 0x16a228ec6f309c6)))) (q (q (q (w 0x229ac58109a6 0x16a22b4c3c5077e 0x126c43a44b5896a 0x169609f80f28b1b) (w 0x22e044808b0a85 0x1e7a2acc36d0ab1 0x124c00f45c9876a 0x7c0da86da803f)) (q (w 0x1144455401f8932 0x126c00345e38a4e 0x17d624d87e6800f 0x17aa301c4290749) (w 0x4b413c46058c32 0x6d40ec81050202 0x384081412d84da 0xfb4266460b84da))) (q (q (w 0x160426785a8899b 0x18561df87b68b03 0xd6c1ae88850759 0x1664462461f86b2) (w 0x129417a84808c43 0x192e36487308c5b 0x11fa32ac1b510b1 0x112c0cc818b059e)) (q (w 0x75404a81d68333 0x9e01382ee812b 0xbbe07f80250205 0x173a333c1b904c9) (w 0x1eaa34ac4250b32 0x1540ed46c58766 0x1c9602b81da8d93 0xd5c1ac80270605)))))) (q (q (q (q (q (w 0xd6c2e54731863e 0x31416647ab86ba 0x18fa3d7c399072e 0x8d437e46258c4a) (w 0x1f560cb87e48f6f 0xe2605a83f30711 0x197a3eec4d50269 0x1f323f2c189032a)) (q (w 0x15fc43347cd832e 0xa7428f85c09027 0x137409a451f8af6 0x20f60da82648af7) (w 0xc1602782e90609 0x982436c17504b5 0x93a43ac1b10562 0x992127c1d5012a))) (q (q (w 0x1172442c0370072 0xb42446c39b05aa 0x96c449c189032a 0xaac2e648af86fa) (w 0x4e413048c58b36 0x1f4c35c48c984ca 0xe0407383ac91fb 0x6c415382609227)) (q (w 0x20a62558828923b 0x247e047808d0a7d 0x10f421a81570649 0x197a192c53306de) (w 0x24963ae8017002a 0x249e1fe8407002d 0x96a02cc09700b1 0x24ae0658097832a)))) (q (q (q (w 0x24c624782390389 0x249249ac3c503e5 0x1cd2492c75d001a 0x1bec25b47358e22) (w 0x14c62288530896f 0x242a262c5970989 0x13cc48648e591ca 0xf4627b83d09217)) (q (w 0x17d227bc0c911e9 0x12842f145f589f2 0x1f5e1e887d68bc7 0x230a20ec4fb0839) (w 0x112c42d48c38896 0xc16255830490b7 0x1f32398c7310f85 0x127c0cc47c38956))) (q (q (w 0x1f361de88088333 0x22fa097c885025d 0x1d6c49048098d8e 0x4b6251812c917f) (w 0x8b2396c3530e59 0x166439a422d8476 0x1b1247ac59b0b2e 0x1cc192490d86f2)) (q (w 0x140c278891480e7 0x2246448814a864b 0x248627d84ed1229 0x2364196832b0b41) (w 0x5cc10e82b4926f 0x36a49cc8c904c2 0x119a06dc5ff0c0e 0x165c44b460789da))))) (q (q (q (q (w 0x159e05b8566912f 0x1ba437684870dd5 0x122c24a877c9277 0x1dd42478776927b) (w 0x5a49dc93b127a 0x20fa49ec4f50a12 0x1d8241fc18f0a12 0x5ca49fc6e5092e)) (q (w 0x78c22981b9031a 0x232448e808083c7 0x161426385a89283 0x25163ac87111287) (w 0x1d72398c3af0e61 0x16a42bf89478f8a 0x252e09a875c9293 0xd743ac89491289))) (q (q (w 0x1d424a2c4c706b6 0xa1c0f449499162 0x1fc194894507a2 0xad41304945864e) (w 0x16d42d882690f56 0x1eaa2d8c07f00fa 0x16c22dac58f0baa 0x17443ae45b1850e)) (q (w 0xd7415d8135052a 0x9a40ea494d86b6 0x1e8431e454f8a9e 0x166c414817304b6) (w 0xaea3d0c7ab0ade 0x1e844a54829852a 0x12a4263854f04d2 0x1d64194831f0a1e)))) (q (q (q (w 0xc7c2d8850f032e 0x153e4a287550652 0x32c39889070d59 0x35c053863d01a6) (w 0x2b415a81ad04c6 0x1fc03e825b050e 0x16c4148864a8b63 0xc7c43e81cb0b6a)) (q (w 0x13e425683270652 0x7440e7887c8b63 0x11642d8850e839f 0x73e0e78329063e) (w 0x12a443e82271299 0x73c3a6815f1242 0x153c26383270652 0x8cc3d841cf8eaa))) (q (q (w 0x1d742ec874883a3 0x16c6263854f826a 0x16c43ac85db0e91 0x73e3718755039e) (w 0x131c14187910e21 0x16c619383d1064a 0x1cd20e7c755039e 0xd742c2857f128e)) (q (w 0xc9c194835b063e 0x9342a7887c8e63 0x1d427e890b0eb2 0x131c3aa832700fe) (w 0x222a03ac1cf037e 0x8bc458875110a2 0x125c26386fb02fe 0x131c09a454f8e9a))))))))) (q (q (q (q (q (q (q (q (w 0x214639885a88f43 0xc9c2a783d1064a 0x73c03a84c70eaa 0x131c250894880eb) (w 0x974241454f8e9a 0x17443d5861f0ade 0x15dc2bc875d0ea2 0x120e1ac835b06ba)) (q (w 0x153a2d8c5b10ea9 0x1d342d886fb02fe 0x129c03a81cf0eaa 0x20a203ac75500ea) (w 0x17642ab85d1044e 0x1d541ab835b06ba 0xecc21b41cf80ea 0xd5c1ad82c3027e))) (q (q (w 0x19f41a687228a9f 0x12c421085be8b63 0x192c26687b10c3f 0xa7c2f68653051a) (w 0x8bc11b86fb0b62 0xc9c194831f0a9e 0x1d24390867d069a 0x16a42d5833f07ce)) (q (w 0x1cd22a7c92d0e62 0xa3437d88f7050a 0x153c3a283f30c96 0xc7c2d581cf0eba) (w 0x1cc43a483270652 0x120c2ec875c839f 0x12b437144838aee 0x1d543a48483039e)))) (q (q (q (w 0xd6c1d9879e839f 0xa1c39a454f86b2 0x16d43ae88b30b63 0x89c1938329063e) (w 0xd743aa85db0aae 0x16d63a4835700ea 0x96a0e7c1cf0eb2 0xd6c44d487d84d6)) (q (w 0x222e3a483bb06b2 0x1d12459c4df0bf5 0x187c317454f8a9e 0x17ec329854f07d2) (w 0x246c19f88d50bda 0x21dc161892d026a 0x89c390867d069a 0x15fc241888b0d5a))) (q (q (w 0x1d642a885d90eba 0x155412386e30b6a 0x1d541ab835d039e 0xfa42a7448380ea) (w 0x14d414e84e70f62 0x5240a182bb026a 0x120c37d88770586 0x19f41a685d90eba)) (q (w 0x15442aa82270e42 0xd5c03a8755039e 0x1ab42da875906ba 0x3d203ac7491116) (w 0xdf416841cf827e 0x174a1a6c191033e 0x120e1ad835d0b1e 0x6aa2a7c569086d))))) (q (q (q (q (w 0xee421b45698c0a 0x4fc0a2864b0822 0xc7c44586ad0e7a 0xc9c194835706b6) (w 0x16d63ac874900ea 0xc9c18f829b0b61 0xa54241875d0652 0x16a2241c7590b6a)) (q (w 0x174c3ae45b189ba 0xd641ad89128b6b 0x136c1fa85ac8c0b 0xf9c21d87488cfb) (w 0x1c4414d85b48d5b 0x1bec15d82950506 0xd6c1ae85a909ba 0x1d411c84830e62))) (q (q (w 0x16ac09f86ac8b6b 0xc7c47a85dd0586 0x168c29b835706b6 0x8e42da84830e62) (w 0x153c2ef46ad80ea 0xa5409f83e70ba2 0xd7415d82c30b56 0x8e4398835706b6)) (q (w 0x16840df80750a6e 0x168c19486ad04e2 0xd6e19385b50906 0x20aa1aec4db0b59) (w 0x74a241c0750e62 0x5cc13281f901f6 0xa4c31e81ad089e 0x96c06580c9017a)))) (q (q (q (w 0xd6c3718269032e 0x7e622787c281f7 0x65c12d863d01aa 0xc141ad86e304d2) (w 0xd6c371835906ae 0x7a4453863c8a9f 0x29c2a7828d019e 0x96c03f832904ca)) (q (w 0xd6c3718269032e 0xc1431e40a781f6 0xd5c05381ad0c0a 0x1d341ad86e306b2) (w 0x29e2d182710906 0xa0c37d84dd10a1 0xc9c18f80a70e6a 0x1b8a053c0750652))) (q (q (w 0x1d4442e80fb86b6 0x1f42de88cd056a 0x1d6388807500fe 0x163c3d585d70e91) (w 0x1d6413880750eba 0x1d607d8269014e 0x1d6403a82870e21 0x104c3254075814e)) (q (w 0x245203ec4170806 0x1d9c36a8415080a 0x1c1c27e878280ff 0xa41cc40a791ca) (w 0x66441740fb872e 0xb8c1b3830a83d3 0x1d43c740498092 0x20603a808085c7)))))) (q (q (q (q (q (w 0x20ea182c0750c65 0x1d4097431f80ea 0x90603a8240825f 0xab2193c0750fd9) (w 0x1d444042ad80ea 0x26603a80988653 0x1fea00bc075002d 0x1d400a435780ea)) (q (w 0x3603a800c802b 0x4b213cc07504f1 0x1d41b5412d80ea 0xd6e03a892686b3) (w 0x25021b3c0751279 0xde415c407580ea 0x120e2cb891486d7 0x1fdc2e580730651))) (q (q (w 0x1b2a039c03b0852 0x2022a7c75f0822 0x173421885a18a5e 0x23e22dac3290b9e) (w 0x166c2ba45df8baa 0x1d9417a858c8c0b 0x14ac25085508c67 0x175c2ec87828c7b)) (q (w 0x18ce31987628d5b 0x216a371c44f0ae9 0x14143ed46fb898e 0x3433547118826) (w 0xb32390c015002e 0xcc4398c015002e 0xbb617682eb0e6b 0x5400680170d11)))) (q (q (q (w 0x1d161bc85748e7b 0x11a23a4c0150031 0x1f403f474d85da 0xaac133407d870a) (w 0x1d46209873c80ff 0x1bda3aac44b0ae9 0xaac3fb47598b2e 0xbd43a0847e8ebb)) (q (w 0x172a3a0c3b9094a 0x15623c7c58f0bae 0x108c4924559895a 0x186e258861a8f57) (w 0x2023e1c0530101 0x98413181bb01c2 0x1fa23f6c8850652 0xca419347e9835a))) (q (q (w 0xca444f47fb910a 0x6e423f483b8102 0x154404e855290a3 0x154e182887e813b) (w 0x16d41b681590879 0xe9c1bc857100e6 0x3941dd84290756 0x5400b866080e7)) (q (w 0x54c04045b5801a 0x222e00a867e9103 0x223a453c0530209 0x3843f0488f8b2e) (w 0x235627a846a8fc3 0x322b4c0310ad1 0x10c416880810092 0xdfc01c81bb0372))))) (q (q (q (q (w 0x1274418880b0a62 0x39417a87cd015e 0x165c2cc80168093 0x3400b888a815f) (w 0x1261de80488863 0xca2055c10f0155 0x1e3c3fb82250aa6 0x15c41d5803b0bae)) (q (w 0x10a407283bb074e 0x31406988d8821f 0x14c62298850844b 0x6d422981891271) (w 0x6d4406455384d2 0x5040a385ea8f1f 0x203611b88bc8f9b 0x18fc0a081470bd9))) (q (q (w 0x2146266853510c2 0x1f0a2afc4f90abd 0x21c4484035806a 0xaf411b8890810f) (w 0x6f413147c38576 0x23420dec0dd04ca 0x534440488b8b16 0x1440a980fc829b)) (q (w 0x2206065825a82a7 0x22f60c481950d11 0x74c11f82450101 0x13542d64187830e) (w 0x3fc049812e91cb 0x244e07280938202 0x249e17284a70605 0xb0a49ec22f0de5)))) (q (q (q (w 0x24b43e682bd101a 0x203613589128f9b 0xa542bf851f0e45 0x39414382630ee2) (w 0x250613586870e8e 0x251637f828f0ee1 0x1b343af88f71266 0x250438a80c9019a)) (q (w 0x25061de86e7101a 0xb3a4a3c2830e0d 0x252e05e89498196 0x39448983590cce) (w 0xef44a0876d04d6 0xd6607283589283 0x253605e80dd0201 0x113c49c827d02e5))) (q (q (w 0x252249cc1ad1082 0x39448983590f96 0x158c465435984da 0x25341ac494988ea) (w 0xd661de894104da 0x62444982cd0735 0x40412d892b006e 0x15c1ac4101819a)) (q (w 0x253408043599282 0x1dca449c26d00ae 0xe04055435986b2 0x118616c84608157) (w 0x2aa047c08f1121 0x51c16040ab81be 0x100c3a84941846e 0x2ae05d80aa8ea3))))))) (q (q (q (q (q (q (w 0x1f2416b890909d5 0x67c33540bb9162 0x60423042d78322 0x2f406586508303) (w 0x13ae28a894888c3 0x24261aa83530b89 0x1f522d7c4890b5d 0x4023eac4a30896)) (q (w 0x96a080c26f00ae 0x25363448949817a 0xb94410834d0735 0x188e311823c869b) (w 0x3e24a7c63105b5 0x3bc3664951807e 0x74629a81d092a7 0x18da4aac20f08e9))) (q (q (w 0x65433f46378962 0x129c2aa49578312 0x30406780188aab 0x6540c4801892b3) (w 0x2196473886492b7 0x1a02473c8c10e29 0x39c1d3495d819e 0x2dc4a8495f8702)) (q (w 0xbe01780da92a3 0x1b5206dc2690ddd 0x254c3b8495d92ba 0x258e143828512c3) (w 0x25823fec1910ff9 0x17ea4b0c28f051a 0x22dc15e49658292 0xa6c4b1871492cf)))) (q (q (q (w 0x74611481d092c7 0xfbc1f482bb11be 0x254c142871510ee 0x1bfc39586870e8e) (w 0xd64358896312c2 0x258c4b349538b7a 0x1dc41ac86b10522 0x19424a9c5bd12a6)) (q (w 0x258636c819b031a 0x64c0c481950c8d 0xa0c351496192c2 0xa1c4a349638d4a) (w 0x1c7414786f2928f 0xddc0864967928e 0xa40f9437787a6 0x122c45d4025804a))) (q (q (w 0x65433140298886 0xa1435e41f38d7a 0x10f2245c6db07a7 0x16aa2dbc4370b6e) (w 0x10ac4af48bb87d2 0x13c02a89370102 0x138c35187e30506 0x16f40d681b1026a)) (q (w 0x13e25683b90b46 0x216413c895703a9 0x12b402787e39192 0x354488895e809f) (w 0x65c12d84f7004a 0x1f8c0d6804f0d66 0xe1444283b9095a 0x79a012c57f12a6))))) (q (q (q (q (w 0x11ca027c4f9063e 0x1c0206ac2c70596 0x226a0f3c6cf051a 0x3744b042c78776) (w 0x12b43dd42cb81fe 0x32c05e82d089ef 0x244c42988850f96 0x16da3ddc3bb01ca)) (q (w 0x40c21582c705fa 0xa1c1108305056a 0x394442826303da 0x1f2c4a542c7878a) (w 0xeec07289130f76 0x16de0c4868085fb 0x394489866708c1 0xbf44a944618776))) (q (q (w 0x1eee1e2887e8ccf 0x214e08181b10609 0x13a16ec23505b9 0xf14489404f8bb6) (w 0x244620685ba90ff 0x752027c197009d 0xee44af4937835a 0x9e436480809297)) (q (w 0x6c40ea46c9895a 0x25a625682790d92 0x24b415e81250f85 0xb401881c68f87) (w 0x10602085e092d7 0x8e449881c90352 0x68c0e145e1891e 0x24c614186d88387)))) (q (q (q (w 0x25724b6c5390575 0x58a060c6d50182 0x50c0be41638992 0x2576092889082fb) (w 0x73a4b7c3ff0c95 0x50c4b249718822 0x25ce25d845692cb 0x23fc4bac26b10c5)) (q (w 0x25de3ee86e90d66 0x244c064879d0da5 0x25dc35b83bb04d6 0x20ca4bbc57f12a6) (w 0x1ae413583cf0346 0x25de4bb87790f06 0xa7c1f481490211 0x23ac26584db053a))) (q (q (w 0x1ba42d488ff10ee 0x24ba4bcc57f0fba 0x246c2c084e107d2 0x147c2bf85a910ee) (w 0x1a4c3a987370eee 0x24be2bf89790dda 0x6941ba83c9070d 0x232c14f85e108b6)) (q (w 0xe1e19c83b110ce 0x179c4b280d90bc1 0x162431c862f034a 0x6a40d38339070e) (w 0xf3c46385410a7a 0x8e41d885150ace 0x1cec3ab87790f06 0x11bc49d86ef0d2e)))))) (q (q (q (q (q (w 0xb0a06cc977125e 0x1e742a0829f011e 0x25ac46988670a3e 0x14542bf848f0472) (w 0xa0c46686da834b 0x6960d2857b0db2 0xa3438d88f70e09 0x1bb43ce86d3050a)) (q (w 0x10f20d2c57f034a 0xcf4465841f0776 0x5040a3813f125a 0xa1438386d510c2) (w 0x1c741af83390506 0x145446685410a7a 0x1e0c35c848f0472 0x1bbc34b873b0eae))) (q (q (w 0x16f42ee8953034a 0x246c26b8876834b 0x3542d3853d0996 0x234c433829d053e) (w 0x15fc247823912d6 0x24c436d40d58a2a 0x354433857b0536 0x1ce448b40d58afe)) (q (w 0x21dc19f83e908f2 0x69e2bf85a91236 0xcf6142829b0e35 0x16a40d384b10b82) (w 0x1d4c39b80ef0da6 0x15fc06a86ed0d26 0x22cc39640d588b2 0x10426483b11236)))) (q (q (q (w 0x219c465851f053e 0x8e429e85410672 0xb0a020c515091e 0x11d431781a912ca) (w 0x1042b185870b12 0x14542a0853d0672 0x1d5c3c1848f0472 0x35437786970e76)) (q (w 0x1c5a020c0d9034a 0xa6c36787010512 0x15fc2d482bb09aa 0x8e42bf879d0af6) (w 0x21e016808681ab 0x184c31780030309 0x72426481ab0c2e 0x11141f48087038e))) (q (q (w 0x1e7411c82c310ee 0xa742bf85a70af6 0x234c15d8459053e 0x10411c80d50932) (w 0x9ac23040d58afe 0x254c06a86a10dd6 0xa0c15040d58082 0xf9c1f4800101b3)) (q (w 0x21dc222891b027e 0x15ec075838511d6 0xa7c14e857f0b4e 0x35606a82390576) (w 0x1b62022c04501ed 0x3bc35e857b051a 0x9ac42640d581aa 0x6163e185c281ef))))) (q (q (q (q (w 0xfa419e86370b81 0x21dc496813507de 0x1bb439b80ef0da6 0x106020857f01aa) (w 0x8e435c89750575 0x35602086ef0f06 0x840d2c2850da9 0x35415d829b0e3a)) (q (w 0x10437787830472 0x16242b288648083 0x221c35a40d58b0e 0x7c38c41a7908e) (w 0x123424981a6803f 0x9b412f83268353 0xb0c448808312c6 0xc9e2bd857f11a6))) (q (q (w 0x15ec193823b01b1 0xc9e222857f0b4e 0x1b0419ec28d0de5 0xcc0188658870f) (w 0x4d426a8327034e 0x15ec1c3887707d2 0xa7414f80ef0352 0x69e02082950536)) (q (w 0x1a7a0d4c26f0ccd 0x25b42d44327850a 0xa1414186be879f 0x15fc1e785c088b7) (w 0x24620d3c1a7079f 0x1bd41508461845a 0xfa414184450ce2 0x234c14f829d10ee)))) (q (q (q (w 0x123e2bf85a70af6 0x1326161814908f1 0x15ec1c3848f034d 0xb02247c29b01de) (w 0x11c2160c1490476 0x1c0a095c12b11ae 0x96c0c989610caa 0x15ec02081bf04d2)) (q (w 0xb0409580ad10ce 0x169c2e085130a32 0x15fc469848f1112 0x1b4a095c1a70762) (w 0xa6c38d80ef050a 0x9bc17e41a78256 0xaec10487228583 0x69c17ec57f0b82))) (q (q (w 0x4ae09587530d26 0x10409581a90d71 0x193c26f88e2834f 0x13ac2ff85fb0892) (w 0x2040d1808308ea 0x1a5c44f891d04c2 0x145434c87570e76 0x1dfc246885d0efe)) (q (w 0xa7c38e80db10ba 0x6fc14a829b053a 0x8d44a344498762 0x2d407944718576) (w 0x11c438e4475828a 0x1e0c0d38449119a 0x1d02238c0410256 0x18b2247c77f083e)))))))) (q (q (q (q (q (q (q (w 0x254c24785c50a22 0x11c43bf81b50efe 0x4ac3c181a70892 0x51c16140418082) (w 0xd82224c23b0257 0xce629e85410672 0x11c601b80e90101 0x1a92247c2870081)) (q (w 0xa6c14a84d781ee 0x12640e3448f891e 0xb4018866d0472 0x7e246801e805b) (w 0xa6c0e3c2910d81 0x8d414786a289d7 0x13e449045138576 0xc9628083248a33))) (q (q (w 0x1d42053c459014d 0x113c41f45678812 0x1626137892a8b0f 0x1fea2d3c1590f75) (w 0x440c345c584da 0x60df8000830f 0x23a03ac88500e9 0x15fc06a408f869e)) (q (w 0x62e0c5893881ab 0x14dc24785130081 0xaec046895c8a27 0x17ee2e185e1857a) (w 0x8e411a828f0db1 0x123c15d85370082 0x123e28981a90a6e 0x17ea289c0dd0cc5)))) (q (q (q (w 0x19a436085fb8b16 0x17ec38c46139212 0x123a2fdc9090d1e 0x15dc020448f8aee) (w 0x5c46c46178a6e 0xa1c30b462d801a 0x18de13482628c5f 0x115a32cc0d7052a)) (q (w 0x20f20b8c4c302e2 0x213c379445784d2 0x185c0a288c1051e 0x23ba247c62f091e) (w 0x123c27584c38f12 0xb0a247c6170c5e 0x77e0a2802103be 0x49e09380a3005d))) (q (q (w 0x108230bc61d0cb9 0x17042e185210636 0x108606e88a28637 0x61414d82850d49) (w 0x1e7434f86ab0cca 0x258a290c5770afe 0xbf4271861d8536 0x1aac33285770b52)) (q (w 0x227c4b4462f8afe 0x65c012829504be 0x9629086a10aee 0x1ae4012862f0d65) (w 0x10a012c577034e 0x8bc43081c9028e 0x1244221818102fe 0x5e41ba80ba8087))))) (q (q (q (q (w 0x17042f3851b0d0a 0x251c38e829b0ada 0x110c2f881810086 0x1cec34b87790f9a) (w 0x124424788d30f3a 0x10c4a340bb8aee 0x1d5c3bc87cd0be2 0x162c2bf871d0d2e)) (q (w 0xc423b40438176 0x218c0c240318066 0x234c24884430062 0xa1436740338aee) (w 0xce02180330177 0x1c7436081210679 0x110c01881850536 0xa6c0c2403191a6))) (q (q (w 0x5e634587170243 0x124446980330062 0x1c72018c0430aee 0x162c2bf86d5050a) (w 0xc602180310067 0x1a02021c8630e71 0x96c05e80cb0ac2 0x10c38380a7033a)) (q (w 0x15dc0d3848f0f3a 0x10c38340318062 0x162c2bf871d0506 0x10c35f40318062) (w 0x722053c283050a 0x5d41178861010e 0x324146825b0de6 0x24b414f829b0d82)))) (q (q (q (w 0xa3439c867084bf 0x29c12f81850c26 0xcc2bb892d11a6 0x6a2018c4910062) (w 0x6542db40338aee 0xce01986ee814f 0xa4a0d4c2c10ddd 0x1e7401940ed81da)) (q (w 0x97e2bf81a88067 0x15dc4a982c107a5 0x15dc4a9825f0066 0xbf2019c0250062) (w 0x1b8433686db0536 0x15dc4a982c10aee 0x6a401280330062 0x15dc4a980250062))) (q (q (w 0x1a7c3e98922804b 0xa1447b86a48063 0xc435980070d46 0x1f8a018c0ef0d3e) (w 0xc435084a3036a 0x69c35a86b9110a 0xa3436840318aee 0x78c33140338e06)) (q (w 0x32405e80cb0d7e 0x254c3e9803310fe 0x982019c0ef0aee 0xa5414f80870386) (w 0x8bc39c8861125a 0x3bc01980ba8387 0xa6c46d85fa8067 0x19c409040bb8e32)))))) (q (q (q (q (q (w 0x1b020f1c8d30de6 0x15fc46986690242 0x1f4c0f1828d0243 0x5e212fc57f0aee) (w 0x15fc019825f0e96 0xce2bb803101de 0x70c0ba86fb0269 0xa1436386d10d7e)) (q (w 0x5d40e141798506 0x32446981e304b6 0x5e405d8121000e 0x69c2bf80ef0066) (w 0x1ce2019c0310aee 0x5fc05dc22f0f2e 0x96a090c497128e 0x1a040bcc0cb033e))) (q (q (w 0x98c13080dd0372 0x1c3838739052a 0x193c32d831a8387 0xaf40a085ff00da) (w 0xa6c2c588db1282 0x70c3bc81210e3a 0x1d5c34b8577091e 0xa3438341218efe)) (q (w 0x1b540d2871d11ee 0x15dc0d380330242 0x199c37540318062 0x25403a40338aee) (w 0x128c0da85530312 0x2f406586bd0cc6 0x14403a40958192 0x122c1e281b5025a)))) (q (q (q (w 0x16f404a888504e2 0x12c2a985128243 0x1af41e28457025a 0x16f404a825a8097) (w 0x34c062867e825b 0x78e1db88928387 0x16742cf82ed072d 0xba449a425f8ae2)) (q (w 0xb32174c4a7009a 0x21bc081402b8056 0x9e4182808100a2 0xa9e13682a9054e) (w 0x182a18dc2370255 0x1134303437582a2 0x122e270847887a7 0x6606980c50031))) (q (q (w 0xe5c07d80c30599 0x144e07d87ae8187 0xbb2061c0c30731 0x31434445218b3e) (w 0x13ec232456181a6 0x16de2ce86f68adb 0x134e27384d30c7d 0x21dc29a833f0c75)) (q (w 0x35c31b45f1826a 0xcfc1e4861a8bf7 0x11b2303c13510ee 0x138408b460b89f6) (w 0x145628a82dc822f 0x184e2b984530a25 0x3ec1cb82df0e69 0x15bc227822481f7))))) (q (q (q (q (w 0x12ac0cb84690382 0x108c1ab41c185ca 0x121e24385148c37 0x1ae2317c85f0db5) (w 0xa2434f464f81de 0x1a9447e86a30c9e 0x19764ba86af0536 0xc613580250061)) (q (w 0x1acc3b088470dd2 0x1aba32ec2950cba 0x15dc2de835912a6 0x48609080328ccf) (w 0xc4012862f0065 0x18be14d829504d6 0xa6c342c2870d49 0xa5414384d68df7))) (q (q (w 0x1c4a26bc65d0536 0x2433f465d850e 0x193c1934723801e 0xbf62bb82fc864f) (w 0x1aac332864f89ae 0xa9c42f47358d72 0x1bbc3bf84a3078a 0xc401280ef0d32)) (q (w 0xa9e2bb81a704d6 0x154c06e85890d01 0x3bc3bf86ef08ae 0x16f41358031004a) (w 0x1d0639a8667054e 0x15dc0d3826b0241 0x199c13580250062 0x1082090c7410e6a)))) (q (q (q (w 0x2214025896102aa 0x1f4c0198095025a 0x940d4826b0b7a 0x69c333826b0062) (w 0x1d0439a81210aee 0x1d2c345864e804b 0x1a82012c0250ef2 0x23dc28882270ab2)) (q (w 0x1a8c2c585c10576 0x15dc143828f0d4a 0x199c24786b70bb6 0x12e01284d70067) (w 0x1bb204ac28f0e09 0x9ac16341218582 0x12c01286670b7a 0x13840a087b0804b))) (q (q (w 0x160415e892d099a 0x12e4a0857f0b52 0x12c096c28f0ecd 0x1d0c26b87390dfa) (w 0x943b087270d06 0x6a616086e48097 0x6a2163c577079d 0x9435786670096)) (q (w 0x1d9c2bf81848097 0x12c341874309ae 0x1b2a0c2c0250aee 0x9402581a98522) (w 0xb04333404b830a 0x9402586e50d5e 0xa6c19386a4804b 0x616170860a8097))))))) (q (q (q (q (q (q (w 0x199435c804b05f9 0xcc37d804b8d56 0x37442940338096 0xec13c87c703b2) (w 0x15c27b83750fd2 0x9b425483c505d2 0x69c01980250cce 0x186c467404b8aee)) (q (w 0x59c23384fb09da 0x2ac1338651089e 0x129c1e286bd01ca 0x15dc46940ab85d2) (w 0x12c01880aa83b3 0x199c0128577034e 0xcc15382950066 0x2ae019862f0cce))) (q (q (w 0x764018866d05f9 0x12c01980ab0afe 0x2ac01886ee8157 0x229a018c0330096) (w 0x964337824d060a 0x8640fe804f04aa 0xc7c2a8855b08ce 0x13e42ed836d094e)) (q (w 0x943338121078a 0x12e0188033091e 0xc242d983a30ae9 0x56402985a70fde) (w 0x157c0fe8219049a 0x129c18f855b0aa2 0xf1427c85db06da 0x25639c8094809f)))) (q (q (q (w 0x252055c2870061 0x2ac38d829b091e 0x123c0128667009e 0x12c0df80310066) (w 0x12e1b685548063 0x98a027c26912d1 0x24f436d409581b6 0x2ae0a288c10586)) (q (w 0x1bcc20881cf10c1 0x1afa090c5a30d82 0xa6c47b82bd12e2 0x3d2090c5a30242) (w 0x1b6c208829b102e 0x3ac05581210d7a 0xe14143828f0b46 0x170a055c57712a6))) (q (q (w 0x3562bb80d50e5a 0x51423a86590579 0x352055c0ab0762 0x201a06ac90911c2) (w 0x137c0e3825103ba 0xc641fc82c88243 0x180406a8121061e 0x8a448485a312ca)) (q (w 0xaf4046814311de 0xa1c05584eb0576 0xa4433441218762 0x432055c0ab0242) (w 0x1741f581190146 0x17cc2ff860d0492 0xddc08d40a38bf2 0x28a086c3f111d2))))) (q (q (q (q (w 0x43423a886112a2 0x3e404485ff0c1a 0x3bc3ab829d0586 0xaf414f88ed0156) (w 0x2541d88145016a 0x11d415e80d7052a 0x2ac1d8814501de 0x2562bf88d28113)) (q (w 0x28e138808908b5 0x1d5a086c2851011 0x43208cc8d30afe 0x48629a82c30466) (w 0xfbc09081490219 0xa7c43b853507d2 0x28c1388089053a 0x9c40558089034a))) (q (q (w 0x824258810c8113 0x4d42e083e907de 0xaec046857f10ee 0x22415e8143028a) (w 0x51405581a50aee 0xe1a044c089057a 0x22414d871d01de 0x74426440a38156)) (q (w 0xfbc051829f0a6a 0x1c2c38e887707d2 0x2ac08c829b0cea 0x1892051c0890aee) (w 0x3be311823d0cf2 0x15dc4a982270095 0x407787d30212 0x131c28882090962)))) (q (q (q (w 0x17041f383e907de 0x3ac2bf8877026a 0x464020848f070a 0xaec04680890156) (w 0x28c15e8143027e 0x9ec13a40418aee 0x2dc2f3860904a2 0x3540be89650162)) (q (w 0x162c2e085c30412 0x46434b871d0e76 0xaec04680890156 0x28c15e8143028a) (w 0x10602085770762 0xd72025c5831175 0x17643fb408987de 0x28e27085ac811b))) (q (q (w 0x2ae3ce85650711 0x2de22d80b18762 0x1b5c369808d0d99 0xa1436b40d5850a) (w 0xa5406a40ef8b36 0x2dc020823501de 0x139c2d640b78586 0x43603282a481df)) (q (w 0x5b2058c0b1016d 0x7402d40b78982 0x3ba00ec1f703ea 0x17dc00e405b87de) (w 0x12c29a805b0c7e 0x19a426e86270416 0x10414280d50d86 0x50c0a28271052a)))))) (q (q (q (q (w 0x7605882b70292 0x138c3c2841d0ef5 0x167c49285a909ba 0x15bc2be859b0b3a) (w 0xce200ec041003a 0x7422d40d58932 0x4da00ec0b1028a 0x137429f40b187be)) (q (w 0x1d4c06c80ef846a 0xd541a787f70bb2 0xc34035806900ce 0x1d6c2cd8317062a) (w 0x7414a87470082 0x22423087b0803b 0x1ec206cc04b088a 0x48629a81d11232))) (q (q (w 0x173c2e6842d0b41 0x19d406c41378bb2 0x4dc38d870b0e1e 0x10444e86270106) (w 0x743878675052a 0x89c10186f2826f 0x213c25c84c100be 0x14cc10d870d0586)) (q (w 0x18dc43a80e708e2 0x1b6c42f82691082 0x17642e9871b11d6 0x2ac36087f70852) (w 0xec400e82950246 0x224321854080bf 0x1c3c00f804b088a 0x81c046871b0e16)))) (q (q (q (w 0x17c09b80650426 0x7438a8295003a 0x1cdc0e888fa803f 0x11209bc04b00bf) (w 0xc00285ef005e 0x8ec06c88eb0bf2 0xa82001c3b1026e 0x1b1c0778005851a)) (q (w 0xd3c03383170ea6 0x16ac1f788ed0006 0x174c28889330096 0x2342c283b10852) (w 0x12c3a9805e8007 0xe00182c2805f 0x12c2d484d311f5 0x1d4c34987370bda))) (w 0x160028808808b 0x16a4222808909ba 0x2342c280450096 0xe0018149028a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302825),(1,42374213525175552633336512284056600601),(2,262470491963554236413025419280),(3,132506655170733),(5,1026915284316102803),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1080981019430133872),(14,842241855499788313),(15,77078244935466151557152793),(16,62125158670361),(18,125358553686040),(19,1026937276964839561),(20,486445391383207977),(21,887299847174111366),(22,11275214855),(23,4868087823739281484818724333780998),(24,116556756066328),(25,954846692409778200),(26,95668116070537),(32,8523522073),(33,101165337780265),(35,62870636635070970534658181),(36,140203236565145),(37,8389353557),(39,1085460429935984774),(44,941344691298836612),(45,68725181620269),(54,14942214005766452543494),(57,77380661429847424087826566),(58,842274296730796176),(62,1053963823134769180),(63,140200283259030),(64,95668115996806),(67,23575750731575332442406921),(68,68727060734029),(69,508966138500227081),(71,24482445096286304323436550),(73,972878684850667668),(74,69827377938511),(75,101166412365957),(76,105015240040582),(78,9445818464107210014865),(79,1144006124372000887),(81,68726255485005),(82,481942341511651369),(83,1135000025904070780),(85,562998337637425177),(87,140204578537635),(88,122606016749714),(89,137454121869459),(91,131403183644839),(92,8449383495615464489004),(93,828719509061050404),(95,990910679572750483),(96,1134996176539451420),(97,66498890031626627358892166),(106,12396720984767072641040),(108,2535581000597888955084768452747270),(109,138550881255464),(118,76171219011326186125287580),(122,66498742336053757865033852),(123,1556633),(125,8634067138275356352722),(128,972894628843036818),(132,564532698138107373520033136656),(133,1085495068914647213),(134,11732696719070832345105),(135,140204712927385),(136,860289793879400594),(139,4543569269174935269188223979733008),(140,138546988892239),(144,20771013044145257318729549461623873542),(147,351306061514465296),(149,3221463057),(150,116559843393620),(151,101165875511440),(154,8523849836),(166,783714856385847430),(169,55616823408919120069165201),(174,123156108116120),(175,9335119983066211024996),(176,1153061708514549982),(177,88859885123836129285840904),(178,1022435876964696212),(184,126459139874987),(187,1148541614534860998),(188,125906430664837),(190,14610172612439882014726),(192,3837377684775725506565),(194,1085495068914720932),(195,55616971036922052972101768),(197,1144040211782901923),(204,8523427179288354660498),(208,77380144799411771899379857),(212,139102448680988),(213,1324114368627269666),(222,8486331028607679537299),(224,1031443076219216006),(225,959355791273533464),(232,2535524053240387856291877473206278),(239,774711502467997721),(240,9445818464105129156753),(241,14295572633),(243,125351036813340),(244,69823915520289693616095378),(246,11141324950),(249,6088155213235491242012),(252,125908376952995),(262,1053962173800874068),(264,499956736397221924),(266,19608344260406572436205103977051848710),(267,16980598910),(274,1126017015703838854),(278,2535581002109046274650047586222086),(288,1085464828586475654),(295,594281343343705720473332793508),(303,9261296970277639069883),(316,1085464828318040198),(337,8707908163813372436644),(342,1148522920890466438),(343,125906430795924),(348,125908847075538),(355,69827377897534),(357,534845713647132756085561458728),(358,887298196832829572),(359,109412279795844),(360,950348591616016516),(361,1022406185653944452),(363,1035953819450753126),(365,1459212463857246212),(366,508967238012543021),(369,1013405584475791494),(374,1053968221517553861),(375,7969822190145161576581),(377,633902075796053851399440351440),(392,125909315944527),(397,2751701009),(398,14942340130748496445506),(400,923326993851793540),(402,1085497816955330684),(404,140200551514246),(405,986377388634980484),(406,1058434982672908420),(408,128657491853447),(412,12396720984770830794768),(414,102265117949996),(416,1062975419295498403),(417,120960776315076),(422,8523427205130031890566),(427,8634076144374293643396),(428,139653010366582),(429,1053966022695624867),(432,184723389906960),(433,139654956302364),(434,1144046255203524640),(435,1067479020399337635),(437,15369732309),(454,62129386938416),(455,8560320693827207323812),(485,14832083066),(488,1139541012483776624),(489,1085496718383685796),(507,9482774990552233869465),(524,1135030266232471708),(525,9298154428528259072029),(526,132506520928461),(536,1053962173263577112),(537,6161744005855139651654),(546,8389533803),(547,486445941138989091),(548,7583539217),(555,15503532182),(557,12549718044),(568,11678179472),(570,396363498399146006),(572,2576128490155799620174094440464390),(577,9408974522701309378684),(579,572019281996062765),(581,172884213794315999364966709908897563541510),(583,8523751509),(602,563009334029361220),(603,1053962173263740972),(607,77380661375799828164313257),(609,139095804723228),(610,1148547663124029610),(614,8389353501),(617,123315045777652445849600045),(628,1013428677710069917),(645,77380144799411771899748512),(649,8117540287063797284998),(650,4685981958661636661293),(652,1085497817693896828),(654,8412553061708635938874),(655,69827176489007),(656,9261319493223376789691),(657,486447590608248900),(658,13503584176538450182190),(664,127558852591779),(665,1080995317913796782),(666,8389484589),(679,1139532215987372060),(681,1144041311428747427),(687,1139543212245663908),(688,123159597826197),(691,139103926198485),(692,30830486299435568262791184),(694,8892375604550803497156),(701,69827377897517),(704,8389484645),(707,1031441426414936227),(708,11342651525),(710,1148550411634647238),(722,725127920196173844),(727,531485236082286662),(728,68727664943149),(730,1053967671761666148),(731,129207985914043),(738,140199075192976),(739,129757876101284),(740,14899912902),(751,9408979025752724644060),(752,28714866187171409132978182),(753,16175161575),(754,1825580282690812405835944039596036),(755,14647012050793696116740),(756,14794766178158820032578),(757,14610172612439680614406),(758,15089787958356128956422),(760,314474552231141825507888570396),(762,1139543212379906244),(763,3350797),(764,14351918195407746891782),(765,12752068631),(766,3219781),(769,1148541614534836422),(770,140202900865211),(771,314474553042920175137133707313),(777,8523418200130002264198),(778,9445818456959310536864),(779,3006759),(780,3252519),(782,684616966576898072),(783,866596415396075995577409290270),(784,17114611931),(785,2271823009066154195719340926566406),(787,311984466277949301900057903110),(789,89070240825423),(790,9224425999028039336070),(792,3252549),(793,9408870918462288740436),(794,14352044320389790793794),(795,12752068758),(796,14610298737421724516418),(797,262471399174598936929398964252),(798,9445881516151260635344),(799,15053020595190753755202),(803,774708206148550700),(805,1053962173263609884),(806,141304359002224),(810,127005942423699),(811,1153054010859307228),(814,139102448681018),(815,1144003375592931454),(816,1026909785281298532),(817,729668911339962396),(821,1035916984536039526),(825,954852191243370580),(827,837765198806908986),(829,1139532766214004890),(830,68727060668445),(831,729666712316706840),(832,1134996176338190460),(834,139098421936152),(836,123156175143044),(838,7822194176213383602217),(842,1153061707440677054),(852,14610384315710249123869),(854,1157565307067269232),(866,1139534415078768788),(868,72844569817319787793203334),(879,140200283291802),(881,137454323122339),(891,137454725931218),(904,9445881522747860492493),(912,1053968771273293926),(913,89070643503128),(914,8560118009301034107033),(916,125359359328361),(920,8634058123378244501636),(924,4161118249),(926,128657894621388),(930,16779067605),(932,72544183235001126378045552),(934,70730720768154582065520804),(938,137454457495762),(940,140203505000658),(942,1153061709118447803),(964,7583809581),(965,131956832239721),(966,1031445275444158674),(967,15503532185),(968,8389492795),(969,972878685320454280),(970,9445872513899808170197),(972,1053968771944571045),(973,1085495068914892973),(974,68727664713757),(975,122060287942854),(976,15905841277),(977,122060287942806),(978,3221463065),(979,24741763325977),(980,1071983720276500646),(981,9371999955467281989758),(982,8302007727800892760212),(984,2150158270771006118235229424582662),(985,137454725775523),(986,125905424138393),(987,954857686586523697),(988,954858789118541908),(990,1026913634846801964),(991,1062975421309100196),(992,1062975421309165732),(994,140203706269883),(995,70125667260751747770007684),(996,56631627382820),(997,101166412488854),(999,8389361723),(1000,68727664844845),(1001,69827377799213),(1002,1139543212379906217),(1003,9335119983066211024940),(1004,9335119940178143903772),(1005,1153061709319864540),(1006,69827377897573),(1007,1153060609606656197),(1008,140200081875097),(1010,1144007225158811774),(1011,1062977070912282820),(1013,72846340749790159054356616),(1014,1148544910921769104),(1016,1144053402029662240),(1017,140200283406486),(1018,1153061707440439446),(1019,1153061709118447806),(1020,1148557009979449534),(1022,129757943210147),(1023,1062977070778040533),(1024,959382182505381981),(1025,77380661380308926557708457),(1026,1157564206683127892),(1028,386269332112014665571836854288),(1029,127008492945558),(1030,14496768148),(1031,1044952224827121797),(1032,1085496718383685828),(1033,572025879736934462),(1034,990912329042010308),(1035,1318974),(1036,77380587593335932066791632),(1037,9408979020804519690448),(1038,77380587593335931865268429),(1039,9445746396616426455248),(1040,127008962683044),(1041,1139531116543770772),(1042,8449599696438547857613),(1043,1004400035360940166),(1044,1564720),(1045,68727664943205),(1046,563009334029361188),(1047,69823915520289693616095396),(1048,15504023718),(1049,12349391001),(1050,680091924392255508),(1051,6789149465043917807636),(1052,1044961022799282309),(1053,1148519071727353990),(1056,104465954054307),(1057,9445818463005818880169),(1058,8707903660214080315556),(1060,1253415),(1061,123156175167516),(1062,12752191641),(1063,7583670304),(1064,2535494342074613072402299276730374),(1066,486445941273698372),(1067,4160987161),(1068,12349390995),(1069,1085497268072390820),(1070,127006345199785),(1071,15503704233),(1072,3020234784),(1075,572024230469492798),(1076,14765695124),(1077,137454457340067),(1078,12349243429),(1080,1085468676608802961),(1081,131403183644834),(1082,140200082006185),(1083,8523849820),(1084,1080989263283986477),(1085,563000536862466116),(1086,11007107220),(1088,101166076862597),(1089,633898146455031147736273125552),(1090,1507463),(1092,572025880072405054),(1093,69826907979835),(1094,534854480019477860843445330018),(1095,1153061708111863998),(1097,118761551372441),(1098,69827377856604),(1099,1153061708514549950),(1100,7969822195093433688212),(1101,122060287819929),(1102,1556615),(1103,12752191647),(1104,1153061708514468060),(1106,12752191635),(1108,141304223744112),(1109,130857454854370),(1110,9445881507354093748384),(1111,7859263336088056529030),(1112,59380540940324),(1114,572019281995743291),(1115,123155771564057),(1116,1080995318115123374),(1118,123156645060754),(1119,628911625031406149845175746576),(1120,69822948024345),(1121,129757876101325),(1122,140754603065531),(1124,12349391007),(1126,69826572509243),(1127,1053962173263708200),(1128,572024230804963387),(1130,8671001163216125796516),(1132,1125988977083465860),(1133,3959808041),(1134,141304223629391),(1135,3959676953),(1138,68727060865116),(1139,1008908579635437593),(1141,7583637536),(1143,16978903068),(1144,1157550457016418404),(1145,15032746012),(1146,140204578537530),(1147,69822948155433),(1148,9445872513900143747292),(1149,131948911886364),(1151,7583809577),(1152,69826572148777),(1153,743151116342337574),(1154,139649587593244),(1155,396332711805108244),(1157,1139541013222342768),(1158,139103322153108),(1159,62125427105817),(1160,9445872513899808170189),(1161,118759605084308),(1162,1135035763589218428),(1163,2271899778577775274351287710793772),(1165,2751668241),(1167,508967238280421393),(1170,1144042962843959422),(1171,8892362086604223414470),(1172,132507124949155),(1174,8523210793),(1177,68725181472797),(1179,8560118009301034107043),(1183,1026937274548166740),(1185,15905824827),(1186,15033401388),(1187,12550373420),(1188,101166076862611),(1189,15101313171),(1190,8264970097524141662340),(1191,1787975236655292420),(1194,35667370430758769427734575),(1195,761199056936648728),(1196,1080952981548081264),(1197,1080956830375624816),(1199,14899937427),(1200,90719507546152),(1201,83566776385560),(1202,14462598659850205601798),(1203,8321974316),(1204,8892159398779179745414),(1207,76473192180283217255039004),(1209,1067479570826682530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac343812111e5 0x12c2d583ef0e8e 0xc022c5851266 0xa5400f82970532) (w 0x1c7c49989048007 0x16ac1f781210e12 0x1cfc3ad869b0096 0xa64020871f0b0a)) (q (w 0xc00fc71f052e 0x682001c01d0082 0xb8a02fc2e3081e 0x2362e8843b0a5e) (w 0x1fd2077c369081e 0x176421480ef006e 0x4dc05586c0826f 0x6961d8816d91ea))) (q (q (w 0x96c02380ad0b49 0x4dc19081f300c6 0xdc42ec87f501ae 0xf2c0464047837e) (w 0x9e402380638c96 0x16642be82691082 0xdc407380e90b2e 0x174429787f508e2)) (q (w 0x852023c5d90852 0x16a402588090966 0x1af436885790922 0xccc09b86690d8e) (w 0x14ac05585110afa 0xec42ec84290ba2 0x20c1b8804700c6 0x14bc3fa84710156)))) (q (q (q (w 0x16642be84290ba2 0x176444e83b10b2e 0x69414b829900c7 0x2360018295003a) (w 0x256c36980cf04b5 0x18dc07380ab0642 0x22741d882691082 0x4fc01782c2819f)) (q (w 0x3ac08a840f0002 0xbe1998693070a 0x1bb20d2c9330da5 0x1c6c0d280cf005e) (w 0x340578748805f 0xa6401785970b32 0x7414a808d0e36 0x7438a402f8006))) (q (q (w 0xa64022408d805e 0xbe017808d052e 0x1b042d484dd0679 0xc2be802f0f3a) (w 0x20c0024045803a 0x12c2d484dd1076 0x21d405584450112 0x161d8889d04d2)) (q (w 0xb437086dd01b1 0x409f88ea805b 0x3ac2d583e7005a 0xa5c14c8005070a) (w 0x15f400e8295008a 0x7400f802f0006 0x166c38e40038082 0x1ab43fb40058b1e))))) (q (q (q (q (w 0xa1c3b8401d800a 0x7438a801f8006 0x1b5200ec2950006 0x251c14282350f4a) (w 0x1414a87f70bae 0x7600e801f0006 0x7438e87f90e29 0x160018005052a)) (q (w 0x80a00ec0d50ddd 0xb0c383822700c2 0x29c26084b9109e 0x20ec07385330d02) (w 0x18dc42f884110ea 0x1a6447586ef01b6 0x304053825a803f 0x18dc134884101ce))) (q (q (w 0xadc2fc8641003a 0x144400f81450292 0x10a435685d90ba6 0x1a5c14a87710fee) (w 0x13a00ec0030eae 0x18dc07480e7014e 0x3d200fc7830d32 0x72016c15d0832)) (q (w 0x760028299052e 0x1b5405a88350fe9 0x165c48a81370d5a 0xb2017c7830b32) (w 0x8bc383802f051a 0xa541c280eb0586 0x1dc2016c0030dde 0x3d4017c6d5081e)))) (q (q (q (w 0xb4022c13f028a 0xa541c280eb003e 0x9c42cc8597122a 0x241c060401f8006) (w 0x39c053825b015a 0x18dc134884101ae 0x1bbc02288ea805b 0x165c48a801f005a)) (q (w 0xe14075801d0b32 0x141388003052a 0x12540bf81c4800b 0x7e05680f2803b) (w 0x39c46c819504b6 0x18dc134884101ae 0xb6020889d042e 0x1bfa022c0150c59))) (q (q (w 0x1fe414786e710c2 0xa540168041042e 0xb414888b6805b 0xa5402082170ff2) (w 0x112002c3b1000a 0x87c299402d8662 0x84c29e40458982 0x23627f864a80c3)) (q (w 0x29e3ef85050fcd 0x46c08f8085024d 0x1d6c05a814508ea 0x3e41d880050082) (w 0x51414b85bb07ce 0x2d410b82870e3e 0xc3c382910dae 0x2161d880050082)))))) (q (q (q (q (q (w 0x195a055c4ff06c9 0x213c3c284ef0f56 0xc00287870156 0x16e414787090082) (w 0xa4436b8145010a 0x1402080030f0e 0x21600280410ee6 0x8423a85fb0de1)) (q (w 0x1e1c14a88a906c6 0x1402083b10006 0x12c0e84003810a 0x21615d800580b6) (w 0x2ae044804b0459 0xb4057c40f0a15 0x10f2060c5cb0a52 0x4dc24140cf8772))) (q (q (w 0x2aa06ac7f70d2a 0x36600182bb11be 0x2073c5970181 0x15f42d540f38796) (w 0xf9c20080c101eb 0xac419482e30342 0x2214134866e81f3 0x33a07cc0f90237)) (q (w 0xac419482e306e2 0xec1dc83aa819f 0x2067c0cf006e 0x39c48a4127902e) (w 0xb8c000805f0802 0x35415882ab0652 0x1a6447f87830d5a 0xe1407587710852)))) (q (q (q (w 0x10040d040d58006 0x1e2438d40c18182 0x5b42e740e78de6 0x1c542ec842901f2) (w 0x233a09bc2850762 0x1fdc0778597008e 0x176434a811b0852 0x10a407c40478762)) (q (w 0x212a023c5d9008e 0x65c254825b0ffa 0x16a426384e30ed6 0x1b9c13488f30b0a) (w 0x1ff2023c137008e 0x65c12d89590956 0x9a42d484c710f2 0x39c2c287890dda))) (q (q (w 0x19c406c40ef8006 0x3bc47d86f50df2 0xa14001804701ce 0x17644504047851a) (w 0x39e001873881b3 0x236c46f80630b9d 0x23ec2ec8429019e 0xa1407388f30de6)) (q (w 0x11c00188ff051a 0x1b3c256810a808f 0xe2c2f282d505b2 0x2b42b5825304a2) (w 0x81412d827304ee 0x1af431182690326 0x16142d583e70002 0x1b4c22d86bf0d82))))) (q (q (q (q (w 0x50c0a480ab000a 0xaf415d804b027e 0x11c36186690d8e 0xc1c280eb0762) (w 0x30420084828003 0x10a42ec81a1015e 0x20ec3b8869905c6 0x1e0a002c69910ea)) (q (w 0x36c37780050f12 0x1b5414687070006 0x436a80d50002 0x1615582608003) (w 0x3640b0840d12dd 0x414885d70852 0x11c26186d2808f 0x11e00082910006))) (q (q (w 0x242c0af84ef0eed 0x1b34148800080c7 0xc15e4001808e 0x2ae27f8910808f) (w 0x4057c145008d 0x1b7c14281128003 0x11c0a180848183 0x1cfc3ad869b0006)) (q (w 0xa3438480410002 0x402080af0dae 0xa4405786d68007 0x10400080030f0e) (w 0x1f5c27787048003 0xecc0bb400387a2 0x11e2c785de8083 0x702042c3370c75)))) (q (q (q (w 0x26c0ad40af877e 0x73442c40cf81d2 0x366176856c81ab 0x1d82073c3b31159) (w 0x100410640ef89aa 0x44e2cd875c81f3 0x55c02f80f90341 0x20ec0b081130526)) (q (w 0x413488750852 0x10bc05b80c080bf 0x173c2e688a504c2 0x1d9205bc59b0556) (w 0x161437e805f0b62 0x20ec03880b70e26 0x43b3826910ea 0x17e000811b0ebe))) (q (q (w 0x30205bc4fb0ab5 0x21042998873065e 0x1c4c15587c510be 0x20ec03885a90b0a) (w 0x9a408d894b10ea 0x10a437e876509ba 0x17c3af85d90002 0x10d202fc0010ece)) (q (w 0xde41d380e7019e 0x13a2060c3b30852 0xd62067c3790766 0xed41cd40e782b2) (w 0x6440cf82ce81f3 0x161428e41139042 0xa343b885ab0b5a 0x105c20583e7050a))))))) (q (q (q (q (q (q (w 0x25e13480968237 0x1d6401680f500f9 0x10141f381150236 0x21a2016c379082a) (w 0xb601680f581a2 0xe7208dc19105a1 0x67c08d413785ca 0x5761e084e88237)) (q (w 0xc6c266848b0b51 0x6b40c3415f8afe 0x76118801c82db 0x5de191832f0a1d) (w 0x5a413e821d03c9 0xca20b4c4c5111e 0xaba0d0c26110e2 0x50411641a584d2))) (q (q (w 0x69e26682bb057a 0x14f42a18517011d 0xce01986ae811f 0xaec09a85390c0d) (w 0x15fc2bb88890b82 0x73e2ce8574838f 0x19120e8c29b038d 0x13742d641d98c62)) (q (w 0x7962ce852083bb 0x176c204836d103d 0xb441cb41f3877e 0x5c0068015059a) (w 0x13bc0f981f58662 0x85c2ed87950156 0x1432055c409077e 0x2ac10b8795051e)))) (q (q (q (w 0xdec3c6832f0646 0x1fc2055c409077e 0x13a435d86d7028a 0x2ac45485d7019a) (w 0x7d2055c3bf06f6 0x85c1cb82df0f66 0x34c32f80ab06f2 0x2ae1df8409018a)) (q (w 0x7ce2b9845501f5 0x34405585d70181 0x1c0a055c409019a 0x2432060c7010f92) (w 0xb7c39840ab8156 0x8b409541f785ce 0x1114266867d0f62 0xe0406f83a88257))) (q (q (w 0x7f6225884481bf 0x80e02b84a503ad 0x176409f83e70c29 0x71c3c082bd0b56) (w 0x1b42102c5850e66 0xa6410240cf819e 0x236c2d484e10f62 0x1d3c399868f0b0a)) (q (w 0x1c62102c7750b02 0x133410282098506 0x33e3be80cf0636 0x8162d585850411) (w 0x82e47580cf0ed9 0x1743d881290239 0xb0c15e8181040e 0x138431f85f70636))))) (q (q (q (q (w 0xfcc3ce85ad0ac6 0x1ccc347820b0ec6 0x16040f584970e9e 0x82202ec775099a) (w 0x135403041299266 0x8141fa80cf0f62 0x1d3c399868f0576 0x1db42668581092e)) (q (w 0x51c0a081290ec6 0x33a02ec05d0eea 0x4a43b1805d0472 0x5fc416405d8eda) (w 0x174381806189c6 0x21a02ec775092e 0x7140e48123041e 0xd9c1a040878576))) (q (q (w 0x150c2c18084819f 0x137422285a90b5a 0x16642cb8720810b 0x60614187028253) (w 0x63433542058fa6 0x435a419b8336 0x82606880c90ec6 0x9b406e81530b89)) (q (w 0x82e02e877e82a7 0x54c0c481950cd5 0x4c0de41538192 0x125c030401384d6) (w 0x6f416b8774837b 0x1b7a107c19b0e06 0x1fcc30280a902e2 0x654335837d0526)))) (q (q (q (w 0xb40cb81930312 0x4840c0419584d2 0x4d419f8207053e 0x21dc16182bd099a) (w 0x1c6414286d1028a 0x1d3c399868f03a2 0x24343bf41218f02 0x1c62090c76d0242)) (q (w 0x23dc3bf8207850e 0x1c0c3ba849700c2 0x224c0cd82d70dd6 0x1ad413583c104b6) (w 0x4863c0876d0242 0x1c620cdc8c1040d 0x51446088610302 0x82436887810dd6))) (q (q (w 0x60609080cd0d6a 0x1c6414382050efd 0x60405787751182 0x82406686d10d6a) (w 0x1e043b686910242 0xc60008030815f 0x2be3c080af0ec6 0x1ad405e81a50025)) (q (w 0x10241054121815e 0x224c05f86d10dd6 0x941be83c102ba 0x1e043b686b50242) (w 0x82c3684121815e 0xefc1cc87ad0812 0x1dfa0aec0010ec6 0xa14148871903a2)))))) (q (q (q (q (q (w 0xa4a0c0c7810e66 0x64c3ba877f040a 0x96c0c086d10336 0x1db40ae86eb04d2) (w 0x1d8c1be80c50f02 0x57605781210002 0x3141be86c50ed9 0x4840008763015e)) (q (w 0x51414286d08303 0x1c64141870310c2 0x1dfc375873303a2 0x3140ae81a50302) (w 0x2bc09080010ec6 0xff417640af8f02 0x4863ac83990736 0x15d41cb82eb0251))) (q (q (w 0x314335844f06b6 0xde43ac812101a6 0x486057876d077e 0x2bc2de80ab0ed9) (w 0x1540b682928157 0x6b441d80051192 0x96c06980c50cd6 0x1bac1348875032a)) (q (w 0x484055877f00ba 0x2bc348802d0da2 0x25240b6866a8157 0x16240c9807100a2) (w 0x1ad413580af0b8a 0x48605587630002 0x33c1b382f90ff9 0x188403983bb07ee)))) (q (q (q (w 0xb5c440866b089e 0x484375801300ba 0x9ac057876d0d22 0x1d8c3bf80010d6a) (w 0x17636882930156 0x174039c2ab01ed 0x1d8c00086b5015e 0x4c107405d8156)) (q (w 0x32412d81530dd6 0x9ac057877f00ba 0x2ac3b180010d6a 0x1ad4057876d021e) (w 0x17605587630002 0x1f6a055c4a70ffd 0xedc1cc40af8baa 0xef43c9410f86f2))) (q (q (w 0x4a60db82608243 0x14920a9c5850b61 0x107c444415d8c2e 0x43dc8379075a) (w 0xa1c34c81ed0e46 0x1a7413382950aee 0x4401b867700fe 0x1dc037803b0072)) (q (w 0x104344407f80f2 0x1c8c15a80010f72 0xdc00781ed04ce 0xec01c80110012) (w 0x9c403c807700de 0x8c22e400980fe 0x124c2a0400f9162 0x67422688d48023))))) (q (q (q (q (w 0xe624d805c806f 0x17201dc44b00b9 0x11bc3cc404188a2 0x1de295805c80df) (w 0x17203cc46f0f15 0x11fc02e407f88f6 0x65623e805c8303 0x1720cdc48100b9)) (q (w 0x127402e42058942 0x826252805c840f 0x172105c49f00b9 0x6d402e420f8946) (w 0x856229805c836b 0x17210dc52700b9 0xbd402e421d8a5a 0x6e60dc805c843f))) (q (q (w 0x1720d7c1af00b9 0x6ec02e41b38366 0x8b6418805c8377 0x17211ec82f00b9) (w 0x21ac02e42499042 0x946494805c849b 0x172129c5c700b9 0x163402e42559186)) (q (w 0x9ce2fa805c84cf 0x17213ac85b00b9 0x22ac02e42778bc6 0x9f623782f284f7) (w 0x172003c00700b9 0x7a402e41998332 0xa86405805c83d3 0x172152c53100b9)))) (q (q (q (w 0x18f402e42a78eaa 0xade3f3805c855f 0x172160c88f00b9 0x12402e42c98f52) (w 0xb5e3f6805c8093 0x17216cc55300b9 0xd3402e42df8faa 0xb8e42e805c85c3)) (q (w 0x172173c85f00b9 0x11bc4b942e988ae 0xbce3c7805c85d7 0x17217ac61300b9) (w 0x11bc45c40a7814e 0x30623780c085fb 0x1720b4c16900b9 0x44c02e43058caa))) (q (q (w 0x80e101805c8227 0x11202ec1fd00b9 0x11bc0b8404588de 0x4e237801282e3) (w 0xf9c2b388770d01 0x180c32f832d0a26 0x2416782d10766 0xf042b381f483fb)) (q (w 0x19cc0fe868883eb 0xc433941fd8002 0xc84195832d03ea 0x19fc2bb85bd06b2) (w 0x23620fac00903fa 0xed41d2430f8012 0x3be07787648633 0x209a040c0090101)))))))) (q (q (q (q (q (q (q (w 0x24120431f8012 0xab600482ac8483 0x262193c0090651 0x2419040998012) (w 0xb4600482d08643 0xcaa194c0090f8d 0x24169432b8012 0xb3600482cc85a7)) (q (w 0x89213cc00904f1 0x2441d42258012 0xcbe00488ae865b 0x25a2170c00905c1) (w 0x2428943318012 0xcde00486c88667 0x13a17ac00905e9 0x24061404f8012))) (q (q (w 0x70600481c08187 0x682015c0090055 0x240a641a18012 0x7de00481f6829b) (w 0x43a004c0090235 0x274193411b819a 0x50415e409d8b9a 0xdf40f4433d8532)) (q (w 0x9820f4c1b5054e 0x159c07d434d82de 0x1ac4460877281f7 0x14a406a809c86b7) (w 0x163c2ba806f05d6 0x22f4197835b0c9a 0x1c543b78259032e 0x1d7c14886cd050e)))) (q (q (q (w 0xc143b886b10002 0x158404b825b0d12 0x27635880010ebe 0x6240d688c90661) (w 0x276134876f013a 0x1dc206ac8b7109d 0x22dc16142eb8522 0x274358823505d6)) (q (w 0x27414786fe813b 0x3943e5409d8ee2 0x9bc4a485890d12 0x8d415f4331813a) (w 0x15d41c18014857f 0x206c2ad806f09fe 0x26c15f876f0c9a 0x73414a80fd027e))) (q (q (w 0x7b413180510396 0x15e41ac858f0b8a 0x1bfc13780dd05d2 0x22f412c8771051e) (w 0x1be1988197013a 0x218204ec0770b95 0xa1c38a41cb916e 0x7363b8877311ee)) (q (w 0xbac03781cb0dcd 0x3341db8912857f 0xef448942eb84d6 0x1ac21adc26b0663) (w 0x125c11781c51092 0x1bc37382bf02fe 0x1bc02186e6857f 0x10e00086b104d6))))) (q (q (q (q (w 0x1d7a0bcc26b02f1 0x1bdc2b340438086 0xafc3b5836b06f2 0x73402187710b1e) (w 0x37a021c06f0dce 0x10c4a2406f843e 0x44c06282e08087 0xdf4004838e81bf)) (q (w 0x73603b85cc8227 0xd6415fc0730e29 0xd76021855d0b0a 0xd8e1ae85a90085) (w 0xec01c890308cd 0x1374271876f0ed6 0x8bc0218363098e 0x53407e43638dfe))) (q (q (w 0x1a2406e80bd0526 0xd8c394817900a6 0x168c16b81bb0372 0x1cc0d1826b0086) (w 0x32414940fd8dce 0x124405d817504b6 0x9ac37f86e701fa 0x1ce03980430b46)) (q (w 0x9ac0bc81971299 0x2ec3e8876a8177 0x10c37f8073035a 0x1ce135883306ba) (w 0x1cc3b9857706b1 0xfcc08d875e80e7 0x1daa05dc04307ce 0x10c37f81970fa6)))) (q (q (q (w 0x536255883881fb 0x1820b9c1b902e5 0x87c0c041bb8926 0x85610a81af0303) (w 0x1aa401183f3129d 0x117422f85ad0cfa 0x8e24985a90ac6 0x8c424c80010109)) (q (w 0x1cc00086b085af 0x1cc06a86b086b3 0xd762b0825a81ab 0xcd416d81d906c1) (w 0xb409a877283b3 0x1d7c02186ff09ba 0x1bfa19ac76f06b2 0x35619a876f01aa))) (q (q (w 0xb94089880110ed 0x10c0dc856105c2 0x1cc35880010ebe 0x15d219ac0d50072) (w 0x2044089873d0b32 0x1d7c172841d01be 0xec03986b10002 0x1dcc06a82670072)) (q (w 0x6d43734113866a 0x1bfc089876b037a 0x6b437341138086 0x1bfc2b080d10396) (w 0x1cc35880010ebe 0xcd60d286e684cf 0x1d7c37f802d0395 0xd6603986b10002)))))) (q (q (q (q (q (w 0x9a4271886d1161 0xd6437383350ed6 0x44c02186ff04ce 0xcd6134825a84cf) (w 0x3f6133877301fa 0x129c263890308d9 0x8bc24885a905ca 0x68c000875f01aa)) (q (w 0x1dcc3e9876b0afe 0x1cc358811304ce 0x1582089c0430dfe 0x44c37380fd035a) (w 0x1cc35880010ebe 0x44e09a804281fb 0x35407e82690341 0x131c172846c8343))) (q (q (w 0x12a40d087730226 0x43af80d5032e 0x1206ac0730d62 0x1dcc2c2871504d2) (w 0x1dac27187d30b52 0x3f402186ff01aa 0x23dc1428714800b 0x1b9c0e5802d0ee6)) (q (w 0x43af86ff000a 0x2aa002c0730d62 0x1540b640738076 0x6b442088c9064e) (w 0x43af826906ba 0x239a055c0050326 0x1dcc00286cd0506 0xa3400240ab8156)))) (q (q (q (w 0x2ec2d540ab8156 0x1b3405586b10b0a 0x1c92055c7150086 0xa3405540bb895a) (w 0x15e417940ab800a 0x3f602885c481ab 0x2ac089c2830009 0x91411f80808157)) (q (w 0x1ac449982be8343 0x72e3af80430002 0xfcc0e588770ee5 0x23ca0e5c0430ebe) (w 0x72e0e5800503d6 0x8fe13580c90661 0x1ac2122c2eb0395 0x1b9c36682450042))) (q (q (w 0xa6c16342458156 0x10c0e5802d0ee6 0x44e0898715048a 0x45e19e81170b51) (w 0x72c25382e50215 0x42e00281130ede 0x1c542c288db022d 0x14266831b0506)) (q (w 0x1dac2c080ab0dce 0x7ac47980430216 0x1edc3b24005800a 0xd441aa84728087) (w 0xd3c11c85408157 0x1d0a085c49106aa 0x3ea089c6ab0002 0x45e2b885910b26))))) (q (q (q (q (w 0x5c00a800d0c55 0x91601887428397 0x42133c4f30ffd 0x86c40c40118472) (w 0xa8e1a482a2857f 0x12179c3bf0009 0x176c00243318bae 0xd76204800486b3)) (q (w 0x121b0c3c10009 0x55c00243638822 0x5560aa800482af 0x121b2c40b0009) (w 0x103400243678bb2 0xdde203800486eb 0x121b4c3690009 0x109400243838852))) (q (q (w 0xe262138004870f 0x121c7c42d0009 0xdb400243978856 0xdbe1b7800486db) (w 0x121b8c3710009 0xee400243a3878a 0xeae1fe80048753 0x121d6c3ff0009)) (q (w 0x108c00243b38802 0x5460a88004876f 0x120a7c14f0009 0x10fc002415982b2) (w 0xeee21a80048773 0x121dfc4390009 0x10dc00243c18876 0x1621e8004878b)))) (q (q (q (w 0x45a1e7c35d0a9d 0xef403743d185e6 0x3ee17980fa80df 0x8a06cc32301b1) (w 0xeb40e5402389aa 0xd7417a874487bf 0xfa61da875b0b1e 0x1d0c000880d0d55)) (q (w 0x87c15243eb87d2 0x1aac05e80cb0c56 0xfbe1f487430002 0x1aac1f783a307d5) (w 0xfa61f487430002 0x9cc0c8806f0055 0x1d4c355803b0abe 0xe142478001004a))) (q (q (w 0x3341ae810e84e7 0xfae1ae8398821f 0x34c06282a503f9 0xde408786ab07d6) (w 0x9cc3a183b5043e 0xe0c3cf410f87d2 0xa961c1889a84e7 0x1d4c37080110e95)) (q (w 0x43c1028209040e 0x1aaa008c355069e 0xdb41dd410f8002 0x1be411a854087d3) (w 0xd541a7848d051e 0xdd41ef40118022 0xe8c179811287bf 0x4446e875307d2))))))) (q (q (q (q (q (q (w 0xf4427785ba8227 0x1d4c1bc80fb81f6 0x44c1db801111ba 0x44c1c1875b048a) (w 0xfbe1c181608227 0xd741ef82450eb6 0x443a988dd0226 0xefc1b286c68023)) (q (w 0xcca089c13f028a 0x13541bb81090b0e 0x165c2cc85a90396 0x19c14a85cf0afa) (w 0xc54186806b00d2 0x1d5c1798379062e 0xf7e11a86f90022 0x26e1df809b0775))) (q (q (w 0x44c1c683df0579 0x123410f411385e6 0x44c07286aa87bf 0x1e7c1ef8379074e) (w 0x87c18c411385e6 0x15fc2bb85be87bf 0xd4c1aa81130eb6 0x44e3a980110eae)) (q (w 0x65c0cf80cd00b1 0x92417083070606 0x16617980df05ca 0x16206fc48d090a) (w 0xddc1dd4059840e 0x9dc0e5424986d2 0x9241b683bb0756 0x2aa170c11305e6)))) (q (q (q (w 0x1d2c055c4890886 0xb861708579060f 0xeec40883ab0395 0x9241b682e5094e) (w 0x44e170811305e6 0x1d6a0e5c1910c55 0x1d6a170c5770706 0x2563ab8383012a)) (q (w 0x44e08982e10022 0x87c13b81f70605 0xd4e1b682f3076e 0xf6e1ee83db0ae9) (w 0x4621eec1190eb5 0x14ea08cc0110aee 0xd541a784d50926 0x1f021f8c0110eae))) (q (q (w 0x8e426386e1032e 0x37c1c6853b0622 0xd541a783f10212 0xc34035806900ce) (w 0xd9c3a98317062a 0x37e08981190eb6 0xec0cb820b08cd 0x441b383dc8227)) (q (w 0xc46065862a8233 0xea4170889b021d 0x15e410f80df0e86 0x123421981ec85c3) (w 0xd541a880e50092 0xc5403483f10212 0xc5c033806b061a 0x37c3a180010d56))))) (q (q (q (q (w 0x4643a980110bba 0xfc43a9404985c2 0xd41b783088233 0xa8407181ed8102) (w 0x7b2071c3bd043e 0x88c07183bd072e 0x87c116803b04f6 0x43c0f6c20701c7)) (q (w 0x72a111c0df0e86 0xdb418141cb833e 0xa86102821f0752 0xea41dc831f0775) (w 0xd1c2a8855b043a 0xc22170c049068a 0xb8401383a9043e 0xa84102822301be))) (q (q (w 0x88c3a5811906da 0x15e40e58306804f 0x15e40554119804e 0xa8c1ab40ab804e) (w 0xdb40b084a70776 0x1d6c3a9817901ca 0x4122810b0d56 0x19c08c80ab0212)) (q (w 0xc54186806b00d2 0x12406f8743062e 0x1261d4895f004e 0x39448987cb0621) (w 0x124370810f04d2 0xea406f874312be 0x9c2bc8011012a 0x9e0cb87bc8023)))) (q (q (q (w 0x15d2024c0010d45 0x7d2033c3e107c6 0x1a600a8017001a 0x1ae0c880c50641) (w 0x85c2c9859100d1 0x25428287be812b 0x6d416440958ade 0x37e1b483b88157)) (q (w 0x1aa2084c0110c4d 0x442f5410b8022 0x4660088638821f 0x1b20e5c0110bf1) (w 0x442f6406d8022 0x88e008863e83eb 0x18d2122c0110bd1 0x4418e42a18022))) (q (q (w 0xb26008863a8547 0x1ec2170c011122d 0x4442843038022 0xc360088622860f) (w 0x5f2188c0110bc1 0x444b2417d8022 0xc5e0088478862b 0x134a18ec0110be1)) (q (w 0x440af431f8022 0x69e00881a682bf 0x15a2095c0110255 0x4404243218022) (w 0x21e0088086810b 0xb5a011c0110045 0xc437240118022 0x1a3438942d7832e)))))) (q (q (q (q (q (w 0x165416b819d0062 0x25610b809507a2 0x14f404282130255 0xd16161812309ba) (w 0xf2409282370605 0x49644482bb057a 0x46616d86310231 0xd4a1a7c37907bd)) (q (w 0xde410f8319040a 0xddc1d589248633 0x129c172836b1022 0xdec1d5878c86a3) (w 0xd561e9874c86a7 0x27a1abc0010ed1 0x39448982ef017a 0xe361d1826b1066))) (q (q (w 0x56413580e5025d 0x38c49f438d871a 0x38e0df84850922 0x832003c0070df9) (w 0xd6447c82bf075a 0x124413b43dd812a 0x1bf21efc4990eca 0xc7c00343e18f36)) (q (w 0x1e48d813503ea 0xcc0e3829d053e 0xf7c10683c701c6 0x10741b683dd0ece) (w 0x126449f87650076 0x1c9c0df84850922 0x1c3b340e38d06 0x1c9c19183c707ba)))) (q (q (q (w 0xa7c14e80390d06 0x107413b820c800f 0x1e1b680070076 0x2541ac80a707b9) (w 0x1c9c0e340a78ece 0x1c053c36d014e 0x1ce437e40078072 0x1a213bc5bb0a02)) (q (w 0x207218fc3ad06ea 0x164c2e080690a22 0xafc18f82770afa 0xd642bb836d040a) (w 0x9dc0e3876684ef 0x16040af42778e4e 0xafc14486ca857f 0xa6c38986830e4e))) (q (q (w 0xc7c1458766863f 0xa6c38980070ec2 0xa1c3b3428b84ee 0x1c4c14586fd0fa6) (w 0x1c3b082770536 0x5d413a40078066 0x8bc4308307010e 0xcfc1f086830e4e)) (q (w 0x15fc2d484c710ee 0xa7438982870ece 0x9401c803b0536 0x9401c80a701d6) (w 0x1e071800701d6 0xb82043c2c70ec9 0x76a053c33f0962 0x173a071c26d01fa))))) (q (q (q (q (w 0x58410640fd8706 0x9d61b6830883b7 0x23e213bc4e31161 0xedc1dd428b812a) (w 0xb861208556858f 0x215a184c5771111 0xa5417342bf857e 0xc8e1d483ba863f)) (q (w 0xa0c1eec7910e25 0x117c220857487bf 0xf8e1ba820c87c3 0xf7e14783df0ecd) (w 0xcf40958297034d 0xf7c341872709b6 0xa3436582830e26 0xfc612388428257))) (q (q (w 0x15bc159838f0b9d 0x156c13e84670482 0x16043b0819d094e 0x7d419f8223095e) (w 0x236c18d84cd0b56 0x1c9c1f886e5067a 0x16141ef84c70d06 0xa3436582830e26)) (q (w 0x1d941b6812b0eca 0x91c0ea412b8256 0x64c13481b5041e 0x87403b82b483ab) (w 0x1c9c0e88768843b 0x9060ce82528447 0x3bc111836d055d 0x131c14187130482)))) (q (q (q (w 0x4ae096812b07be 0x1e22096c2950e71 0x6c0ec42238536 0x72423185430116) (w 0x124c26c817f0462 0x1e940d4805e8037 0x762045c6e50256 0x22c422e85430306)) (q (w 0x110c041849309b2 0x1bf414a87888353 0x17120e4c7650256 0x22c35782e70352) (w 0x1bf402182230ed2 0x1b943b287610256 0x85c2e6408b8392 0x14f414a87670a22))) (q (q (w 0x88c3b4873902a6 0x1bf426c808b0462 0x1d943b084930256 0x1b7c05480b08117) (w 0x23143f984bf008a 0x1d9417387dd0ed2 0x21c3b4404584d2 0x1b9402282950556)) (q (w 0xa1c14287670376 0x1d943b0812b0dfa 0x1c4a022c08b0e26 0xa4414386cb1182) (w 0xe8c1c18004810f 0x943b4804506da 0x12b4401408b81d6 0x2c443086e48163))))))))) (q (q (q (q (q (q (q (q (w 0x4fc0a881590102 0xdb401287690116 0x3ac022812b0dfa 0x1f4c04387668117) (w 0x1abc3b0812b0dfa 0x138c2d640878116 0x1d9c1d683e28117 0xeec0b083e70116)) (q (w 0x2c61b683a90706 0x1da20a9c37503b5 0x1d8402280870162 0x652022c12b0dfa) (w 0x21e020821b036a 0x1d82058c3830139 0x6fc02f41618fa6 0x11429b863280bf))) (q (q (w 0x6a400387688353 0x1e8402e41a98dca 0x6a416f8767032e 0x17c3b4405d808a) (w 0x6a416f812b00ba 0xe1c04e405d808a 0x25240d78672813b 0x65c137814d0406)) (q (w 0x18cc3b4414d8076 0x5343728537000e 0x1e022805d0d5e 0x16244a481ad0ce5) (w 0x1e843b3405d8f6a 0x1b2a0d4c04509f2 0x1a0c3938307050a 0xf4c1b6827c835f)))) (q (q (q (w 0x6bc37281970377 0x16f409a84e70a3e 0x4ac37e84a7000e 0x6a414387670afe) (w 0xb5c0dd41af808a 0x11425380070b7a 0x4ac37e87390352 0x1e0d787130536)) (q (w 0x54e1d6838302a5 0x152c2be83cb0781 0x1ce414a85d10b9e 0x6a611782c3027e) (w 0x1d9c023c153008d 0x1da409586fd0352 0x11425486e5000e 0x54e00387690706))) (q (q (w 0x3dc2be859b01e5 0x4fc39c82950b9e 0x1aba0d4c22f0586 0xcb412580e300be) (w 0x1b940cb826910ea 0x4ac37e87670352 0x54c0038769008a 0x1140038769008e)) (q (w 0x1e00387690706 0x9ea023c2970605 0x14f4288803b040e 0x4ac37e84990462) (w 0x38e0038765008a 0x54e279816904a5 0x1bf414388f70e25 0x8340a987690256))))) (q (q (q (q (w 0x1d9c04a85bb075a 0x38c26384dd04aa 0x1d9409586fd008a 0x10c3d240e3800e) (w 0x1b940a686af02a7 0x114003812b01c6 0xe0400440e38d96 0xec135857504b6)) (q (w 0x44372414d8192 0x1c9c0a686af00be 0x1d9409586fd022a 0x38c1488767000e) (w 0x55c0404011808a 0x1d942bd86fc829b 0x1c07182910ece 0x4600887690256))) (q (q (w 0x1d9c3b285b10df9 0x38c14880110afa 0x54a008c12b000e 0x1aba071c0070256) (w 0xa4436580e304d6 0x1abc0a2808481c7 0x38c3b3826b0586 0x4424686fd0e4e)) (q (w 0x1c3b2812b0086 0xc0417c82a4810b 0x38e0c887fd0682 0x173c2e582b105f9) (w 0x13cc282820d07b6 0x5e4339844f01c6 0x1b9448087690026 0x25400387650022)))) (q (q (q (w 0x38e02282870e26 0x114071819700b9 0x1e943654045810a 0x1c09580430522) (w 0xaea022c0450d5e 0x1143b3805d868a 0x1d94008848d0086 0x1c9c09586fd000e)) (q (w 0xd742dd40078d06 0x10e10780868023 0x4ba022c1b30fd5 0x21609080e501ce) (w 0x21e02b80d504de 0x11a206ac3650dad 0x38e0cb82e50076 0xaf2073c19707a5))) (q (q (w 0x5141348841052a 0x7f406886d70243 0xcd4095c0d3018a 0x21c35d80010ed2) (w 0x9a4458830482a7 0x1c2427187e502ea 0x54c0cb877b0326 0x25c42c81fc82a7)) (q (w 0x55e04386bb04d2 0x6d40ab82170449 0x54c3c3828705b2 0x21c35d80010ed2) (w 0x4095876882af 0x472095c0870d76 0x22fc1ce810707ce 0x13940f882d50532)))))) (q (q (q (q (q (w 0x215c114823309a2 0x5d416188b10f92 0x55c095832f066a 0xa1c38f828f0e12) (w 0xa4436b814504d2 0x43b481530f0e 0x7f2083c0870d76 0x69406980c50316)) (q (w 0x43b481070ef6 0x21e04386bb04d2 0x9e40d08199049d 0x7a4464837d0432) (w 0x6d415380ab0416 0x41e14887828157 0x4ae02b83c30209 0x22620a9c03b08cd))) (q (q (w 0xd7405f41578746 0xdb41dc416986c2 0x544040418b85e6 0xbcc139415182b2) (w 0x15c1d181028333 0x6b40c481d68353 0x6ce0ac8102835f 0x4bc0d4405180a2)) (q (w 0x39413683a300a2 0x15c1d1827480a3 0x6ee038812e8353 0x2f40dd83bd01fd) (w 0x3b205ec26b01c2 0x23fc3b28805094e 0x9401880070dca 0x3fc16880c9019a)))) (q (q (q (w 0x2f407583a305de 0xaa414a8071025e 0x3b6070826b04c6 0x11da07fc36d0789) (w 0xbfc234877b0886 0x124444d82f105f6 0x27c16881b902ce 0x1bc41de82ef0206)) (q (w 0x98c0d1813d01da 0x1c42b988c9025e 0x2f413587e101c2 0x3841d183a6813f) (w 0x27e07b809f027a 0xd2049c26b0125 0x3dc41980850442 0xd40d9408584d6))) (q (q (w 0xd612e82210102 0x21604f838d0109 0x1b5205ec4e10605 0x13cc00a40e191de) (w 0x12b40d440ed8a0a 0x19e03383e48207 0x2052097c13307c9 0x1040e741338806)) (q (w 0x4f612683328083 0x2134419809f0069 0x6a61d1826b00a2 0xe8c01a40498092) (w 0x166c1b380fc806b 0xa5415f87090367 0x19c401182bd0e0a 0x6ee38081450dea))))) (q (q (q (q (w 0xdac2db8377096d 0xbcc1bc81bb06a6 0xbac35181150526 0x1b6438380490dfa) (w 0x146c19f81248377 0x16a42e0851f10ee 0x162c14d857703a2 0x116c01686f30e12)) (q (w 0x1bd433881bb0d7e 0x1b6438380490dfa 0xd9417980c2824b 0x34419a832f0312) (w 0x1bf409282690526 0x30402040c38092 0xe6c1d582d503ee 0xcd419781750732))) (q (q (w 0x10617981c104d2 0x8c464804f0e09 0x31412c81fd035a 0x704380804101a6) (w 0x9a4061845b05e6 0x1a8c37a8707024a 0x10602486fd05d6 0x306351812111dd)) (q (w 0x7f2061c2951081 0x1a8c06280d30182 0x48610482148183 0xc143e482d501f1) (w 0xcbc0ba802712c2 0x6fc13480c1066a 0x11342538266804f 0x104c47584b70e0a)))) (q (q (q (w 0x2c1728823073a 0x1b641be80c504b6 0x2e60c880b88017 0xd7405788c10e11) (w 0x1bcc47587050006 0x191c06982871046 0xa4435f81450056 0x3061da839e8007)) (q (w 0x30207cc2050301 0x3e43e482d506ba 0x5d412c88eb0e0a 0x5ac0b380b90e02) (w 0x1afc0a2800b0006 0x1a8c01386d90522 0xedc33d40038dfa 0x15d41a681f30222))) (q (q (w 0xebc1ae83d106f2 0x3060b788368173 0xed406081170ae9 0x34c0fe80b906f2) (w 0xc12d8287015a 0xa4435f81450016 0xe37e80270d46 0xde41da825707d5)) (q (w 0x1bf417580410006 0xbcc1a140038092 0x148c22185248017 0xcc4388402788ba) (w 0x160426680bc8083 0x92024c31b0b5a 0x9bc09540b98002 0x26400240bd819a))))))) (q (q (q (q (q (q (w 0x3e6066839e8183 0xfba088c2f306a5 0x124c25a411786ce 0x81c15b412589aa) (w 0x129c441412b85ca 0x59e1b6811106d6 0x25520a6c14f0299 0x138c3c8414f8426)) (q (w 0x5be2c0830282d7 0xcc43cf82f70775 0x6061ae83430706 0x3ee1b682c701f5) (w 0xeea0c8c1510009 0x21a20ddc36d06ce 0x192a0e0c87707ce 0xba0e4c91506c6))) (q (q (w 0x1aca017c1c906ea 0x5416741c98002 0xa0e7c017001a 0x904001418f831e) (w 0x7661bd878c83af 0x16ba0c8c36d0321 0x13f400141db8af2 0x44e08986a083d3)) (q (w 0x1a20f8c28f0005 0xa0ecc50503b2 0xbcc0994037806e 0x13fc22e806905aa) (w 0xd6400884c709de 0x4ce24484430066 0x4cc35b88cd0d09 0x7c411186848267)))) (q (q (q (w 0x4cc179813c83e7 0x13bc27f806906f6 0x7cc35b83590022 0x23e2034c03306ba) (w 0xbcc019413386b2 0x1acc27981d8827b 0x4f4019835d00d2 0x1ce44338112827b)) (q (w 0x1a94001858b0536 0x1adc09e8287051e 0xd7403486b30266 0x1a601983d10066) (w 0x1d60da887100e9 0x15fc2d583e70571 0x1ae401987d30d66 0xce019837900d2))) (q (q (w 0x7d418186530c3d 0x19943538141028e 0x16ac1f68135067e 0x1a435c857f0aee) (w 0x4f614180028227 0xcc089861d0579 0x147c14e81c68227 0xc442e141c78afe)) (q (w 0xa2435241d98aee 0x44c34f81d90536 0x15fc33286a7038e 0x1a435c80330006) (w 0x67c10388388067 0x44e0ce800280d3 0x67603b820504f5 0xa058c3670161))))) (q (q (q (q (w 0xdd421841d983c2 0xea406041e1875a 0x782060c38301fa 0x151c2e541e1822e) (w 0x10c41c3858f06b2 0xc8a0f9c4ff09de 0x10c41c381f306b2 0x78405784ff09de)) (q (w 0x7ce01986ba83c3 0xcc40f941e183c2 0xa3c3c4800283e7 0xa540f086b703eb) (w 0xcc10b86bb01fa 0xde407d40fd83e6 0x33c00140fb86ba 0xeb41c381ba819f))) (q (q (w 0xdb4253855a8377 0x484407832883c3 0x1bc10f80570412 0x3240aa815680df) (w 0xe0c1df412184de 0x43b2415785e6 0x69443c879083e7 0x34408388fb0e36)) (q (w 0x1adc0008765050a 0x1c6a083c1150242 0x48608386d31182 0xde40d286e30031) (w 0x14341a3800a8407 0xde42ba84bb0406 0x1e14454858f0fb6 0x41c149812106ba)))) (q (q (q (w 0x80e17983a68243 0xcd400c80c310ad 0x78c35b81210326 0x1ada061c1070da6) (w 0x1d94000812180a2 0xa1c061c2690186 0x40fc876483c7 0x7e400c81a483f3)) (q (w 0x253a00cc0010eca 0x117408585ad0676 0xc13b88790306 0x1b4c39b80010506) (w 0x78c3c180c3020e 0x643bb844300f2 0xf0c03740198242 0xaac171406f8032))) (q (q (w 0x1d94018878500f3 0x30c137801900de 0x15fc43c85a880df 0x9fc3c280030156) (w 0x9a417180790506 0x6406180010eca 0x78c3c1806f0d6e 0x20cc04f80348033)) (q (w 0x1adc00c826b01ee 0xa34001403583e6 0x30e0c9800280df 0xa083c18d0005) (w 0x141c001410b8402 0x63628080028243 0xa0c9c5030005 0x7ac14941a589e2)))))) (q (q (q (q (q (w 0x7ce284800283c7 0xa0fcc1eb0a1d 0x7fc001420189ea 0x7ee0fd800283ff) (w 0xa102c3250005 0x7ac0ef4187830e 0x5b60b6800283bf 0xa0bbc1eb02ed)) (q (w 0x7ac02f41a18342 0x7560ea800280bf 0xaa001c2e10005 0x7f433f402b820e) (w 0x1d82083c015001a 0x5d419a41c98392 0xde412683e1044a 0x41e00b810683d7))) (q (q (w 0x1d9a104c0190dd9 0x2da109c6b90002 0xd9407a40b786d2 0xfd445f421586ae) (w 0x12639f869b0092 0x1c7a10bc35106ad 0x160402488df027a 0x246c26682170ef6)) (q (w 0x85436b82c30456 0x1e1a024c0870de2 0x1bc4430804903e2 0x3543b44049810e) (w 0x33a06ac001028a 0x3d436b40cf831e 0x40a280d50ed2 0x6a434f40498092)))) (q (q (q (w 0xda400140d58002 0x1664325838f0326 0x1dc0e682c10ba2 0x149448f40f586ce) (w 0x184432d814b00ca 0xb0c12282a30246 0x12c04484450576 0x1b5a032c4dd046a)) (q (w 0x1b5409e80790af6 0x38c3674079850e 0x35436584850926 0x1e603c81e28113) (w 0x1e40ff81b50479 0x65c10581530b46 0x1b5404a80aa81c7 0x2ae06a86cb01c6))) (q (q (w 0x38411a882905c5 0x38c2d1807881c7 0x4f43c886c080f3 0x1b3c07184d500f2) (w 0x75436940798156 0x66c1d082f48157 0x4e410e807d032a 0xb8c0da82e90086)) (q (w 0x1b4c10781e30b46 0x35436580790156 0x1e403a86d28087 0x12641a240438086) (w 0x19a03ac739045e 0x7941ca839107b6 0xe4234835504b6 0x71436781750076))))) (q (q (q (q (w 0xe606a86cb00c2 0x192c331859f0165 0x4ac20e806909da 0xe424b86cf0076) (w 0x68c0dc80750da6 0x1b5439c829504c2 0x1b2c3618669050e 0x21b201cc22f01aa)) (q (w 0x68c0dc81c5044a 0x1b5c14a858f04c2 0x1d447b87390daa 0x1b2c36186690932) (w 0xe4360822f01aa 0x34c0fe81c280cf 0x1ca03cc0cd018a 0x71424b86cf0fb2))) (q (q (w 0x1e412d81e302ea 0x35436581a30372 0x19c3698039045e 0xa5413080430d7a) (w 0xe602186bd0e72 0xacc19383710005 0x131c03b80f506ce 0x1b0c0e886d70f22)) (q (w 0x96c1c9833280cf 0x44c23583790372 0xa5436782610076 0x19c36988ff1056) (w 0x1e442d584c707ce 0x38409e86c10b0a 0x1b2c02186bd0072 0xb6c013403981aa)))) (q (q (q (w 0x149436783130962 0x58c01f833900b2 0x17f430c865b0c82 0xc540be806d0396) (w 0xa64135869f1236 0x23ac15d88db0536 0x126406a86cb0cd2 0x1b0401c80278472)) (q (w 0x1af201fc6d3027a 0xe401f804384d2 0x9e0138042807f 0xaec35e80890689) (w 0x354361866900ea 0xa1c36a4043846a 0xfc01386c10086 0x1b2a013c0390da6))) (q (q (w 0x9e01380d50632 0x192a008c3310021 0x4402084f30222 0x4604a80d50d96) (w 0xde443486e300f1 0xfe14386c08073 0x1b4c00886d7119a 0x35404a83cf0266)) (q (w 0x97c01c4011804e 0x222414d86c105e6 0x21dc18e83e70792 0x1b2c01385790d86) (w 0xe600886d501aa 0x11ac1ce819f00d5 0xbb432584c707ce 0x16642cb85a90b56)))))))) (q (q (q (q (q (q (q (w 0x1b2c2b785710afa 0x8d402e404181aa 0x3040b34043891a 0x1041b382f306da) (w 0xe406a86cb0dae 0x1b0c33480430da6 0x4436a802701aa 0xf9c2b981368023)) (q (w 0x1b0407085850b56 0x4406a86cb027a 0x3843c884c70f82 0x1b2c089813d0d82) (w 0x1e201cc01101aa 0xe406a86cb089e 0xc241e480a68083 0x17609a857f0b82))) (q (q (w 0x1b2c02081130f81 0x1b8a020c01101aa 0x1e43c886c10b3e 0x192c1bd84c70072) (w 0x35436581f30402 0x4402081210daa 0x76c17881988023 0x3540ab86ca8073)) (q (w 0x144401c404186ce 0x225c32583690aae 0xaf41618295044e 0x1b5c1b38041027e) (w 0xb241e483c711a2 0x13842d586d307ce 0x1e442c284c709aa 0x1b5409e85810d82)))) (q (q (q (w 0x35436586c311de 0x4436780270af2 0x1f6c277808c8073 0x138c05786d48083) (w 0xe400886cf098e 0x1062ea804080cf 0x19c02085a90da9 0x1061e683c707ce)) (q (w 0x35436186690085 0x602035c0270072 0x354365806d85e6 0x104369806b0daa) (w 0x136403386d28083 0x19e01c80110d9e 0x18c4324853507f5 0x3c19d82db0232))) (q (q (w 0x122406a86c308ba 0x4436780270886 0x1b436a400f8072 0x104033800e80d7) (w 0x22c035400f87ce 0x4436780d50d96 0xfa007c00f0072 0x1f4c36a82bd0536)) (q (w 0x1b3c00786d70072 0x62c365403f8022 0x1b4c1ac80d5079e 0x1b5401384890a2a) (w 0x3c36b80390fa6 0xfc09f80110d9e 0x111c0ae81aa801f 0x5fc00e8211014a))))) (q (q (q (q (w 0x22c429e801189b2 0x8c426c817f092e 0x9e0438084803b 0x1e4400782850e3d) (w 0x7c43c384d50042 0x1243c280870de2 0x1e1400e80270d76 0x1bc401386bb0092)) (q (w 0xdaa00ec77b010e 0x74000876906ba 0x1ba00ec0270d76 0x1243c2800100ea) (w 0x1e1c39f869b0d76 0x3c04386f1003a 0x843c2401d804e 0x7404286bb0092))) (q (q (w 0x3a00ec0870de2 0x554007402786ca 0xfe04e801c8073 0x10600081a90d41) (w 0x3a024c23f001d 0xb602086e5005a 0x34401681c10039 0xa4437780410dca)) (q (w 0xf9c3e7402d801e 0x19e02086e510d2 0x1ae1728111019d 0x98404181b708e1) (w 0xa6414b830d04c6 0x8c15e82c3052a 0x1a840a2806b0dd2 0x19c066825700f2)))) (q (q (q (w 0x104372866d0dba 0xb408a85a303c6 0xa6c15e407384e2 0x1a840a28181003a) (w 0x1d61ae802d0236 0x1b941d780730dde 0x7c03340738082 0x80c35080d7028a)) (q (w 0x1b941bc80f70706 0x1bbc01680730082 0x7e14d801d052a 0xd8413582cb10f9) (w 0xaf4350813f019a 0x1b940f1801f10ae 0x9c401681150082 0x10417986e4803f))) (q (q (w 0x104372801f00ea 0xc5c2738134803f 0x19c0d9801c80cf 0x13341048233052a) (w 0x215c0ef82c30a6a 0x19b436e86a1028a 0xa1c377813d005a 0x1b94175801f0db6)) (q (w 0x344007401f8082 0xd640368006805b 0x41d180fc8083 0x163c05840418082) (w 0x45c0dd85b480cf 0x1b627f84f90082 0x41c46782cf0205 0x6ec00b800d002a)))))) (q (q (q (q (q (w 0x131c0208029022e 0x19c036818d09fe 0x19e02081ba8053 0xb3c16880410749) (w 0x19c0068017002a 0x1b92020c383022e 0xdd405740678002 0x1a014c0290082)) (q (w 0xd64014801d0172 0x10417980fa8083 0xc4003404186b2 0xa400e828b06ba) (w 0xc8a014c04106b2 0xddc4124041876e 0x1ce1f3887680db 0x1e0a03ac0dd0cc1))) (q (q (w 0x412031c0630a32 0x14e1d1805302b2 0x1b203ec3830039 0x20440e780d90ae6) (w 0xb941b684a7124e 0x72036c11105e6 0x116402e408386ce 0xa6c2bb8727004a)) (q (w 0x16f42d185dd0a6e 0x1c389858b0b56 0x50c18682ba804b 0x1a0c15e81c70292) (w 0x14dc389829b0e4e 0x1c2de85a30bba 0x940758127004a 0xa6c2c585ab07ce)))) (q (q (q (w 0xa6c0fa40258e26 0x19743b38007100a 0x11c41d3405d8ece 0x8341c483a906fe) (w 0x13c0c2807b00e2 0x177425480e7032e 0x1742d185bd000e 0x17409e802480e3)) (q (w 0x3c1428712804b 0xcfc012830711ee 0x1b940e385a90b56 0x15fc393868300e2) (w 0x9402e816100ba 0x1760038083004b 0xf72038c2ab0039 0x1ee02e80ef027a))) (q (q (w 0x9400e8331000d 0x1ee03d8767010b 0x682043c0510d5d 0x22c400840899192) (w 0x124c01282dd02fe 0x4603d876109b2 0x9400e805f010d 0x1ec00886e5010a)) (q (w 0x4402e80348023 0x1c4c4a182548023 0x1d9c2cb8599041a 0x742cd8011012a) (w 0x67400e405d804a 0x8b40dc867280bf 0x1a402e85750702 0x3a008c0110076))))) (q (q (q (q (w 0x10c037405d850a 0x4401a86830e4e 0x112419e804680d3 0x1a400784cd034e) (w 0x1a0c2d484cb09b6 0x1c4c2c280350e4e 0x1c1b383310ece 0x4f2023c025003a)) (q (w 0xcc401a87670086 0x1c9c341800706ce 0x11c0088025003a 0x96156801c8023) (w 0x72023c5771115 0xeac08340698662 0x3a41cb83a680f7 0x21e1c3801c810b))) (q (q (w 0x3a045c377020d 0xd8407c408d829a 0xc60188010813b 0x25a052c0b90021) (w 0x129c0c2409781a6 0x18e22c8062814f 0x39a022c20f0089 0x9a40d740ab8952)) (q (w 0x2c61d18190815f 0x7205cc3b50f45 0x165c00e40c18b36 0x33e2cc801c818b) (w 0x7203bc0770039 0x14bc00e40d18a52 0x356159801c81a7 0x7206cc2b10039)))) (q (q (q (w 0x174400e40e1871e 0x39e2e6801c81c7 0x72074c5cf0039 0x174c00e40ef8b96) (w 0x326064800e803b 0x3a07ac291001d 0xecc00740c7818e 0x3e037800e81f3)) (q (w 0x78a037c11502b5 0x69400140fb822a 0x13406381048007 0x31e06c8128809b) (w 0x4ba05cc07d0171 0x73c03f41038276 0x1fe2b780cf018a 0x5e437180130655))) (q (q (w 0xf641eb8177007e 0x3142da40138052 0x1f4077403f819e 0x65c0fc80c281df) (w 0xeac2d68212820b 0xd2426383e7020e 0x16b208ac0290972 0xf54058411787ce)) (q (w 0x2940698117040a 0x7a408a8545098e 0x334085887c8163 0x2ea058c1150162) (w 0x152425c8029020a 0x4c1c280308177 0x2c405d85450836 0x4e1c283490052))))))) (q (q (q (w 0x4c07c85ad005d 0x4e25c84c707ce 0x5c00a82d10735 0xd8406682ed001a) (w 0x151400980070756 0xa41a480b103f2 0x1b40fc40078972 0x12e401483490162)) (q (w 0xf9c26385ac801b 0xa4003800d0426 0x1c1358114800f 0x3603e85c8800f) (w 0x1f41d283a3020d 0x15c406780c5039e 0x1c041834901de 0x4e0008010800f))) (q (q (w 0xeac01840158066 0xf9c44a4017800e 0x542017c007098e 0x15c13780bd008a) (w 0x7142238320808b 0xb0c0a38141125a 0x125c0bf822f1162 0x11424488548163)) (q (w 0xdb402b830b05aa 0x2c437784ad05e6 0x18c3bc80a5004e 0x1c00b82050a6e) (w 0x1160178029098e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,696345),(1,77380144857965713075453996),(2,1153043564894748832),(3,132507057758334),(4,125908242702482),(5,14765695172),(6,14295810174),(7,360476),(8,1736788),(9,1736729),(10,14228324479),(11,132507057758427),(12,16107511920),(13,508962288867581993),(14,1126030763626053758),(15,1376296),(16,62125158670361),(17,563012082606817309),(18,105015910989950),(19,14832803868),(20,2072817),(21,108312969494572),(22,14295408668),(23,132507057758333),(24,1736831),(25,10201587736),(26,16107864176),(27,129207985799212),(28,10805780508),(29,15369789542),(31,1130528864486801508),(32,140752254099664),(33,37783101291034765605314566),(34,132507057758361),(35,8523595835),(36,1253404),(37,8389353557),(38,7969822190145161437212),(39,132502493888670),(40,1384601),(41,101165338624145),(44,15369674854),(45,68725181620269),(46,1531932),(47,132506318782566),(48,563007134804320297),(49,1067479020398936176),(50,2555893129225849741232644607410200),(51,116559507161113),(52,17249050750),(53,125908376903724),(54,16175112405),(55,725166411626971165),(56,12819325054),(57,14832099453),(58,8412444964873963602020),(59,132507191197798),(60,14295515285),(61,1053963823135424664),(62,1826942),(63,9261337509270549151846),(64,11678236816),(65,17248952446),(66,14497235103),(67,14967070846),(68,828759649557987372),(69,1053963823471042712),(70,11678261276),(71,18777536198221790867422301268239122438),(73,118757524684948),(74,16980599013),(75,14295572613),(76,12819243169),(77,1153043565163249809),(78,120960574849177),(79,11275591833),(81,68726255485005),(82,15302557823),(83,132506520756388),(85,132506923606185),(87,127554691555464),(89,137454121869459),(91,9445818460808205148336),(92,14295416958),(94,117109331067033),(95,990910679572750483),(96,16845856894),(97,11342749740),(98,16846250110),(99,101166815142014),(100,10268876828),(103,16846119038),(104,132507192090750),(106,12819095678),(108,12819226750),(109,138550881255464),(111,9445818454210262966432),(112,14966579326),(113,1153052361390276734),(115,1153058959533785214),(116,1153058958460043390),(118,1139541013222342803),(119,140754267521150),(121,64079931349030277865226281),(122,2072604),(123,1556633),(124,14832853020),(125,138550947717149),(126,16979787800),(127,1085489570752692384),(128,972894628843036818),(129,9224362949183414722711),(131,128657491853464),(132,38083487868848175575072774),(134,11732696719070832345105),(135,1783450743219552262),(136,15369724117),(137,15369281580),(141,14765695129),(146,68727060865092),(150,12818161705),(158,1531948),(167,4353900032388126728239),(175,2576175536713844248272800927948806),(178,1022435876964696212),(180,139102516355219),(181,68726255214637),(182,6789163017082942586924),(183,2535551291548029593500162503868422),(184,125359560679527),(185,1017906985281282150),(195,55616823449457014810411052),(197,1153054010523689120),(201,132507057627180),(212,153),(220,11208515686),(222,68726255099945),(228,125358553890916),(235,129757740843052),(236,9445818464105128927276),(238,68727060791341),(240,1153054011597562032),(243,125351036813340),(245,75565722800057441321795685),(246,15369183334),(248,2072620),(249,130307497500716),(251,128657491927237),(253,15906201644),(258,1085497816954929196),(259,15638241382),(260,16107044904),(265,138552693424252),(273,69826572148781),(292,9445818455309774659789),(296,132507124392038),(316,132503030800542),(336,1751958535203815490),(337,1824016129241743426),(339,137454323122278),(358,108312768168068),(361,124805442584708),(371,12752068710),(373,1745049),(377,1777877),(385,262470491963644309505084358662),(391,137449826304132),(396,16174981222),(397,2751701009),(399,11342233663),(409,990910679573217442),(410,11342741652),(411,8892159401528294408350),(414,3959676957),(423,14899912806),(429,1253524),(430,16980353237),(432,14564368537),(438,1974481),(439,1712273),(443,14832804045),(465,1777817),(468,217),(469,14832853205),(477,1153043565163249872),(479,1153043565163249824),(480,1153043565163184288),(482,999920078052524192),(488,16980598997),(500,1153054010657964248),(526,132506520928461),(568,11678179472),(579,572019281996062765),(614,8389353501),(666,8389484589),(701,69827377897517),(704,8389484645),(730,1053967671761666148),(755,14647012050793696116740),(832,1134996176338190460),(924,4161118249),(974,68727664713757),(978,3221463065),(979,24741763325977),(997,101166412488854),(999,8389361723),(1001,69827377799213),(1006,69827377897573),(1033,572025879736934462),(1045,68727664943205),(1056,104465954054307),(1063,7583670304),(1067,4160987161),(1072,3020234784),(1076,14765695124),(1085,563000536862466116),(1086,11007107220),(1094,534854480019477860843445330018),(1103,12752191647),(1106,12752191635),(1112,59380540940324),(1114,572019281995743291),(1120,69822948024345),(1124,12349391007),(1126,69826572509243),(1133,3959808041),(1138,68727060865116),(1144,1157550457016418404),(1147,69822948155433),(1159,62125427105817),(1177,68725181472797),(1179,8560118009301034107043),(1188,101166076862611),(1195,761199056936648728),(1199,14899937427),(1201,83566776385560),(1203,8321974316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x47408f80a10bcd 0xa7c11981ef021e 0xb0c0bd8183053a 0x51418c88b1057a) (w 0x29401380450066 0x1cec03182050ef2 0x1c00b802f0d2e 0xf9c0148537098e)) (q (w 0x51405e86b8800f 0x9c4344017827e 0x5c022c02d005f 0x3fa02bc31f057a) (w 0x1e0c09f82f3004e 0x11c45a82bd083e 0x15c02e871d0536 0x18e0c48936808f))) (q (q (w 0x12b403188a50d01 0x25c09e84870f06 0xa6c11380db0e3a 0x5c15e82c3052a) (w 0x2940df8057008e 0x4f438e40178ef2 0x23044308966808f 0x29435c8045028a)) (q (w 0x29417580170dde 0x1c5c00d871a802f 0xe14143801f11ee 0x5c05281f10052) (w 0x121c26c81ea80af 0x6424983d103e2 0x88c38b40638052 0xa400c828703e2)))) (q (q (q (w 0x5c02b80a500c6 0x15e03e80e8802f 0x18e064802d0391 0x42050c1f10ef1) (w 0x4f438b81e71266 0x2ee17580b18142 0xfa2050c7cf0141 0x23043bb807d11e2)) (q (w 0x1ba405083e70042 0x2ec35980b105e6 0x28409e87168143 0x35c07840a1801e) (w 0x2240e9803d04ca 0x1e435981ad028a 0x9a419a80ad019a 0x3c05080c30162))) (q (q (w 0x24c0268074807b 0xe601c83a304d6 0x202026c0d904c1 0x9ac0298039018e) (w 0x1c5a01cc063013e 0xf4374805d11ee 0x72201cc0510072 0xbe01c8063005e)) (q (w 0x1de201cc07104c5 0x3ba029c35d00e6 0x15d402184bd11e2 0x1a2c1bc807d069e) (w 0x14c01f83850e5e 0x16d41ae8779007a 0x46c01fc3ab06ee 0x14c3d386b280a7))))) (q (q (q (q (w 0xbe01e802f0dd2 0x1ddc029c085009d 0x62401e80170af6 0xfc1bc82f30666) (w 0xbec0574063805e 0x34005807905f2 0xbc031803f10d2 0x36065835a8017)) (q (w 0x14407b812d0dd1 0x2e00581c9007a 0xf02017c0e50171 0x1c4130403d81c2) (w 0x31406880ee807f 0x1d607e86b880c7 0x20600080450021 0x2c00781bd00ea))) (q (q (w 0x11403340898352 0x2260d480890d42 0xe00181d9020d 0x40c1df809b00dd) (w 0x18c08380cf0756 0x2e41bc82f30492 0x64c1a5406380fa 0xc068810703ee)) (q (w 0x4c403780870122 0x2392001c18b06da 0x246000807507e6 0xa54074857d0f39) (w 0xea4002813f057a 0x1d41b6808300fa 0x2c04480910d6e 0x24e00880010352)))) (q (q (q (w 0xc0a04dc3f50145 0x24a04fc70b0cea 0x22c001402f805e 0x1ec1dd4003810e) (w 0xbcc1b680030492 0x33c06281068007 0x1a942c2882a80f7 0x21c00d813c810f)) (q (w 0x6e00583850042 0xcf446d84cd02dd 0x4f404d86a50636 0x21e00586a70cca) (w 0xa6426784cd0605 0x161404d82bd0b52 0x1e9411582370117 0x1cdc349813d0e36))) (q (q (w 0x1ba04dc1450016 0xbcc1bb80df03b2 0x39c071807b01c2 0x1be01780930112) (w 0xa5403780d10005 0x21c0a2809b057a 0x24c01780890036 0xe005849700c2)) (q (w 0x22c030c13d0e35 0x1cdc161822b046e 0x1adc0a288610d26 0x2c00d80030106) (w 0xe049802f0112 0x7c401080630f05 0xc03a80930112 0x843c1401b805e)))))) (q (q (q (q (q (w 0x22400d80690106 0x6e017800300ea 0xc00d87a700e9 0xe00f8089005e) (w 0x7200dc1b10099 0xdbc29d8511004a 0x7603e80c106be 0xa010c0d5113d)) (q (w 0x244007402580a2 0xbe01280110016 0x9a4010801b066d 0xc01780190186) (w 0x1361f981dc805f 0x1d402e816b0d49 0x13c00c804d0002 0x9a44af802112ae))) (q (q (w 0x9403a807d0752 0x4001800b005e 0x1540c340218022 0x6b43e588c908e2) (w 0x9a419a801b00f2 0xb41cc402f8186 0x12244464027804e 0xb9c420844100f2)) (q (w 0x3ec06080710aea 0x9a41bc82f3004e 0x9435c802f09c6 0x9601080030016) (w 0x8e09282c50045 0x18a013c0450041 0x8c00c802d8106 0x84001802701d6)))) (q (q (q (w 0x5b2011c0250016 0x214238807900aa 0x30c19a80b905e6 0xa0200dc01b06f2) (w 0x21040b882d30152 0x1c401c857505ce 0x11400d80fb0182 0x8c06d809706f2)) (q (w 0x6e0108003037e 0x8e0b483610201 0x7c4011890f01f9 0x6c014801901ea) (w 0x2a001c0030042 0xa00dc0030fa6 0x6e00d8017802e 0x6c1bc80c300a5))) (q (q (w 0x8600f820905e6 0x8400587dd002d 0xac43e40218006 0x8e066809d017e) (w 0x57a012c01b001d 0x230442b870b0cea 0x2c00d813d0b02 0x8400b80030066)) (q (w 0x1cc00d80228017 0xbcc00180170016 0xe00180a5004a 0x12ac001400b80b2) (w 0x6e1728002802f 0xa010c1970005 0x11b400140238952 0x9e2338002804b))))) (q (q (q (q (w 0xa014c1f30005 0x13b4001402b88d2 0x1362358002805f 0xa027c41d0005) (w 0x119400140098012 0x14e103800280a3 0xa01dc03b0005 0x2ac001405583ae)) (q (w 0x1760f6800280b3 0xa031c1110005 0x3b40014069812a 0xde01b800280df) (w 0xa038c1e10005 0x1ac00140738226 0x1ee05b800280d7 0xa036c06d0005))) (q (q (w 0xa9c0014085814e 0x41c014804c8007 0x8c00c402983ee 0x13601d805e8047) (w 0x17e03480b300dd 0x1be26384dd00a9 0x52033c0670d41 0x2c01840878016)) (q (w 0x1a94032813c8063 0x435385a90b0a 0x13401a801100de 0x12400580310426) (w 0xfcc03785ac8003 0x13401a800b0022 0x84c00080870016 0x5cc16640498016)))) (q (q (q (w 0x1544a4802b03f6 0x34135803b00e6 0xe407d404d80a6 0xc3a01cc26b01ba) (w 0x1dc027825100fe 0xd2027c0530076 0x13401c804f03ba 0x441f98031001a)) (q (w 0xfc07d40358016 0x9ac01c86810372 0xc401a804d001a 0x3d4000c0010092) (w 0xac02f8008801b 0x2d41c5400980a2 0x2c00880fd0762 0x3400482d500ba))) (q (q (w 0xc1b9803b00a6 0x92000c00100d2 0x15240134003898e 0x15c071856f0a9a) (w 0x1b400a400980fa 0x3604080328017 0x136c266813d013d 0xa7c2d4823b0996)) (q (w 0x204c161829b053a 0x11a00ac0010afe 0x5400081f1119a 0xcc0a2800b0032) (w 0xa6c0304015801a 0x8e400f4019857a 0x51400c80150586 0x56005800d0066))))))) (q (q (q (q (w 0x51442788610411 0xcc005800d002a 0x9e4046803c8017 0x41a006c0830486) (w 0x156c03d802f0082 0x2c041836d001a 0x21407c8106801b 0x594014400d801a)) (q (w 0xbcc035803700f2 0x56039801b00c6 0x158c2c2814f0211 0xb410440198002) (w 0x514430800b109e 0x1ada00dc045002a 0xe1400a804300da 0x6c03a86650d4e))) (q (q (w 0x24cc4b140158002 0x3c00980110037 0x164006401f802a 0x23a006c0170042) (w 0x137442782bb0246 0x5e000848d046a 0x199400b800d0d6d 0x3600f80150026)) (q (w 0x16b401182d50005 0x341f981dd10f6 0x7c00a80110042 0x9c42c280f28007) (w 0x2c086814a801b 0xa8c31482a10c1e 0x16c353804b0a6a 0x3439c81230022)))) (q (q (q (w 0x1a8400f8861027e 0x3600a80130006 0x343ce831b0031 0x124443087390246) (w 0x2c00f80030d42 0x4c33280110af2 0x4c03a8001002a 0x6c0074003802a)) (q (w 0x5400980750022 0xf1400e86a4801b 0x16a409f83e70b0a 0x8d426e82c30b5a) (w 0x2c03e83af091a 0x54009800300ea 0x22000c001001a 0x1c403380990042))) (q (w 0xeec09f800710c2 0x1adc041836d000a 0xebc03e800d0002 0x2c00a80130006) (w 0x352 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h48 h58 h60 h64 h90 h91 h94 h100 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z1120 94),Z2359,Z3388⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1499 u89 89),(R Z2645 u123 123),Z3920⟩,⟨Z596,(R u100 Z1858 100),Z2794,Z4011⟩,⟨Z880,(R u121 (R u107 Z2106 107) 121),(R u57 Z3110 57),Z4161⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1172 71),(R (R Z2404 u43 43) u48 48),Z3525⟩,⟨(R u1 Z392 1),Z1568,(R u100 Z2679 100),Z3940⟩,⟨(R u7 Z707 7),(R u101 Z1890 101),Z2829,Z4082⟩,⟨Z913,(R u107 Z2205 107),Z3155,Z913⟩⟩,⟨⟨Z158,Z1212,Z2488,Z3689⟩,⟨(R u90 Z472 90),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u101 Z2742 101),Z3964⟩,⟨(R u32 Z761 32),(R u37 Z1915 37),(R (R Z2884 u64 64) u184 184),Z4102⟩,⟨Z976,Z2262,(R (R Z3233 u64 64) u191 191),Z976⟩⟩,⟨⟨Z285,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨(R u91 Z525 91),(R u100 Z1750 100),Z2770,Z3988⟩,⟨(R u1 Z814 1),(R (R Z2033 u36 36) u48 48),(R u57 Z2922 57),Z4134⟩,⟨(R Z1046 u5 5),(R u101 Z2320 101),Z3318,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1139 7),Z2367,Z3443⟩,⟨(R u7 Z340 7),(R u94 Z1534 94),(R u60 Z2649 60),(R Z3926 u48 48)⟩,⟨Z618,(R u100 Z1869 100),Z2798,Z4016⟩,⟨(R u90 Z892 90),(R (R Z2140 u58 58) u170 170),(R u57 Z3117 57),(R u90 Z892 90)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1184 32),(R u107 Z2414 107),Z3611⟩,⟨(R u65 Z424 65),(R u91 Z1591 91),Z2686,Z3947⟩,⟨(R u7 Z719 7),(R u101 Z1896 101),Z2834,Z4086⟩,⟨Z924,(R (R u107 Z2220 107) u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u100 Z180 100),Z1224,(R u57 Z2503 57),Z3745⟩,⟨(R u90 Z478 90),(R u37 (R u1 Z1677 1) 37),Z2754,Z3970⟩,⟨(R u32 Z775 32),(R u101 Z1939 101),Z2889,(R Z4119 u48 48)⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z2278 37),Z3247,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z315 7),(R u91 (R u90 Z1422 90) 91),(R Z2591 u122 122),Z3897⟩,⟨(R u107 (R u91 Z538 91) 107),(R u100 Z1754 100),Z2776,Z3993⟩,⟨(R u65 Z843 65),Z2051,(R u57 Z2927 57),Z4139⟩,⟨(R Z1073 u69 69),Z2335,Z3324,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1148 7),Z2371,Z3472⟩,⟨(R u71 Z362 71),(R u94 (R u90 Z1545 90) 94),(R u60 Z2656 60),Z3930⟩,⟨(R Z646 u69 69),(R u37 Z1875 37),Z2806,Z4055⟩,⟨(R u90 Z899 90),Z2152,(R u121 Z3136 121),(R u90 Z899 90)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1195,(R u107 Z2427 107),Z3635⟩,⟨Z444,(R u91 Z1597 91),(R u37 Z2703 37),(R Z3953 u48 48)⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),Z2843,Z4092⟩,⟨(R u91 Z948 91),(R u60 Z2239 60),(R u94 Z3193 94),(R u91 Z948 91)⟩⟩,⟨⟨Z184,(R u57 Z1253 57),(R u121 Z2525 121),Z3756⟩,⟨(R u90 Z485 90),(R u101 (R u65 Z1703 65) 101),Z2760,Z3975⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),Z2906,Z4123⟩,⟨Z1005,(R u37 Z2291 37),(R Z3262 u123 123),Z1005⟩⟩,⟨⟨(R u71 Z320 71),Z1447,Z2607,Z3901⟩,⟨(R (R Z567 u28 28) u140 140),Z1765,Z2783,Z3998⟩,⟨(R u65 Z856 65),Z2057,(R u121 Z2940 121),(R Z4151 u48 48)⟩,⟨Z1092,Z2347,Z3353,Z1092⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1165 71),Z2378,Z3501⟩,⟨(R u71 Z368 71),(R u32 Z1556 32),(R u60 Z2665 60),Z3936⟩,⟨(R (R Z673 u30 30) u142 142),(R u37 Z1882 37),Z2815,Z4060⟩,⟨Z906,(R Z2166 u122 122),(R u121 Z3143 121),Z906⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1200 32),Z2484,Z3665⟩,⟨(R Z465 u26 26),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),(R u101 Z2729 101),Z3958⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z2863,Z4096⟩,⟨(R u91 Z958 91),(R u107 (R u100 Z2254 100) 107),(R u94 Z3204 94),(R u91 Z958 91)⟩⟩,⟨⟨Z188,(R u94 (R u90 Z1331 90) 94),Z2541,Z3823⟩,⟨Z494,Z1732,Z2766,Z3980⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z2910,Z4129⟩,⟨Z1021,(R u101 Z2310 101),Z3298,Z1021⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1472 u30 30) u157 157),(R Z2619 u179 179),Z3911⟩,⟨(R (R Z572 u28 28) u140 140),(R u100 Z1847 100),Z2790,Z4006⟩,⟨Z868,(R u121 (R u107 Z2093 107) 121),(R u60 (R u57 Z3001 57) 60),Z4156⟩,⟨(R u94 Z1104 94),(R Z2353 u48 48),Z3382,(R u94 Z1104 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1125,Z2361,Z3390⟩,⟨Z334,(R u94 (R u90 Z1531 90) 94),(R Z2646 u123 123),Z3921⟩,⟨Z597,(R u100 Z1865 100),Z2795,Z4012⟩,⟨Z883,(R u121 Z2109 121),(R u57 Z3111 57),Z4163⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1174 71),(R u107 Z2409 107),Z3545⟩,⟨(R u1 Z398 1),Z1569,Z2680,Z3941⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z2830,Z4083⟩,⟨Z917,(R u107 Z2207 107),Z3158,Z917⟩⟩,⟨⟨(R Z163 u36 36),Z1215,(R u57 Z2490 57),Z3690⟩,⟨Z473,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u101 Z2745 101),Z3966⟩,⟨(R u32 Z764 32),(R u101 Z1932 101),(R (R Z2885 u64 64) u184 184),Z4114⟩,⟨(R (R Z991 u28 28) u148 148),(R u100 Z2264 100),(R (R Z3234 u64 64) u191 191),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z286,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨(R u107 Z526 107),(R u100 Z1751 100),Z2771,Z3989⟩,⟨(R u1 Z817 1),(R u100 Z2048 100),(R u57 Z2923 57),Z4135⟩,⟨Z1054,(R u101 Z2322 101),Z3319,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1143 7),Z2368,Z3445⟩,⟨(R u7 Z341 7),(R u94 Z1535 94),Z2651,Z3927⟩,⟨(R Z621 u5 5),(R u100 Z1870 100),Z2799,Z4051⟩,⟨Z894,(R (R Z2141 u58 58) u170 170),(R u57 Z3118 57),Z894⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1187 32),(R u107 Z2415 107),Z3613⟩,⟨(R Z436 u89 89),(R u91 Z1592 91),(R u100 Z2689 100),Z3949⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),Z2837,(R Z4089 u48 48)⟩,⟨(R Z943 u27 27),(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z943 u27 27)⟩⟩,⟨⟨Z181,Z1227,(R u121 Z2516 121),Z3746⟩,⟨(R u90 Z480 90),(R u37 (R u1 Z1678 1) 37),Z2755,Z3971⟩,⟨(R Z780 u48 48),Z1957,Z2891,Z4120⟩,⟨Z997,(R u37 Z2281 37),(R Z3258 u123 123),Z997⟩⟩,⟨⟨(R u7 Z316 7),(R u91 (R u90 Z1423 90) 91),(R Z2592 u122 122),Z3898⟩,⟨Z546,Z1755,Z2777,Z3994⟩,⟨(R u65 Z847 65),Z2053,(R u57 Z2928 57),(R Z4147 u48 48)⟩,⟨Z1076,Z2336,Z3327,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1149 7),Z2372,Z3489⟩,⟨(R u71 Z365 71),(R (R u94 Z1550 94) u96 96),(R u60 Z2658 60),Z3931⟩,⟨(R Z647 u69 69),(R u37 Z1876 37),Z2808,Z4056⟩,⟨(R u90 Z901 90),Z2158,(R u121 Z3137 121),(R u90 Z901 90)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1196 32),Z2432,Z3651⟩,⟨Z451,(R u91 Z1598 91),(R u37 Z2706 37),Z3954⟩,⟨(R u71 Z742 71),Z1905,Z2855,Z4093⟩,⟨Z950,(R u107 Z2250 107),(R u94 Z3194 94),Z950⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1254 57),(R u121 Z2529 121),Z3757⟩,⟨(R u90 Z486 90),(R u101 (R u65 Z1704 65) 101),Z2762,Z3976⟩,⟨Z795,(R u37 (R u7 Z1973 7) 37),Z2907,Z4124⟩,⟨Z1017,(R u37 Z2294 37),(R Z3263 u123 123),Z1017⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1469 u30 30) u157 157),(R Z2615 u179 179),Z3902⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1787 u36 36) u43 43),Z2784,Z4001⟩,⟨(R Z859 u89 89),Z2064,(R u121 Z2942 121),(R Z4152 u48 48)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2348,Z3372,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2380,Z3505⟩,⟨(R u71 Z369 71),(R u32 Z1557 32),Z2674,Z3937⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 Z1885 37),Z2817,Z4061⟩,⟨(R u90 Z907 90),(R Z2167 u122 122),(R u121 Z3144 121),(R u90 Z907 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1202 32),Z2485,Z3666⟩,⟨Z467,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u101 Z2732 101),Z3959⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),(R (R Z2880 u64 64) u184 184),Z4099⟩,⟨(R u91 Z961 91),(R u107 Z2256 107),(R Z3205 u122 122),(R u91 Z961 91)⟩⟩,⟨⟨(R Z269 u5 5),(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2560,Z3824⟩,⟨(R (R Z519 u27 27) u43 43),(R Z1734 u36 36),Z2767,Z3983⟩,⟨(R Z805 u96 96),(R u101 (R u71 Z1999 71) 101),Z2911,Z4130⟩,⟨Z1022,(R u101 Z2313 101),Z3304,Z1022⟩⟩,⟨⟨(R u71 Z330 71),(R Z1473 u157 157),(R Z2641 u123 123),Z3914⟩,⟨Z574,(R u100 Z1848 100),Z2791,Z4007⟩,⟨Z871,(R u121 Z2096 121),(R u57 Z3010 57),Z4157⟩,⟨(R u94 Z1111 94),Z2354,Z3384,(R u94 Z1111 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1132 7),Z2362,Z3415⟩,⟨(R u7 Z335 7),(R u94 (R u90 Z1532 90) 94),Z2647,Z3922⟩,⟨Z598,(R u100 Z1867 100),Z2796,Z4013⟩,⟨(R Z889 u26 26),Z2117,(R u57 Z3112 57),Z4164⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1175 71),Z2411,Z3551⟩,⟨(R Z410 u137 137),(R Z1579 u27 27),(R u100 Z2683 100),Z3944⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z2832,Z4084⟩,⟨Z918,(R (R u107 Z2217 107) u123 123),Z3166,Z918⟩⟩,⟨⟨(R Z164 u36 36),Z1220,(R u57 Z2493 57),Z3691⟩,⟨(R u90 Z476 90),(R u37 (R u1 Z1666 1) 37),Z2748,Z3967⟩,⟨(R u32 Z770 32),(R u101 Z1936 101),Z2887,Z4115⟩,⟨(R (R Z992 u28 28) u148 148),(R u100 Z2267 100),(R (R Z3235 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z305 7),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2588 u122 122),Z3895⟩,⟨(R u107 (R u91 Z529 91) 107),(R u100 Z1752 100),Z2772,Z3990⟩,⟨(R u1 Z823 1),(R u100 Z2049 100),(R u57 Z2924 57),Z4136⟩,⟨(R Z1070 u69 69),Z2325,Z3321,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1145 7),Z2369,Z3446⟩,⟨(R u7 Z342 7),(R u94 (R u90 Z1543 90) 94),(R u60 Z2652 60),Z3928⟩,⟨(R Z625 u5 5),(R u37 Z1873 37),Z2802,Z4052⟩,⟨(R u90 Z895 90),(R (R Z2143 u58 58) u170 170),(R u57 Z3124 57),(R u90 Z895 90)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1191 32),Z2418,Z3632⟩,⟨Z440,Z1594,(R u100 Z2692 100),Z3950⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z2839,(R Z4090 u48 48)⟩,⟨(R u91 Z945 91),(R (R u107 Z2222 107) u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u91 Z945 91)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1229 u96 96),(R u121 Z2519 121),Z3752⟩,⟨(R u90 Z482 90),(R u101 (R u65 Z1692 65) 101),Z2757,(R Z3973 u48 48)⟩,⟨Z785,Z1958,Z2892,Z4121⟩,⟨Z1000,(R u37 Z2284 37),(R Z3259 u123 123),Z1000⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1428 91),(R Z2593 u122 122),Z3899⟩,⟨Z551,Z1758,Z2780,Z3995⟩,⟨(R u65 Z849 65),(R u100 Z2054 100),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4148 u48 48)⟩,⟨Z1083,Z2339,Z3328,Z1083⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1161 71),Z2373,Z3491⟩,⟨(R u71 Z366 71),Z1553,Z2660,Z3932⟩,⟨Z652,(R u37 Z1879 37),Z2811,(R Z4058 u48 48)⟩,⟨(R u90 Z904 90),Z2161,(R u121 Z3138 121),(R u90 Z904 90)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1197 32),Z2482,Z3661⟩,⟨Z453,(R Z1603 u96 96),(R u37 Z2710 37),Z3955⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),Z2858,Z4094⟩,⟨(R u91 Z952 91),(R u107 (R u100 Z2251 100) 107),(R u94 Z3199 94),(R u91 Z952 91)⟩⟩,⟨⟨(R u100 Z186 100),(R u94 (R u90 Z1325 90) 94),(R u121 Z2532 121),Z3816⟩,⟨Z488,Z1712,Z2764,Z3978⟩,⟨Z797,(R u37 (R u7 Z1974 7) 37),Z2908,Z4125⟩,⟨Z1018,(R u101 Z2304 101),Z3292,Z1018⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1470 u30 30) u157 157),(R Z2616 u179 179),Z3907⟩,⟨(R (R Z570 u28 28) u140 140),(R u107 (R u100 Z1799 100) 107),Z2786,Z4003⟩,⟨Z864,(R u57 Z2070 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4153⟩,⟨(R (R Z1098 u30 30) u150 150),Z2349,Z3373,(R (R Z1098 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1169 71),Z2381,Z3506⟩,⟨(R u71 Z370 71),(R u32 Z1562 32),(R u100 Z2676 100),Z3938⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 (R Z1888 u5 5) 37),Z2821,Z4063⟩,⟨(R u90 Z908 90),(R Z2168 u122 122),(R u121 Z3149 121),(R u90 Z908 90)⟩⟩,⟨⟨Z141,Z1205,Z2486,Z3668⟩,⟨(R u90 Z469 90),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u101 Z2738 101),Z3960⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),(R (R Z2881 u64 64) u184 184),Z4100⟩,⟨Z966,(R u107 (R u100 Z2258 100) 107),Z3211,Z966⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1384 91),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R u91 Z522 91),(R Z1735 u36 36),Z2768,Z3985⟩,⟨(R Z807 u96 96),(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),Z4131⟩,⟨Z1028,(R u101 Z2316 101),(R (R Z3312 u96 96) u124 124),Z1028⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1475 94),(R Z2642 u123 123),Z3918⟩,⟨Z593,(R u100 Z1851 100),Z2792,Z4008⟩,⟨Z876,(R u121 Z2100 121),Z3105,Z4158⟩,⟨(R u94 Z1113 94),Z2356,Z3385,(R u94 Z1113 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1137 7),Z2366,Z3427⟩,⟨(R u7 Z339 7),(R u94 (R u90 Z1533 90) 94),Z2648,(R Z3925 u48 48)⟩,⟨Z609,(R u100 Z1868 100),Z2797,Z4015⟩,⟨Z891,(R (R Z2138 u58 58) u170 170),(R u57 Z3116 57),Z4167⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2412,Z3610⟩,⟨(R u65 Z415 65),(R u91 Z1590 91),(R u100 Z2685 100),Z3946⟩,⟨(R u7 Z716 7),(R u101 Z1895 101),Z2833,Z4085⟩,⟨Z921,(R (R u107 Z2219 107) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190),Z921⟩⟩,⟨⟨Z179,Z1221,(R u57 Z2497 57),Z3743⟩,⟨Z477,(R u37 (R u1 Z1672 1) 37),Z2753,Z3969⟩,⟨(R u32 Z772 32),(R u101 Z1937 101),Z2888,(R Z4118 u48 48)⟩,⟨(R (R Z995 u28 28) u148 148),Z2276,(R (R Z3236 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z306 7),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2589 u122 122),Z3896⟩,⟨(R u107 (R u91 Z535 91) 107),(R u100 Z1753 100),Z2773,(R Z3992 u48 48)⟩,⟨(R u65 Z840 65),(R u100 Z2050 100),(R u57 Z2926 57),Z4138⟩,⟨(R Z1072 u69 69),Z2329,Z3322,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1146 7),Z2370,Z3469⟩,⟨(R u7 Z343 7),(R u94 (R u90 Z1544 90) 94),Z2654,Z3929⟩,⟨Z631,(R u37 Z1874 37),Z2804,Z4054⟩,⟨Z897,Z2145,(R u121 Z3132 121),Z897⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1193 32),(R u107 Z2420 107),Z3633⟩,⟨Z441,Z1595,Z2700,Z3951⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z2841,Z4091⟩,⟨Z947,Z2223,(R u94 Z3188 94),Z947⟩⟩,⟨⟨(R u100 Z183 100),(R Z1232 u96 96),(R u121 Z2523 121),Z3754⟩,⟨(R u90 Z483 90),(R u101 (R u65 Z1698 65) 101),Z2758,Z3974⟩,⟨Z788,(R u37 (R u7 Z1962 7) 37),Z2900,Z4122⟩,⟨Z1001,(R u37 Z2285 37),(R Z3260 u123 123),Z1001⟩⟩,⟨⟨(R u71 Z319 71),(R u90 Z1434 90),Z2594,Z3900⟩,⟨Z557,Z1763,Z2781,Z3997⟩,⟨(R u65 Z853 65),(R u100 Z2055 100),(R u121 Z2939 121),(R Z4149 u48 48)⟩,⟨Z1088,Z2346,Z3351,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1163 71),Z2374,Z3500⟩,⟨(R u71 Z367 71),(R u32 Z1555 32),(R u60 Z2662 60),Z3935⟩,⟨Z659,(R u37 Z1880 37),Z2813,Z4059⟩,⟨(R u90 Z905 90),(R Z2164 u122 122),(R u121 Z3142 121),(R u90 Z905 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1199 32),Z2483,Z3663⟩,⟨Z455,(R u32 Z1614 32),(R u37 Z2716 37),Z3956⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),Z2859,Z4095⟩,⟨(R u91 Z954 91),(R u107 Z2253 107),(R u94 Z3200 94),(R u91 Z954 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u94 (R u90 Z1326 90) 94),Z2537,Z3820⟩,⟨Z493,Z1729,Z2765,Z3979⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z2909,Z4128⟩,⟨Z1020,(R u101 Z2307 101),Z3293,Z1020⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1471 u30 30) u157 157),(R Z2618 u179 179),Z3908⟩,⟨(R (R Z571 u28 28) u140 140),(R u100 Z1845 100),Z2788,Z4004⟩,⟨Z865,(R u57 Z2074 57),(R u60 (R u57 Z3000 57) 60),Z4154⟩,⟨(R (R Z1100 u30 30) u150 150),(R Z2351 u48 48),Z3380,(R (R Z1100 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1171 71),Z2382,Z3524⟩,⟨Z386,(R u32 Z1563 32),Z2677,Z3939⟩,⟨(R (R Z678 u30 30) u142 142),(R u101 Z1889 101),Z2824,Z4064⟩,⟨(R u90 Z910 90),(R Z2169 u122 122),(R u121 Z3150 121),(R u90 Z910 90)⟩⟩,⟨⟨Z155,Z1209,Z2487,Z3670⟩,⟨Z470,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R u101 Z2740 101),Z3961⟩,⟨Z758,(R u37 Z1913 37),(R (R Z2883 u64 64) u184 184),Z4101⟩,⟨Z970,(R u100 Z2260 100),(R (R Z3232 u64 64) u191 191),Z970⟩⟩,⟨⟨Z284,(R u91 (R Z1388 u89 89) 91),(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨(R u107 Z523 107),(R u100 Z1749 100),Z2769,Z3986⟩,⟨(R Z810 u96 96),Z2011,(R u57 Z2921 57),(R Z4133 u48 48)⟩,⟨Z1032,(R u101 Z2317 101),(R (R Z3316 u96 96) u124 124),Z1032⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1477 94),(R Z2644 u123 123),Z3919⟩,⟨Z595,(R u100 Z1854 100),Z2793,(R Z4010 u48 48)⟩,⟨Z877,(R u121 (R u107 Z2102 107) 121),(R u57 Z3106 57),Z4160⟩,⟨(R u94 Z1117 94),Z2358,Z3386,(R u94 Z1117 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
