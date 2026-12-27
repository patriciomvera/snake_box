import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2483201 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224555201) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 12482797626) (lf 29140078338083) (lf 29140078338083)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 1433745) (lf 3359035) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 15906480269) (lf 15638257865)) (node (node (lf 117110136283269) (lf 3506533) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 1761367) (lf 69826438324327)) (node (node (lf 8117288054694580748428) (lf 14228185172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 123709890928797) (lf 1728691))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 125357211287616) (lf 15369347237) (lf 15369347237)) (lf 8486466157489704943750) (lf 13134568226422340206660)) (node (node (lf 10805715081) (lf 3211591) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907620) (lf 53331750363153) (lf 15906726059)) (node (node (lf 87970997764232) (lf 3457393) (lf 87970997764232) (lf 87970997764232)) (lf 33538661720085) (lf 123709622509769) (lf 9372022478413690945710)) (node (node (lf 14966595743) (lf 13087506460) (lf 14966595743) (lf 14966595743)) (lf 69823216672815) (lf 69825498701915) (lf 8255135803))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 15436636262) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8560262138234951729288) (lf 57731273482311)) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 8855446076609906966672) (lf 62129722466349)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 532535) (lf 14832853203) (lf 132507192107185)) (node (node (lf 10805829789) (lf 12080037940) (lf 10805829789) (lf 10805829789)) (lf 4362592305) (lf 122610245099679) (lf 1711436585126035516))) (node (node (node (lf 24740957921293) (lf 3227943) (lf 24740957921293) (lf 24740957921293)) (node (lf 58826892337187) (lf 16913129596) (lf 58826892337187) (lf 58826892337187)) (lf 5436448837) (lf 1908841)) (node (node (lf 10182981059645083369476) (lf 3277149) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106114751783085) (lf 46734814781461) (lf 139104396091565)) (node (node (lf 51129237069845) (lf 12080021511) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 68725987057741) (lf 1007715)) (node (node (lf 2617548835) (lf 12482723894) (lf 2617548835) (lf 2617548835)) (lf 1630403) (lf 123710025113761) (lf 140204310388927)))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 116560715481146) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182341) (lf 15504023779)) (node (node (lf 1695903) (lf 3326269) (lf 1695903) (lf 1695903)) (lf 59926403915789) (lf 778319) (lf 16175145161)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 1540282755446259734) (lf 110621361574202983892762670)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 139103053717709) (lf 16577781975))) (node (node (node (lf 11074084997) (lf 3211529) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 13422362691) (lf 99517413499013) (lf 99517413499013)) (lf 57729796874311) (lf 13134568226422339960868)) (node (node (lf 14027202705) (lf 3408201) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 101553901283135817486237712) (lf 1941613)) (node (node (lf 118757994430600) (lf 3506547) (lf 118757994430600) (lf 118757994430600)) (lf 99517749035156) (lf 15101272277) (lf 62129856946225)) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 69825498701855) (lf 16980598971))) (node (node (node (lf 1630343) (lf 3391773) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 16913031292) (lf 11879620745) (lf 11879620745)) (lf 876635) (lf 13208364209916567371846)) (node (node (lf 12013756563) (lf 3375445) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 5704933395) (lf 68726792233005)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665770) (lf 14698569883) (lf 132507057856721)) (node (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (lf 106115624206496) (lf 9371954918371161129118) (lf 1153060609606910172))) (node (node (node (lf 95117487743109) (lf 3375405) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 7315497029) (lf 7584161895)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 1531270608053633044) (lf 130307497500845)) (node (node (lf 51131384569877) (lf 12482723847) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860085) (lf 51132995575837) (lf 811059)) (node (node (lf 3422904355) (lf 13422362678) (lf 3422904355) (lf 3422904355)) (lf 46734412161093) (lf 141302345474257) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 131953878499386) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1630279) (lf 15504007331)) (node (node (lf 5435957257) (lf 3506497) (lf 5435957257) (lf 5435957257)) (lf 90673421238057828838834188) (lf 1827023) (lf 7449960547)) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (lf 12148170899) (lf 9076798002144061571270) (lf 140203907735783)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 35738356211743) (lf 9298167940976811344076) (lf 8523849851))) (node (node (node (lf 13221601413) (lf 3162383) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (lf 12101532530700077023240) (lf 130307497435301)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 132505178579089) (lf 68726792478821)) (node (node (lf 32437539397651) (lf 3424633) (lf 32437539397651) (lf 32437539397651)) (lf 3691405335) (lf 1794139) (lf 13577312605488510992464)) (node (node (lf 1318945) (lf 11543167020) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 16846250171))) (node (node (node (lf 1122437) (lf 3178785) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 117661166649416) (lf 96768164659336) (lf 96768164659336)) (lf 1794253) (lf 128108608413863)) (node (node (lf 29139004465171) (lf 3490133) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 14430150867) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 68725987057755) (lf 132507057660081)) (node (node (lf 106113677893777) (lf 116560312827956) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 1585320401457348688) (lf 140754468831452))) (node (node (node (lf 112711552966797) (lf 3211569) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 138553766936676) (lf 129205167055019) (lf 129205167055019)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 12147990677) (lf 3440993) (lf 12147990677) (lf 12147990677)) (lf 132504104607917) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 85837127663780156267462668) (lf 1597447) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738221977645) (lf 123709890978005) (lf 2023651)) (node (node (lf 12013838499) (lf 14362001462) (lf 12013838499) (lf 12013838499)) (lf 55530236715013) (lf 8302034753247350751392) (lf 141304359002353)))) (node (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 13893107776) (lf 99517413499043) (lf 99517413499043)) (lf 98531217821735768159698950) (lf 57731139264581)) (node (node (lf 82209907429036952849055752) (lf 3195205) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 62127843418185) (lf 109412288176133265261609002)) (node (node (lf 14563942551) (lf 3342703) (lf 14563942551) (lf 14563942551)) (lf 1482805) (lf 9076798002144061472918) (lf 140203773485231)) (node (node (lf 86441664369572614550798358) (lf 10469425180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148511) (lf 9298154428528259072156) (lf 8523833451))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128107668971721) (lf 1044961022799544484)) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 132506252353681) (lf 62129722662989)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 8255168603) (lf 13577312604388730732592)) (node (node (lf 53328528777233) (lf 109962706092076) (lf 53328528777233) (lf 53328528777233)) (lf 1144019871287591070) (lf 140202833862871) (lf 1711436586065690716))) (node (node (node (lf 13490069641) (lf 3522851) (lf 13490069641) (lf 13490069641)) (node (lf 127555161325704) (lf 14228774996) (lf 127555161325704) (lf 127555161325704)) (lf 1925315) (lf 9076870068535266394278)) (node (node (lf 46731190509573) (lf 3424599) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446957) (lf 14430134419) (lf 139104396091621)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 1126004372998078634) (lf 68725718605853) (lf 8892402629997261095088)) (node (node (lf 15101075617) (lf 126455917625396) (lf 15101075617) (lf 15101075617)) (lf 581699) (lf 123710025212121) (lf 1720444884832075870))) (node (node (node (lf 918828892453707908) (lf 3473717) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 15906480325) (lf 128108608659657)) (node (node (lf 14295670933) (lf 3375461) (lf 14295670933) (lf 14295670933)) (lf 132504104607889) (lf 990910679573217428) (lf 69826572574827)) (node (node (lf 121506572230797) (lf 13422878792) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311917) (lf 121510733455517) (lf 2056403)) (node (node (lf 12013887651) (lf 16107044918) (lf 12013887651) (lf 12013887651)) (lf 97926681079912863791333380) (lf 9445746396616225063072) (lf 141304358904001))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419248833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 13087752250) (lf 55528357404707) (lf 55528357404707)) (lf 117111478853765) (lf 7181492323)) (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (lf 59927477755949) (lf 8707854109071898083468) (lf 132506789388489)) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 1540282755446358086) (lf 69826438291503)) (node (node (lf 990879889489084564) (lf 14362001415) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570745373) (lf 139103322218701) (lf 1126035161941164210))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 131954281152576) (lf 12148056197) (lf 12148056197)) (lf 1646665) (lf 13134568226422340206628)) (node (node (lf 14026940553) (lf 3227975) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 62127843385361) (lf 16040943787)) (node (node (lf 118757994446996) (lf 3482023) (lf 118757994446996) (lf 118757994446996)) (lf 11363464594523139899412) (lf 15101272279) (lf 1974385)) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 53332690034719) (lf 17114833147))) (node (node (node (lf 1122439) (lf 3326231) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 16107044931) (lf 11879637157) (lf 11879637157)) (lf 8560262142083443769480) (lf 61029942616135)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1728595) (lf 68726792429645)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 532533) (lf 16846135515) (lf 141303419363561)) (node (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (lf 4362592289) (lf 140202699612319) (lf 141304224768221))) (node (node (node (lf 24740957888517) (lf 3309863) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 6241787981) (lf 62129454243941)) (node (node (lf 10537312403) (lf 3211615) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 51132995510293) (lf 132507057627309)) (node (node (lf 18143888187405) (lf 12080701492) (lf 18143888187405) (lf 18143888187405)) (lf 68723839311931) (lf 53332555702301) (lf 1007699)) (node (node (lf 2885984291) (lf 12885426230) (lf 2885984291) (lf 2885984291)) (lf 1728707) (lf 123709890961617) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 117660227125306) (lf 55528357404677) (lf 55528357404677)) (lf 7822338331541218279556) (lf 15772459235)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 90671650296583557193433100) (lf 909391) (lf 1080992019110461640)) (node (node (lf 10256632915856606773254) (lf 3457383) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959840787) (lf 119311441748167) (lf 132507192090855)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 35738356244527) (lf 121510330736797) (lf 139654554501334))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 13423370312) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874309) (lf 130307497681093)) (node (node (lf 7674638256168252833928) (lf 3457353) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 101553901350691461298487312) (lf 62129722712165)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 99517749035156) (lf 14564368585) (lf 62129856913489)) (node (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (lf 140200686117039) (lf 69825364451415) (lf 17114816747))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 17047249022) (lf 15637815461) (lf 15637815461)) (lf 12175328519692063703106) (lf 13208364209916567371814)) (node (node (lf 14161240211) (lf 3391829) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 132507057856689)) (node (node (lf 10805813393) (lf 109963242962996) (lf 10805813393) (lf 10805813393)) (lf 140750441922736) (lf 1843297) (lf 140754468946156))) (node (node (node (lf 95118293082253) (lf 3457325) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 138552827412566) (lf 129204227498147) (lf 129204227498147)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (lf 11879686289) (lf 12544200348022960848916) (lf 139104127393965)) (node (node (lf 85835946946058649289785356) (lf 12483354682) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064438813) (lf 68725718556701) (lf 679987)) (node (node (lf 87650737709102135901454371) (lf 647222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505183301) (lf 123709890896033) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 138550948364346) (lf 11611185315) (lf 11611185315)) (lf 56630687899719) (lf 15772442787)) (node (node (lf 3288604689) (lf 3522881) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307602444) (lf 1958095) (lf 8255299691)) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (lf 12550824099) (lf 8191327264458147414166) (lf 132507192058031)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 8265136760400524181660) (lf 8389615723))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 14228676692) (lf 56628540137507) (lf 56628540137507)) (lf 12101532530700077006856) (lf 1062977070778040516)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 132506252353737) (lf 59930565189677)) (node (node (lf 50029725442067) (lf 3449251) (lf 50029725442067) (lf 50029725442067)) (lf 4228309031) (lf 6376104027) (lf 13577312605488510992432)) (node (node (lf 35736342749213) (lf 102266124582956) (lf 35736342749213) (lf 35736342749213)) (lf 864796144299262110) (lf 105785658223678075989245982) (lf 16846119099))) (node (node (node (lf 13490004101) (lf 3211553) (lf 13490004101) (lf 13490004101)) (node (lf 127555161342116) (lf 125357748158536) (lf 127555161342116) (lf 127555161342116)) (lf 1925325) (lf 131407143526567)) (node (node (lf 46731190509587) (lf 3539285) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622125) (lf 14698586323) (lf 139104127639781)) (node (node (lf 981886983952629915) (lf 3441023) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 53332555816989) (lf 141303419314385)) (node (node (lf 123708011454621) (lf 117659824472116) (lf 123708011454621) (lf 123708011454621)) (lf 140750441808032) (lf 1585320401457348640) (lf 2089087))) (node (node (node (lf 774704907479523460) (lf 3326257) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 15906513101) (lf 7047258185)) (node (node (lf 14295474325) (lf 3490145) (lf 14295474325) (lf 14295474325)) (lf 12953460881) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 85837127663781805736230924) (lf 1105987) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 139103322218715) (lf 2023635)) (node (node (lf 11476983971) (lf 15033172022) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 9445746397716005191840) (lf 141304359002337)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 116561118134336) (lf 125906229436579) (lf 125906229436579)) (lf 127008023060679) (lf 59930162520101)) (node (node (lf 9731940489) (lf 3227973) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 62128917192781) (lf 16040960235)) (node (node (lf 10805747849) (lf 3375473) (lf 10805747849) (lf 10805747849)) (lf 3557187605) (lf 9076798001593970114710) (lf 140203773452463)) (node (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 9298167940976408625308) (lf 8523833435))) (node (node (node (lf 73735) (lf 3490065) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 15301640259) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443769540) (lf 1062975421309026468)) (node (node (lf 10134659219) (lf 3440973) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 8855446076609906966728) (lf 62129722662957)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 6376087579) (lf 132507192107241)) (node (node (lf 53330676293661) (lf 13892943916) (lf 53330676293661) (lf 53330676293661)) (lf 1144019321196232862) (lf 123710025162911) (lf 1711436586065690684))) (node (node (node (lf 13490069641) (lf 3178789) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 15301640271) (lf 1400875) (lf 1400875)) (lf 1925339) (lf 8781695141208057757862)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672337) (lf 14698569875) (lf 132507057823949)) (node (node (lf 18143888236565) (lf 10470088732) (lf 18143888236565) (lf 18143888236565)) (lf 1126004372998078618) (lf 53332555767885) (lf 9445818464107209818288)) (node (node (lf 123708011454609) (lf 131953475846196) (lf 123708011454609) (lf 123708011454609)) (lf 680003) (lf 123710025212113) (lf 1720444884832075838))) (node (node (node (lf 9961593105864873607174) (lf 3506485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055131685) (lf 13758931085) (lf 15638257893)) (node (node (lf 99516339626117) (lf 3391845) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 972894631594852500) (lf 69826572574823)) (node (node (lf 121506840682645) (lf 1105999) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311901) (lf 139103053766813) (lf 2056371)) (node (node (lf 15235113123) (lf 16912449590) (lf 15235113123) (lf 15235113123)) (lf 97926681115943859833552900) (lf 1859683) (lf 141304358772929))))) (node (node (node (node (node (lf 1106053) (lf 1157564759124345056) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 125907571875973) (lf 6913024035)) (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (lf 59926672416781) (lf 663631) (lf 16175145189)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1540282755446358038) (lf 110620845065368920025317422)) (node (node (lf 990879889489084556) (lf 14362402902) (lf 990879889489084556) (lf 990879889489084556)) (lf 95507501207548606221221916) (lf 123709890863261) (lf 17114783975))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 138551351017536) (lf 15369412773) (lf 15369412773)) (lf 44535120453701) (lf 13134550210374361710628)) (node (node (lf 11879587985) (lf 3293511) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 62128917192721) (lf 15772442795)) (node (node (lf 118757323341960) (lf 3359091) (lf 118757323341960) (lf 118757323341960)) (lf 12148162724) (lf 14564384969) (lf 62129856946281)) (node (node (lf 12819095707) (lf 13892812828) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 69825498701911) (lf 16980599019))) (node (node (node (lf 1237127) (lf 3195163) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 16107724912) (lf 11208532105) (lf 11208532105)) (lf 8560262142083443753096) (lf 61029942616103)) (node (node (lf 12013723795) (lf 3195219) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 5839167571) (lf 68726792429613)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 14832853147) (lf 141303419363537)) (node (node (lf 12953329823) (lf 105565196386356) (lf 12953329823) (lf 12953329823)) (lf 4362575905) (lf 140202699579551) (lf 139105067180253))) (node (node (node (lf 42334217805837) (lf 3326247) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7315529805) (lf 7047274597)) (node (node (lf 12147925139) (lf 3277151) (lf 12147925139) (lf 12147925139)) (lf 16174686383) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 33537319477269) (lf 442375) (lf 33537319477269) (lf 33537319477269)) (lf 33539064504365) (lf 68725987057693) (lf 1007667)) (node (node (lf 2886000675) (lf 548918) (lf 2886000675) (lf 2886000675)) (lf 1859779) (lf 141302345474265) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 125356808634426) (lf 55528894275589) (lf 55528894275589)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 1712335) (lf 1925227)) (node (node (lf 10256777031044682629126) (lf 3506535) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550840499) (lf 122610110881943) (lf 140203907735787)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 139103053717661) (lf 3080296))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1597519) (lf 125906229436549) (lf 125906229436549)) (lf 12101532530700077023300) (lf 130307766132933)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 17044376608787) (lf 3375481) (lf 17044376608787) (lf 17044376608787)) (lf 12148048020) (lf 15101272265) (lf 62129722695761)) (node (node (lf 14966841503) (lf 138548935098396) (lf 14966841503) (lf 14966841503)) (lf 140200686117023) (lf 69825364418591) (lf 17114816731))) (node (node (node (lf 1188959098322862084) (lf 3522845) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637717129) (lf 13893173320) (lf 15637717129) (lf 15637717129)) (lf 1695949) (lf 13208337187768711561254)) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 5839151123) (lf 132507057873125)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550600218) (lf 1810525) (lf 141303419347153)) (node (node (lf 12953329821) (lf 12080242740) (lf 12953329821) (lf 12953329821)) (lf 140750441922720) (lf 53332689952801) (lf 140754468946140))) (node (node (node (lf 112710479126669) (lf 3522861) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 126459138850916) (lf 129205167038635) (lf 129205167038635)) (lf 100344827939109294114897932) (lf 7047274569)) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (lf 16174686381) (lf 1531274456545656852) (lf 9298240007368016167116)) (node (node (lf 85837127663781805736280084) (lf 12885426183) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860077) (lf 68725718491165) (lf 1666398938913718322)) (node (node (lf 11208532131) (lf 1695798) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 141302345474209) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 13087801408) (lf 12148056227) (lf 12148056227)) (lf 98530627489893313900199942) (lf 8634112179769926238370)) (node (node (lf 5436088337) (lf 3547567) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 1712209) (lf 7449960491)) (node (node (lf 963857191810515078) (lf 3244399) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550824083) (lf 9076798002144061571222) (lf 140203907735727)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 9298167940976811344028) (lf 8389615707))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 14362001475) (lf 56628540203047) (lf 56628540203047)) (lf 114912455614601) (lf 1062977070778040484)) (node (node (lf 5570207763) (lf 3260747) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 123709085524113) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (lf 4228309015) (lf 6241869907) (lf 13577312605488510795824)) (node (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (lf 1144019871287689390) (lf 123710025195735) (lf 2072701))) (node (node (node (lf 13490004101) (lf 3326241) (lf 13490004101) (lf 13490004101)) (node (lf 127554490237064) (lf 131954818023496) (lf 127554490237064) (lf 127554490237064)) (lf 1794255) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688749) (lf 14295916691) (lf 130307900350637)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 138001528610971) (lf 68725718605909) (lf 9445818464107210014928)) (node (node (lf 12953329809) (lf 123157382692916) (lf 12953329809) (lf 12953329809)) (lf 1597507) (lf 1585320401457250336) (lf 69827243663423))) (node (node (node (lf 918820095555379332) (lf 3391797) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053937981860438178) (lf 138554572243056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027432077) (lf 7584161865)) (node (node (lf 12147925125) (lf 3514795) (lf 12147925125) (lf 12147925125)) (lf 16174817457) (lf 121510330671253) (lf 1957999)) (node (node (lf 86322065875085) (lf 1597575) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311925) (lf 123709890977949) (lf 2023603)) (node (node (lf 12013854883) (lf 15301640246) (lf 12013854883) (lf 12013854883)) (lf 55531042021381) (lf 9445746397716005126304) (lf 141304359002305)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 117660629778496) (lf 12148121765) (lf 12148121765)) (lf 7896134315035445444742) (lf 57731139018789)) (node (node (lf 10805715085) (lf 3342661) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 53331750395921) (lf 15906726115)) (node (node (lf 14563844233) (lf 3408241) (lf 14563844233) (lf 14563844233)) (lf 4094074917) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 1826911) (lf 8523833403))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 15302418532) (lf 15503515811) (lf 15503515811)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 3457357) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 8265082710607389065360) (lf 68727060930637)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 4362526773) (lf 104576584825608357357961242) (lf 141303419363565)) (node (node (lf 53330676293649) (lf 131952938975276) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 140202833862815) (lf 1711436586065559612))) (node (node (node (lf 1646729) (lf 3309861) (lf 1646729) (lf 1646729)) (node (lf 32438747504683) (lf 15302516836) (lf 32438747504683) (lf 32438747504683)) (lf 1053962173398220994) (lf 9076843046387410583718)) (node (node (lf 46732801122309) (lf 3490135) (lf 46732801122309) (lf 46732801122309)) (lf 11215908654132681342992) (lf 8043744303020015894674) (lf 132507057823917)) (node (node (lf 51129505521691) (lf 11543085063) (lf 51129505521691) (lf 51129505521691)) (lf 1126004372998013082) (lf 68725987057749) (lf 9445818464106941382832)) (node (node (lf 8265006124671624773776) (lf 138550545711156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 811075) (lf 123710025212065) (lf 1720444884831944766))) (node (node (node (lf 1187975) (lf 3522869) (lf 1187975) (lf 1187975)) (lf 33538393350181) (lf 15906611405) (lf 132506789404873)) (node (node (lf 117108525670533) (lf 3424613) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 990909030104334484) (lf 62129856897071)) (node (node (lf 121506572181645) (lf 1695879) (lf 121506572181645) (lf 121506572181645)) (lf 33538661785629) (lf 123709890928845) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 17046683702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 117111747322053) (lf 6913040483) (lf 141304224686305))))) (node (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 13893058618) (lf 29140078338053) (lf 29140078338053)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (lf 59927477723173) (lf 647239) (lf 15638241481)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 1540278906820018198) (lf 110621361578709332567638062)) (node (node (lf 990879889489035404) (lf 15033491552) (lf 990879889489035404) (lf 990879889489035404)) (lf 95509714830349899919622172) (lf 139103322218653) (lf 17114783959))) (node (node (node (lf 10000343173) (lf 3178761) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 139650862661696) (lf 15369281669) (lf 15369281669)) (lf 40136939708425) (lf 13134568224772871192612)) (node (node (lf 14027071633) (lf 3342663) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 101553310987325458780586000) (lf 9224444023324234498218)) (node (node (lf 118757994446984) (lf 3391859) (lf 118757994446984) (lf 118757994446984)) (lf 12148162708) (lf 123709622493385) (lf 62129856946257)) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 53332690001951) (lf 16980599003))) (node (node (node (lf 1368199) (lf 3244315) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 16912449603) (lf 11879637129) (lf 11879637129)) (lf 745549) (lf 61029808365639)) (node (node (lf 14161207443) (lf 3277139) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 6107603027) (lf 59930162339885)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 14967070875) (lf 141303419347177)) (node (node (lf 15100813471) (lf 12080144436) (lf 15100813471) (lf 15100813471)) (lf 11806208975238779502624) (lf 8265145767599913156766) (lf 141304224653533))) (node (node (node (lf 86321394720901) (lf 3309867) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082665643) (lf 131955623329876) (lf 102816082665643) (lf 102816082665643)) (lf 6241755205) (lf 57731273498697)) (node (node (lf 14295408787) (lf 3293535) (lf 14295408787) (lf 14295408787)) (lf 132504104607919) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 51131384602653) (lf 1105974) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 68725718556749) (lf 811091)) (node (node (lf 3422871587) (lf 1597494) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 123709890961569) (lf 9445881521099734106302)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 126456320278586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8412670172895966150788) (lf 15772475619)) (node (node (lf 3288473609) (lf 3440961) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307651596) (lf 1695943) (lf 7449976939)) (node (node (lf 10671546515) (lf 3441003) (lf 10671546515) (lf 10671546515)) (lf 12148170915) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 6375612447) (lf 16107233392) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 139103053652125) (lf 2056315))) (node (node (node (lf 11074117765) (lf 3326217) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1695939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12101532526851584983048) (lf 130307766132901)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 32437673631771) (lf 3408249) (lf 32437673631771) (lf 32437673631771)) (lf 4228309043) (lf 1008925627905638600) (lf 62129454063665)) (node (node (lf 8191210140627843104918) (lf 98967589650476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 17114816699))) (node (node (node (lf 9731907717) (lf 3440927) (lf 9731907717) (lf 9731907717)) (node (lf 15637815433) (lf 116561655005256) (lf 15637815433) (lf 15637815433)) (lf 1679555) (lf 13208364209916567142438)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 102157552558725185994768402) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 53332555817045) (lf 141303419347121)) (node (node (lf 15100813469) (lf 13893009460) (lf 15100813469) (lf 15100813469)) (lf 1153027620231053472) (lf 53332555735073) (lf 139105000063196))) (node (node (node (lf 95118293049477) (lf 3178801) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 131956697071716) (lf 102816082649251) (lf 102816082649251)) (lf 14027432133) (lf 7584161893)) (node (node (lf 10537312389) (lf 3408225) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 117112149942421) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736280076) (lf 12886007872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 2056439)) (node (node (lf 11476967587) (lf 14227767350) (lf 11476967587) (lf 11476967587)) (lf 46734143692805) (lf 9445746397716005191888) (lf 9408965512754617893054)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 109964048269376) (lf 15369281699) (lf 15369281699)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 5436219409) (lf 3178821) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 53331750395977) (lf 7181459499)) (node (node (lf 10134659209) (lf 3309935) (lf 10134659209) (lf 10134659209)) (lf 837768498751226002) (lf 9076770979996205891734) (lf 140203773485287)) (node (node (lf 6375858207) (lf 98966515908636) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 9298167940976811278492) (lf 8389615675))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 14362894422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 128107668906183) (lf 8707908163813707907236)) (node (node (lf 3422773267) (lf 3293515) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 132505178546321) (lf 68727060930661)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691307031) (lf 8255152219) (lf 13577312605488242360368)) (node (node (lf 35736342732817) (lf 13087637548) (lf 35736342732817) (lf 35736342732817)) (lf 1144019871287689374) (lf 140202833862875) (lf 68726792364093))) (node (node (node (lf 1187977) (lf 3391779) (lf 1187977) (lf 1187977)) (node (lf 127555161342088) (lf 138551887888456) (lf 127555161342088) (lf 127555161342088)) (lf 1794243) (lf 9076870068535266394310)) (node (node (lf 29139004465157) (lf 3408215) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 14698602707) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 3506559) (lf 981886983952621714) (lf 981886983952621714)) (lf 855786745484361882) (lf 51133398294557) (lf 9445818464107210014896)) (node (node (lf 15100813457) (lf 125356405981236) (lf 15100813457) (lf 15100813457)) (lf 565315) (lf 1585320401323032608) (lf 69826438225983))) (node (node (node (lf 918828891648401540) (lf 3424565) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 139654083887216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832738501) (lf 132506789404901)) (node (node (lf 14295408773) (lf 3228003) (lf 14295408773) (lf 14295408773)) (lf 16174686353) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 121506572230805) (lf 13422362631) (lf 121506572230805) (lf 121506572230805)) (lf 35738221912093) (lf 139103053766869) (lf 2056419)) (node (node (lf 15235080355) (lf 15435874358) (lf 15235080355) (lf 15235080355)) (lf 97926090784102505085681668) (lf 9445746397715736690848) (lf 141304358904033)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 123158187999296) (lf 11611185285) (lf 11611185285)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 14026940557) (lf 3162439) (lf 14026940557) (lf 14026940557)) (lf 792728653582860428) (lf 62128917192777) (lf 16846266603)) (node (node (lf 14563942537) (lf 3441009) (lf 14563942537) (lf 14563942537)) (lf 3557072917) (lf 14564384981) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 10469531676) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 53332690034775) (lf 8255266875))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 15435874371) (lf 15503581351) (lf 15503581351)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 450613) (lf 14967087323) (lf 132507192107217)) (node (node (lf 10625612834976808796176) (lf 138550008840236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 4362592317) (lf 140202699612375) (lf 14020088513050138345532))) (node (node (node (lf 1155085) (lf 3211559) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 16107823216) (lf 32438613270563) (lf 32438613270563)) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 10182836931262867980292) (lf 3359067) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702701) (lf 1744981) (lf 139104396091597)) (node (node (lf 15944730714125) (lf 11543830572) (lf 15944730714125) (lf 15944730714125)) (lf 1126002723126591642) (lf 53332555767837) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 1614019) (lf 123710025179345) (lf 1720444884026638398))) (node (node (node (lf 1302673) (lf 3359031) (lf 1302673) (lf 1302673)) (lf 26941055082509) (lf 14832738445) (lf 16175145191)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 720662262378037388) (lf 14227767303) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 139103322218709) (lf 1859763)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (lf 125907840344261) (lf 7181475939) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p2483201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ae312876709d130a61f68b3a984f0fb42764c1b8f46306c4ef4c25839a061a611c67b0c6930861c48c1f85a20f2260ec2f50ebd306e3d188b5867e27f240ac44b102a22d260cc2310c9909de16281f304ed2a863bb860b15421f2260bc4050c712fe6304867b17f13056600822704aa18d431c84790056102a53ec1c714f9304e3048789083619e432e4bb38cf6094a277c4ef081523ee47d89410c461d843dd4bb197621f2c23b8bb2980b15dc6024c11929e2352607c0bd0a8a0542606c1d505e60f42605c66f0d6e1e3454987ba9813089c12a4c07880e13da602c4d309f9300e30484010cf218e2600c227081218e25ffc6cf0ea92ff62da84d70a212fee26984f697f3085c31a4bf785ca022a5fac0f709f52fce029840308812fc617c82e7011522be05282c30115203640688af08952fbe37d85a50fbd2fb62fe862297d7129439c4be98f221eea5d8c7d10f9a1b3c36f8bb097cf1a3c348862097cb13142824091885e02442164be38f3a0d225f0c7650fb92f7e4a28bdd926623325e1c2e917852f6e0e9880307a12f6617183c917af0b2c12b4bd5880218ca5e9c6fb0e612f463bb87ce979f1fd457f4bcd9162112a5e5c30d06492136517884c979327841b289b0978f0ebc1d8808a978b0cfc4f84bc384260942412c82511020d2a5e0c26906bd2e3e079858d09a213e2426c84d0d0e2e3a5dfc33f13312ef63ff83d296c30e945b04bbb8b4a1f725d1c19b06b60d7c0cf8ba297070d0c5c14bb985be022a5dbc0e9064d2dfe0e681cf143f2dfc50f4bb587120f1a5d9c7a517631e9c22e4baf95da24fa5d6c3ab075a022a0f6c25703da0962584c55d0bad24165848904975709a41504ba985ca095a4dfc37106ea26fa5d3c2ed04420962568cad106452e9618a8313002d2e8e163808a974318243194b9f84320caa5cec6e70c692e6e10c83249093250c4244b998db218d25cbc21d05da09625cac47908ee1f225c9c7a30f912e46426844108860ffc2604b8f889a1234247840f08792e361a089f4903b20745c5c92f0f192e2620d87890a2d2e1e3c886c50f752e1626a84fa95632ac43264b83868227025c0c34113dd2dfe1a089f296fb1e5c3de4b7b8ede0d6a55fc2c5157d21ae149886b0f752de6491894696ef0f4c0cf83ca96eb100431c4b738bfa19943124b71867e259a5b7c33f13d92db600b8b6b87be0f84220487990f218925b4c33f13c12d9e2268a2f091a123c207843e96cb0cfc4f94b6383e61a041204b61874e022a5afc8ff1246233a5aec8f512912d6e19f89b096b327145abc33f13c50b06160819f01152d564eb8b53867e27d25a8c9d1169f0cfc4f7484d891a123c221482390462132435c947124621aa548ca9111f52d36171808a969724745a4c94311f52d1e12c825703da08ba5a2c21506492d0e1c1836b14252d0637087ca967f134c27c4b3d88861104237840e903f207c4784b218efa183459084fa967713142744b398dba0bc425988030ebd2cde20d8442966b157c2764845927a2112599c31101ca0c9a57ccaf911952cc659882e905da288a598c9b505ea26f2597c2e9043a0942596c6e70f952cae29580e702492ca6551892e964f1dec3e74a339466005a592c4b308852c8e4c08a5901152c8607380169407135406648fd926623f24b5ca0312d6005a58fc0f9163b08941964b1b8a5a2c660ec8126962f294c3428a54962b03e4295812496271a1c112825496230bd43ae4b0f95da23b2586c0f916171dd41934b09929e246a583c39b0fb92c1637e86f7160701ec2258833127a22c2580c77506512bfe3d187ca91e723d44794afd8ba62bee4a08af9928623ba57bc4d10a2d2bd655b891c95e72bb448d4af1862203b4193490992662422577c55f0376174a576c94f12992bae3d4878295d324cc4984ae78c1219ec32c4ae58c962b8e557892c95c3169441288d50a092b7e2d285d295bb16343e74adb92a62b6649988d895af1aa43e545858b0a15d422e4ad5904621f2569c4d10a2124963b687bd124a253c49f4ad1904221ea567c0e709aa13e2561c979145603e407a80e5002e183431c8ac30c692b362b587bc959707fc12c4ac388f2102a53ec1d70115293653e8979149a1c544f48341142e0bd456183ad01162b260ea83d2958f24943b64ac395860f42562c0f9065920e6453881b80f6206c41c4ac3838a07540454ac18aca174a55fc1f304812af61f384e8957721dc4a248219042234255cc2a9054a07bc13b4ab79286250255ac33f13952ace26d8782956323e4557c94f120921fe4a7887e955b05cc0b68063026204bc555c00300f6203c49e88329027000c408c813102121e643c8aa9924623fa449c82311252a9e4e58aa5867e27a254fca9f13d12a8e4a188ca954315cc2c1845c953f0d0450b4a9d80fe02041d94a9b8006112c408892b116529f63f289e912f228ac19f8a7d13952a6622d8598952f0d044f44877903e21da54ac7970f752a4e4a08a91928624ba43ac94310e921be418893b10dd2a3e10e8324951b0d4c1524a8b940a283450483ed09c92a2622c8016950f08d437e864a950b126c2b185d69507154c2cf85d2950327dc33489f894e7100427b4a6d94e629b43348a6e94e719bc3328a7294ff27d433789f894fb1dd453dc325064e039407a8215002d29e64b3834112dd) (q (ReplayFast.packedGroup 6 0x87c5b3801701c604840d480c3011601ac0bf48d191a22d6a59cc7910fb92b866598ae091a301743da84df10060bc4468868916722e945edc21f04b12e9625986890ebe11f426f8ba50a42103c5ed843e881f0f7c2074bdb8eba0f8402484210caa095a5d2ccb3081e11124d2c389079d2346226845511a216660ac859891a30bc44d281d307a505e60378179174a0d7a45ac76709c21892426c1110a2918de11086090c6d166e2cd884d16ae23445ed88b4997b13142734bdb86fe253619f89e90a9a1e443de8945126623346588941128624bc3c68661067e0bd44a5889510fa137c3da866d0ce6279c4b389ed13ea27dc65c894d04ae07b412c823f03fe089c1918017019e036c09481211332043c088808b0a5e12e4401857515c1253630489ed12ce279c17a854d0f221ef44a5889510fa24fc4a7894d09be014465e8789197e10744f881ff048a196c19186f501b61f643ed89990b4a0e245ed89f2997b014430487b509be32e44f3854d0f221ef449f894f129a32f41228cbf8c6a18e423e840a997b182417a86590dea1f6c65dc389079132c63b5831b09cd2346468837f0a9a24c449989450f7a1e4445a48d186fe2342570c75d0ebe11f434d845c91a3137c468878d067e1ed465c866115c21654656805d05ea095c0238c690a4a27c2570c52d100612cc2fb84910a7e0bd43ae875f08fa1a6c65848d18f1a0174262833f0f6a137c65c854d15c2048406784e711a223d44a487bd0f2227f265cc1cd03b21652570c6610a9a137c3da831905ea2b8412c85950a5a04a405d803302052b8602281050cc2131419f82f513ce27f463487910a5a1ef44f98ae1127d21364268cb7867e27e2426c54d109a0dfc35f87c1150325044a1892f0f1a0cfc33a89e8909b15341bf86bf0f8225044a1892f11de24fc4a7894d0b362134540878d067e27cc4fe87910b4a1f6439585d0950315343da84df109a2a043408bc50a4a1e2420d8caf0b2232d62a0853f0a212a061bf86bf0f8225044a1892f0f1a0cfc540484d909a2d5a657c47708e210ea426c54d06fe1afc3e08945126623340ec852d109a2f1426284e7019e2d3602e8128966f0f341e981a91699213626f81d90a5a21346578b36909b1ed422684550b32017442680ef02512ff6022804316352cde2a6837f0d7e1f044a08943123a24fc4a7894d0b360cfc02e81d90a5a1afc4fe879117fa1f6c61087330e6a19845408495166d2ff637a86fb13ee1e24340841b17fa11dc2204cb387be0f8421d4a9985e62d322cdc59b15321fec5ab4b6f85e60f4a54cc59b16ae076454c82f316e22dbc5d683cc99631174657c33f13cd32ae02e8b36953307641e947ed80ae02aa3f5c7ed0ede1faa47dc4531531166e2cd8b570f6a137c47d8ca38ff2322e17a83d296bb124c246875c91f707342ca48d587520f422cdcb570f6a137c13c8ca30a9a166c1bf88d5067e32aa46ac8d503fe18f41f3837f067e0c7c4fc84ed0d7e23445ae87c0919724c449789331286251446587bd0ec6139246ac37f11f61f04652833f14fd166e2cd88d4981310445c8c4c50a0d23ee36286bf14dd23561bf833f13f229fc4fa86bf103b207447d459b8a9a0dfc5b2833f0f6a137c2ca81cd195a25944f289eb13da259c4fc8cab0d7e1f0449f8941128a253c4a1893311aa23bc49788cd195e18fc3c2860918122e4410b8227002e038c2cd83e70f1a19d44f4805d024204140878111011627c404684c517ca141c62d85a70822105c21f889f092a24ec64585d6995f2a043c64c8b90a2322a656c44f08ae16425c8c54d06fe0cfc3da84df04f2328c65586348b37259c4fc86bf0f8225044a28943126624bc46684e5098a1e344f886751502166c4f4805d0a4a106c5c84cab8cc227e4654c6bf194f1f04652c81d1281328e23e86f108b61642650c49f0e71302611f871b0cb1166e1798057024209640f68111044e005a2cac59b08a2165202ac0551811327e17a83d0993b0f9c2224c9b8d4609d264cc21304d20a7a64bc26903f9325617b805b04ad324e17f836906453246265859f0a05072e03581cb030d323e49d880b0005226e495889a991b19bc3c64c8b81b606fa644c1b10bad321e02e8256990b24c4499891e90a706fc44c893d10a520ae495882a990701742224c8183fe0cb246cc7850e22195a40fc81f11b131fe36f87c898fb0ba41e54c7b8f2e31e62b287bc917322e42254c77861a0caa63ac77309ed31ce2c684f898e3316c5ef87bc98df0da45be4c6d8f020caa635c3290f0213ea634c05d039a04a40f68c6781de3196071801698c71d943b487bf18c323fc3114c5f80ba110262ec66b07de3174326864904661bdc54d4c5d8c06181454d4c5b8aba139a5fec41b17fa195c307845c98b31d8c2734c3387da30ca62bc7bf18ab2f7c2734c538f76314657a8738989f104c3264c4d85de0b84045486f85ba21bc03d4b798c4223fe5bc88fe98971adc3dd4833906601ea4efc8b513bd31262fe8648988f03e41934c4581fe0c9a0abc1a702ad310e03d88bf127620c2620c893078d30fe08880cc987b1e345488bec987708941924c3988f618ea61bc6770c69306e24f85d6916722cc2254a7b8f46306c4ca8a4b0ef629ea61ac77b0649289e513834113f930ce2fe862098630fb43388628985f036c616c55f184d) (ReplayFast.packedGroup 6 0x28dc00b48f59482005a474c9a1002d239e51e801691bf292c00b48dd936e005a463ca2b002d23165178016917b28b400b488b92e2005a22bc457002d0f861f0801687ab0f5400b43e387c6005a227c44f002d0f7e1ef801687cb0f9400b481991162062444c88b111121ce445887290cb222c432485591162152421c88b108520be445882e889723a4225407b91d201ea001c8e9000520b6474882c917723a447348a591d22292303c92b0c0d21864958860907b24ac41e48a39256228a41dc93d1075227e49e8bcc839724f40e54899927a2262418c93b1061225649d889e83d722540f5486d912a21b2427c943109d20d64a188349107250c441409991ea026245bc8f511b922b647a88ac906f248c41b48ab9246248242cc9231215215e49188aa8a7b253c29e476d92521db2427c9270ed91a6648786988c0f23dc303453d91be14f2267c8c7099d20ee46284ce88db22ec2364837917a11b2225c8b7089507ae42c81ea906b215c0f54199909e066204cc83b013101ee41b807a906320c403d4817906a01ea001c8170005206640c8002966f0fa462e4aad86d62ab22f4c045166d16162c285e895c32d745704b9f80163052458c48b11612dae1ef8bb0811302245d14b2187ca2c8259ecb6b16792a861f28aa08b0b0bc42c24b9b8d12325231bc67b0c6d13be1ef84ee96e314ac5f94b138cca2fb2565c30f173d22be3428ba68e3b01745894237807e08da085c03d021508e601f8238899f0f6c267460787ba181a383c48b0e0d12a624284a887f30f5c1fc470589161c12384c48b0e1116ce24485b28b5f12242d745b1891216c21fdc3d707f50fde1eb83f6809b00ec02644198082106220bc041082d10560208414894f121425344ab890a12aa086c03d0219124e24988ae897f0c3c5cd440b87be102a246c48d097d12f624684bc8983123426044bb891a12ea08ac04502291726249871c8483011c12044918922172226ec3e309b910361ef840c8e3f124c38f461587ca18522e3c4910b8d10861f08420883b0f8420e472189261c8220fc3e1083d25061648c9a91ab05dc607487d892a1cda011c02311aa21f2499c6fb0bfa192a43ec35d177e15ac06d887c919b19b4502488198b21ef243ec33f13c231bc4a0894b128a250c44a8933125e21f44668c9309da07fc652861d07ce19844fa88810c7a017436e89e9126319d44fc48d580462d5c19f83c9074a0e9c1d489ed1332022c4fe83810ad6036c02b87910f7a25044a5894512862254499892f10fa2334440c78d196219845658322901f1e2420d86568ea7106c62f45858ff22352160c7710c75072e407800280472d5c034833f13da1ed40e583c907120f4c19f827912ca27944f082ff06d2008c4f9880313f21e5c4f38c0b13ea088416089e90b0a24b4498894f126622044a283490f76096c35482a0858314b45b8402386d21e5c17f855d18de24fc4a0894b128a253c4a1889512662204497887d119a0d2c1a4812b0046033c0c141cb87920cfc5b089e700d6072c3a98c6701c603bc1604ca384d60a82443c59d0fdd202e44a888688b3253c44042c18fda326411083d30e9a11cc00b84590dd9084605282c083c71da431140238aba324c62d84ed0f1a078c264861d0046000c108880b1276216a563c94f158d1d4e03581cb054a038c0778752908f1ec41ac4811821e136c06643b78272000c4088846876b0edc04383b49163112c38288b1127a244a634caed1259319e0c28353053d31962ce851098ab11f423f82a497fb31543de4b6795261ee25b1c47108fa1d6a5adc6690f191d4e13480168b371b7431e40698b3601a45ad45e98ea62352226c2f107a507d60fb81f50f050d761c08369133501a6226835d0a9a137c3da8b5719720cfc03489e118de25044a1892f13d2161417483d28b0b200c4fc81798cea1e32034c9ed12ce1ed426f8cb9063205e417483c907a62d842f485e500ae1fb4094812700d22d9a0bcc9ed12ce279c2c2826d0f6205e45b183c907a62d842f487ec96c70b841778b6116c516b62d685ab1605253645a84e4889b166c2268b5a8ea71ebc1d482e70ff22fc409e835706b61dd41898c9b0fcd11365ab835d0f6a137c2268cad0b2a153419f89e912ce32e43a989e106d231bc4a08943125e1e3433a89f9194625344fe475385d20f241e983a916c2201403580570fda32643a9874d04b22a3410f8c6502fd2c6e2e884250a0523ee4c2859d0a25214603d81bf106224ec42845918f122b9a1aec59b16ae0d742c848d1810201fc1dd435d96b61ed426f88d10a5a32e418c833f17fa279c174805d02522c6c05d835d11f6040c004821f005a096412886870d02090416282a308fa1bb21aec05d05d205f407783c9002e0d741658bc28a332a4c3de45138a261dcc28c4ba58f221ef25b8c68718d12d9e05d81028b23166c5ad8b5705d216425b1c08b027a0d5c134829718ce05fa2c8c59b16ae23443da84df0b2232e41e4459185d216445b887b509be32e42268bad100a0f4a2c8c7b509be165465c8cad00fa0204177805900d602ac23885910a8a05fc07180ef002e0d7610981ed17862d8c14f435786ba1dec1ab48d180ba137c4688b6688ab0f9c24a8411087d113622684550b212d9e3da8cb9195a165417a868904ae09640f6804717b20f245ad8689174e))) (q (q (ReplayFast.packedGroup 6 0x367e24f85d49b3b11dc2074d9b97da1d843244d819b0218ca57ccaf909c9364e3cc8d929b3313142814cdd8d5633726cbc4d109ed365637d8bed0fbe1e645d34d938f362c0a6c8c0f1064d363e3b386489b1b183c3c14d8b8aee13e26c4c79b0fb1361e2018bf4948b129452246278ece189a6c2c75f0eaa0b0c3904d83882214226c0c0370815241648287369aff1aec3994d7d8f4e15dc3e64d7b8b4a1742482c9050c9135e6324890d121222dc4a985031aef1d8c69f4d7583a22dba6b9caa3151535c626284e70a062a8c46b4d6f8c422d7e5af84e49517131426f8a8a9adb1e9c3e64d6b861e30ea6b4caed1775359e36c87cb16d61ddc3194d65916e24326b1c223042a25aa6acc32918d60c441878d589ac3182432e4d5f8f0213e26aec6851731356e29584fa9ab310241ef4d0393c21e5c4fd436386c6340a162c2c503e609d25fbc2f717ed355e10e8bca9aab105445188b29aa712cc2224d5189f2353e01a840c9a9b031408a4d4b8eea1dfc340865692b7256c23b8a2c9a93132c2668a9a98ef03e463b4d47880218e43be84fa9a8b2fa457acaf50e65340e1ba837906f6270c4d9899b1a0208a410c896b1a06350e18883269a832aa44a387ba9a7f16943ec4d3d8f762bd43984d3b89da33541f48b029a7318843b384e49a6f266407d89209a6b268c07d88c69a671a445634b058e721ccc252849b160934c626d83110f0534be55b87bc9a5b25145ee84e49a5713242744d29831606542e94d2781f603a44944d25861218044274d23861613244274d218f2e0dbc5664d1f8bfe188268ec8b30c02204a68dc2f100453406192832d06220c3c680491186c60da44e246cb87361f6a225c6cb0896244268cc4c709c9345e37c87da9a2b159c35e87b89a27121424485d09a230c444904a5b87b60f5c272498994b628ec4c48b0299c31bdc3244c4399ae338435c889e94c31ccc39c82b91886129a52cca61002a002c00989229277296449d4d0f8db21f2252ecba314b9343650c86df14452e8e36c86e514bf297c00a800b0026005a52eca6f14ba1b7c00a800b1745342e4ed86d913ad34263d287a716b9341e4d786eb0dae2d72682c3a3074220ca681c0e91a0303ec4b54cff8372175a60ac739182a12944194cfd99ca0c144f24cfb8a9e174a67cc5a30ba533de242848b0e6d33d61f183e50f0525f645c880d1032225c184897d07f133ce24d855b0ba1119e273846709d133c634887d882cf059c273453d898e04d42ab8ceb0a7933be1ed83d709d133b637387ce99d7131c29984e699d3131c2a785a10a79339e0c6818f0fb933961ed83dd158d33463ce85a919a1305639c873309363052671c79d073a1bfc3ed4ce199ae18a41f9889e97a32f4431d4cdf84520cb266ec6b91165336e47685d299b31bec3ec4cd78d5617fc3114cd5898e153c2734cd38df21aac3994cd1873e1f72667c3ff0cf218ca579caf30e6533363d286d30f9d24ee005893a957f04c41a74a1994322afa665c395072e205a664c4a9101a22fa663cb49115133164678aa90c49330e37286d316b933063ce838f17752d764e78b5c997f1a6c2e44cb993da0054005801312412d2e5a58732818f031c3c14cb38f3a2eea658c22d182d32b63ce8bec99372eec4f84c958cae1974166871e95b71f6456d850298cf0b0c2e44c5d8a9e156c45c4c3f8942125c5d34c158df2227a607c60910ae22ac39c87370d521bd4319865707ce2fce208842c97db1bec3ed4bcd902e228c20b4bbf8bfa193251bc00b146d2ede0d281ad0a952ec637087d0974f16842d48b029483002c5204ba38026239a5bdc9cf0fa21f3436786df0f4e2d7600a80130016242a55fc0150026002c4874aab8d7630c2525c30f124529261888bb6948b126c58148678a26145402484d709b200541f142658006219c1324a418026005446e4a3d8836195c3be851094731aa439c4a37802a004c4b5493b802a24ea1dbc53b076d28ce12e8aaa9073121c41c8418945f0b6439c41a38c7218d423c840a8133018425080988187068c0618114945b1de427c4a2b80ae022a50ac2e90791211e13488470029279e3d9854a9393144c28a8789083d26de305878293430c5418984568607039c61f430186020c0c409499588fa11e427e493d8f6624f41ad498d809e02aa170c2e105de25ca4c3c5ff158d26063ba8b7a899f16842d288b9102a133c40c897d8c022b1a4bac147019925ce5b0808b027a0d5a32fc5450f66197c4b8c31306bd256e3bc84fa929f04a4090851f0229250e3c084fc8cbf1ecc22b893d062a0d7a32dc65b0ee2197a49ec14d08ad24ee009892892570f7c27e45858ff21612044c0830111005e4c78016924f261c49349239326248a490c9671241243e4b7890e9217258c4854929930228ca47bc98511ed23d64c688f491d3256c47448e79316239a46fc99511bd23764af88dc918f25e446344ef806a13ba22ec97d08b922f64bd88bc911700e444543e180920f821eac97307a9123e0238abe8843123c210441d891e107220fc48f083d23164be88c48833121c20c4417890e105a20ac487082910661ec8418882f0f6420b441587b2105222ec97508b9005600a845c8017002c22e40138026117200bca45002d249e51c80169247292400b492193ce005a487ca15002d242e4e4801691ef) (ReplayFast.packedGroup 6 0x1ee44a28ae90f1a19841294e93877a01a2748ce8f05e205f415282a903de3a4232fce8f05e205f41de865f054a09a4748c0e31241197e4b386e108fa1b444fd8cb90cbe15e413489ef124203a403489c09d1f0bc40be83bd01f603f401989c113de0aa43708e8d80d227ea729c2230659019e0e88067030d37a66f489fb0012001c0ac89e106da0da44d889c1045234dc1964de98ffe37a436f86cf19721e9c7294de98ffe1f44732857b19721e946f44e538af61f326f4c7ff0f9a1f2c6f48deb8af6378e3678cb89b830c3c193484d89b2213264bc3130c22084c64b4d5580ae0482267cce5099d298601f8a609a770f646aa414d801a053267bc55d0f221ef449f8aed1a7e304426285a50a0625145ee84e5129223cc58d8bbb05762f940c9848b007a174c2e88095102e228c20b8461106222fc37d84a8899f1224267497d87ae25f2275c4eb1a75298667b8a60960b33dc5824b3787ae2cda6ddc3d71ca530fe2448c3e948b122c6dd4485890a29122d6c4890b5914f63d0853c974f12245d34d558912355257dc37b15f5368633b8de2991f0f5c6474d79801236826a4c79b1b812e7e1ed8d48813306e404c48478626211a02ac055173d349e33d8d7898f70dbc63d4d0186da34020a6c7b3029930ce3338c32986f182461b4ce98f3633a2667c609199d20e6020883886071364181408980fe02225d8c6d91bd52e8e07f8d2694831b4c5d14a378ffe2ec24ddc9bb1481281e5038a368ca3011c3284dd7861a375a210c0490841107e024841e9aa714b46a94ce1898e132440c88a7117210546704e8b8176049a6e3c5fd098a104c1f6864d1b8e13a2744c77103453a1e3d08ac69d0b03d411183289d07067408a4e8184da0d7a73fc49f0cd610b273ec07f00ae04540934e7b87e208343124e7993962b6c4e94e1d88de1232287c50f0a1a10f249ec3a506be07bc13a414d829a0c54008800708b624f470e835e9cef19ac2098c11155e363c2834e758ee218d2705c2f31c1539ce37382a89ce30fb427444378a3610dc28a4d558b4a16846aa40558d0e0152737cab70f7139b634386329cd71aec16a873297a3102431d8bd10c1615dc2c4800a9ac319ec6b04e698da61f2a733c6bf14e12af64848953195917ee2fd8767157a18e220ec049083939962c787d09cc71e042884e6184121aec70b404f85e6013c12c4e5f87960f341718de495b719ac37d8ada804f00240138db9006a096431c82bf0c12090272ecbaf1959396e308823d0cb138467088950977f199c5df41bd894206f42eb4e5989421752627c6670bfa313a72bc4a10865395619b864c9ca70fac1f88a9a9ca300d42054e4f8f221f6241ac3050bfa08cc12f82030c9a20d44834e4d8a0e22dc3b646998dee098c34c4e4b87a60f2c1d58de49c9322dc4804e478f7e25145ee88fd1a7139161bf82090645390e3f387e5035a171a636c4d518da390610a822307c52bee2b281bb15f523fe27d84f907ce153431088ff0f81386627d84f908ee103257dc5d715f61f026b2c7610ec619346b285069a831adc6a08e188053094c01482569c4b38945fe4e3f86d20db44d74e3d8d7e2fa271dc2fb109d38e61138258863b157418e831f0f822f7c62d4e378aba16943c8894511e2254c3dc85d10e4e34fa71ac2150446237a5a2c30f168938ce1cd8cb29c631adc6a247358dea1cd2717c7a9061a0d6a716c99914920c9419382151a6d2e661128b989c570f0c57e4e2986f22e1a713c479081d38963b58e239c0e0c8a710c76b0645387e1cd8cac9c3b0b1c13a4e1b8d4209d270cc6b71c2f17f433186229c2b15340d885d29c2716946088aed17ca0cd45dd4e11956e2e1a707c30507360cea706c05d04b113ae1ed83d709d5382e02d825896d71b645b587cb0eee18ea328c651083d078e0f183229c1300ac2074e0790f621dc4108945110138162b58cbc9c07159457e437387020dcc5124c798f2231e26bcc609044e085c1f0865c95f32be42e84adb882616946bc87610ece2b6a700c2c7059607f261cc481187137fe1b5834a9bfb0054009800b08ba0c5c67a4ca38da2328a6fdcc590f7137e627487670c4137de11882509beb127c2e84d1d8bfe3472630cc61170d37ce2a985a10ba1323e647889707ed37c65488622833b04a40ce81249bdf0acc157864a9bdb08144094deb8cee2e826f4c58f0dbe1f3a6f2c1d11bc9379e17a82529bcb070c0454de38c121b7411086349a030dfc1c189c3133608946804de1839a0f4a6efc01d07f537166e287ba9bbb046c1944ddb83620f426ecc3e709ed375e187831112d52c3e3ee8b0f0ba52bce57987da9bab25445a48620998f1884663842c9ba708c40ff82529ba3073407981229b9f1dcc27d4dcd8aa21e543de4dcb871206c41e44dc98356045240fc81f0ba1371e42c88ce9b8b1d843104c5198a21f026e1c6210ec21ee26e0c4cb0b561bec2098ada9b7f0e541cb8b029b7b1ab43c987ba9b771bfc37c8b0298e313142ae8c7095fb2bf43de4db9804e00cc12a4db7893e19ac5e94db587d210b2482c66b08261bf4482410b815e042a6d9c66b082610c26d8c8f31636139240fc81f0a0536be33186fb189124ce33189329b5b1d846d5cb670f1936a607c8c6a9b4f10f46d2c3e70c412ed60d88bb49b4735942844da18c1a18e431a86e50815)) (q (ReplayFast.packedGroup 6 0x349e6938bb29d2f00ac2064e9589ee00d427c4d4f89ee13e45ca8d4e9d2718246668c948153028c05482569d23100427f44638ba6118c2ea4e61882639fa67fc4a519fd27b640c88a6939f073450a48c593da0cfc4e78b451666231472fc2231a2138b60678b1c9c470ba40114e018d6e19bc0be49718a3e25c242ec00310ba083a6f4c4130a0524f635f87ba82d324f41ad416582d205942e94dcb839a0f220b3c16502cd36463b18cd89aeb130c2824d3789aa0f8a688c0f50659340e1128d5c99470c346c84c9b819e32025dcc21d06592d2e28f8ad2956316945dd8dcb0ba527ce2fe8413156230ca4b8c0f91ab1234610b82130ddd112e35d8e610cc62d2a153cd7516c2397a0f8c1f11c2d0a76225800f04d20a744b88c990422084c46882a7027a2ee24b8c269053a27cc1ab444b853a09a40078009089600544f98970992f03c41964c65819e07ca631c06914352f061f689e8977b25443ed4bb988fa0612593caaf15da36bc66c841118c92a3629280c294ef2774423c33f13f50a760078009089601c414e884693fb08f464b49f3827a23460078c9905d62ee2441c9d9067e27da309ca7714ea0ee63c88bba853b09a4007800908960c4c038806b002a2d845e3861312e21ec40d283b91c020b3c14e86a6904b1bac36b80148e87276c5f689d88e1f326c4f946e38d6e18a207ec40301fa13ea2c2c7cb08fa1f32239cb27065511ae2bb85891971112e0a287b313422f021aac7a9199a1f3c3728cb886a731a45dd4299874a0d5a0f8c6fb169505de7168159149205dc1118c6e82ef0cb4192830f1a6d05d62048942804b0734012406d865a08541118a491241019e3ae84730ead009601282f10792019c01282f102ee259c4f68b6100d6061454681450dc61b4465c406782ee01b40c1812b004a061c03589e1146e27ec03389c106d20bfc68182f104f21c8c4b389ed13d6279438783d3079227f44018389034a27cc1a5808b110a116444182ab15d224fc4a887bb0b0a1f6c23585510d1e112c45881178cca1e32036c177004a28dc4fd806713820bc41de8967004607c2033c02505e205dc4b389ed022e01b46f4870f079223440d28067011605d414c82c7053d01b608b812b004a0bc465d806c822f00940bb8185030600b46378299064901b60bb8025146e27ec68189e112ce27b4387844d13fa200c4f98067019e03fc4f7855d174a2ff449f876b1049019e0c3806f194500964b389ed1a221f4c0128177022e061c04d806d0306019c17c83d3079223440a2814106a60d5465c89210c2607b43a387430d4d05f62ae8daa822f009417c815912ce27b45de89fb0e1e0f4c4fe880302fa27cc3c880cf136227041bf811701de03cc02b89f5168e27bc36282090cc215746318e22977b009417c8bbc9d1b19cc732c3ed1bf1391e0a281849c8b1574276402592ce27b401289e116c23742012c9ed12ce1c3c4fe8025019e26c40ac879d05ea0f4c3ff880313f627cc1b6811713ea2e1c4a58ad51c8a05f44e04e4585fe391208bc0cf0d0a038c07780f3124227bc10b81ed0aba33dc5fe825300ba045c08e89f1098608f420f8e890a2d00964d8817712ce27b40c38183004a120423a8e6513f61c3c74689e11c8e0db44fe896713da2fc404583c9059e1d64330868513ea32945c34e8f95d21e32746cb61027a2fc41e44e658ffe3992725c21b065500960bb818700ee392c4f6896701162fc40bb8187004a00bc1e482cb04a1392e0bb81831c8f06946e8c2f5079134464fe870f8ff2392c38781c317e1328e1938c6f861e34420bdc7dd05761f620bbc17b138205dc637830f0622394c4904c6f82ee05ec19389c0957701ec48b4a2b861a0c9a138c3a504e20d624b9c22312411c3e1e983cd05f22eb232fc6c507da391a2c2c96713da31bc5d2858513c105ee0e68c8b02f60ef44b389ed00d227bc55d865f0e1e0da41bf89e113620bc4368826d054a01ac4b9470f8cbe05ec1de806913de1fe44fe8791100627cc0e681770a9a1ef449f8aed12ce27b417a83c907122eec4f8851f1ba204a40d48a2a8cbf05ec1de806913de2aec2c587f913fa1e4440189f3039a05dc2a6808105ce197c3de893f08b22bb41e48389074a2eec4f089f105fe147c1a58dd1025204ac088805102fe248403b82131945197e387808112ce27b41b4837f13c226c43d88b6104e20d64368877f0d4d07ce5518ab71bf505ee0bd89fa82ef05dc4e083bd02f627ec03481f181e627ba0bdc7ff0af6163c32f817b0f9505de0bb80fb01d2248418781ef064905f607d80e902fa24820bbc17701f603a4490815902fb0c3c716417b8f4a32e20bbc2f5138205f44d88177019e15340f8817b13de163407e80eb09ea2aec4fd89210c2625c44f081f313ea1b3431d41f386fe1b1410481f292e31ec44b8417b877a05ec74645858b0a27f26f5c6cd0c6905ee0bd8bbc83e305ec0f88bbd13f507c64e083bd03e22aec03489ee9577162c2bc8cb883e327040678177006607fc2a681f113c2324c43b894518dd07c63d8835f03e20c54490465f88fa37aa0f9c797157505f60be80cf0a9a0bc4747865f13c23a4435486e113f6340c0f9829f03fe0a644e083691577324c55d87be853303a410c892083e711f43688cb90af227bc37089fb0d520bc42a682991d262704074892103e6) (ReplayFast.packedGroup 6 0x320c4f4406d86862704078806c9c5b3d547168f5b86823d62716c55f13c627ec0dd8eeb06860dec29289c118f227a44a2894917ba2ba4479878d0bae19cc21589f51c5a2cd27abc0cf06593d567aa8f571eb30cfc7a54f5786823d5264bc21d192d3d564f189fb13321e441a189c101e20cb410e8225136227d41bc86c519ee05f44f886730a4a27a2517c6710d76127c5174b998c122e62624c66518913d3e1a08a1a911f2d1459989291e023442328c88f0ca23d2e4e28ed7968a2ccc72f890e9a5719cc3c6465186821942655c8210ed92ab62af88e8912303546954489891612243ef488f867e1942225c6fb089522361138f4a9097087c10989208ca3278c4f789671dae3af44e08f4d02ee3cac4f081bb0abe1e74587859d0b4a27c47a989730ca221264d88f4f151d19467a68f2b02ee06ec2af89e10f3a2c3c2d289f10b5216741b0888d13ea19441e3888f11222ba4479878d0bae19843398665092a27a465589f68ca3259c7a989730abe06ec4f589e512ca0b4416982d905ae27e441888bf0ca231bc490832903be033c556884b10922f744778b35184e175c1f984a88ca30144742825904a2398c34486509ea7039426c8111024a01744e4488d9e9a3cac0bb81bb13c21e7458785a513e216741b082251ea60f1c446888f11222bb457488f30fb61e342eb86610e5627e436c8d5d1cea1dfc306884d1d0a24827a9c2d105b227e436c86851aba39d431e82590c1a213401589209daf3b5c4d88ebd13823d46547821d1e9f34446374ed793c627944b28ebd138205dc0dd855f06ee3d3479589e10f3a2c3c2d289f10a4a27a476b89f50ce60fb43c6892d127224bc49b8aed11262d2447987db078e2f9c2eb82d3187d3b5e0bb8377037608947a783c7111e224457488f30f1a306c33689f91dae27da7a7c22505a20b644fc86851aba09643bf811d06513d361868b45064e3a14072892082ef05dc4cc4973842a25ca7a5c21712413d26793832c9e8f16946fa4f45948e1e446724f3b86b23cec1af4f438c220c4c575449d890a1c144588919093a206a7a0c4050c793c8637d8f209b6b20e46da4f3f948a364c3ed410d898a13240864f3d81ea005a79dc1a502a13ce61938359064a039407a81ef1241337e07a8cde9c57044c2894ab3862a2aca697c6cf12750f163c883c5077e38aa1e2c79116722c3c4a883c51a5d2eae10c8baa9e6f2cf401b84409cc71dd47314eb18aee3ac20b0c16109c93b9e18687a91dce0c9a79ac0cf14553bae4fd89f10f223baa799c031081927b64f684169e631e4468a8a449ddf05147774f2f83fe189278bc0931e2d3cb61fa84e49e570e4c1c789e09e530fb45b94f279c3200dc27d4f2580ba014402180f9065208541128d371c313c8e07c812506523a1402282151c820f7c27d4f21955e2bb4325876119b136466c885049dfb3bf43c64f1f80ba100434384409e3b010c0924c7381e631ca78cc6891e312b8e571864c9e37182c3534da3989e104c6d14f19896e110a6fec5771bf9064e0c9850489bb152426e4f17812e175278ac759092a175a789c5a119f53c4665287bc9e1f244c3834f0d8426094416f82eb011539e673c89da9e172b6c00b4f09842a088c4934f078396217c11b4f05842a088c4874f038cca3292780c215044624a277fc215044623da77ec8f3126d3bee07a83289d1f19b4747492b87c624aa77cc1670ba52d7e2fe83ed16be1892747ce8f12a52ef63018701109e2ef277bc3d907b628d42d285029deb14ac4e54ef3807a01042844af580862bd2778c6df16b93bbe2bd81829ddb039407a890e9dd71694701c1bb06f6380a774c5a517c93b9e07280f519e93b962af80db19793b8e496878c9dc303bc4854e59837239625e6c5a51b31121e2438bcc930700f40208b91130530de23b8c369dbf0fb45a48aa3129a309a61bcbb10db2102c01b8c369dbb1ea43e54db1898a25444ab8aa3116e36c276dc7911c053b660a0817e9daf1b6461b4ed58652088c70c4ed38af2162c5ae4d8d8f4a3632768c0ed020233d275ec34313c510be217809100992cb659687cb0f9a1b4c4d88ebd06fa26625fac40917e93b3e0ea81c501153b3627d8ecb80563862764c1ad07653b1e0888124973b08845ce4b8f8a3e2e3a762c1230252044c02b808a9d87002c009801511cd000e3848003122d3b06373863a95eb0164045489795ea1eea44ac417112a225a75fc0cf09fd3af62bd858f19713aee369863a9d6316247584eb99d7229bc3398a549d7319d43378a529d6f3ab431c4eb586ce26b2759c00b0026005447b4eb18026002c00a89269d5f12a42e84ead8812101c755c45d1d53004c00a83de9d4f18343c14ea5880e1ba431e4ea3896e2b82750c015118d343651186cf1a193a7e02280490a2d3a7634d845c9d37182411086389d3303242a54dfd8b122862462c8eb0b650a9e46282a6853b231414e4a99918a2a62412c8c510492f464628bd096d723145b54de5918a37f26b3c8c51bc931364628d6697ef23145fb400b918a002a009c8c500252fc64628c4c90cf231443342e1918a0b8200ac8c5002908464628210978f23145e34bad918a2eb22f4c8c50bd12d864628bf0954323145504a7d918a29f24dfc8c516c1022e462808a936b182431a4375937e28941bf89b486e70dcc4d683751339)))) (q (q (q (ReplayFast.packedGroup 6 0x320c2628161133206dc32887fd02da088c4b98e2701ca3d543af416d80ba14b433f825904aa2fdc0ce80f502d906de3c88d4482c3073c078812882ab04ac797867f13ca27ac4b283bd14f231543e984230ce60fb43c6892d125e11645768aa316922adc0db86510ffa3d340bb83b513c205643ce83610fb61f740b086f50b3a27dc354875719062fdc2918789109a071c08981af139215240aa41b78f2238a4435412b877a29e462a812b152e14b4340805d036e0894304871d0c7208fc2028a7d02da04a20dbc12b152e1c8c26f89e513d6259462a89f514fe3d340bb89e10f3a0d844928c83191a16ac49689390d561ae457688930fb61f7467187290b5a06dc1e3492580ba1a04296841b167a3cdc68845ab8f3a1314646892d125e11645768aa316921f6c3ee81610df216ac1f983f512fa0c2c098834a90731e2451e412b89be27944f589650c7e315421186750f1a24b4497845915da2adc49286511e9a05dc4f0879d06c21f742ce883913ea089433d8609078a18d40d184790da63a1465c82fb0ef61e042b9834b0256152a41cc6750f1a24b4576879d0fba1f6c6718361126e22b44978b49154624e4449845907da27dc0b087290e4e0f1c2168ce7036e20e20b0c6211bf21da43b38161069527de55184c51676355c2d584e501b2034c2b48d1c924b1e44492886b90d626c464b8998877f017c4fb83bf170527de1a089f6877f0ef453c8c551db23cbc5478225077e2a5c296805d1e56108455043bf98aa3cbc11283bf0ca21a141a08d22877f1ff41df4d238f220d8c336878d125e2adc43587bb13321aa40788eba951f3b6479783bd14f231543e984df151e348c54b8d850ca13cbe1a089f89b0b0174296868909662a843fe8d5308423cac1118e27081e114c6c24f2b8d1201742968f2b04a9348e5478a9718aa3b641a08d229e57096415f8bf714fa38ee08981269a4701744fc89f50d1217f43328b971aa626c41f38e290d8a2de2547c423083e0d0462a896513d627944fa8f4d02ee19b43c685fd07da2784496892f0f3a348c5768aa316921f6c3ee8f2918661c042ce81ff1aae320c2918e63151e0ca44d880cf0406082c363853d1535355e5a48aa3098a38ec6ab4ee19ea226c276cc3411e9a27843ce8cf09d17015c0944d7f85b235fa718c0e31dc1310662089389b8f1ddc3088e8519e9355e2628b3b09ca033c06c80d30ad2155c1948d1d1e5d35162b58d2d10d533c65f68c6916b52c962b483f309c92b361bb81b705ae0f1a550c689164924961bc8e3c90d70dec56647bd87b20f7432443c3898a37a21dfc6d9154235721cbc6671b8d017e02f8393072b0d0c4e041e98df6198c718416d92ce08fc11e8a7d1d162482099c6bf016f1bec6a2405f87260e2402f8f2b13f60c343d48f3880bf355c1df83c1072631543c88f2b12ca27ac4f280b703fe08944b989f5015a03945c386c5129621ac436805f051a04cc4cc81cf1db104ce3c88397072a15ac031806500c2332c409860104c207a458184c7124902de795830d077e0f0c194839313ca27ac4b28791072e0e5462a85cb019e03c407a80e5133224842b581df0f7a24fc4a5894515da208c5ee817302da32f4031806500c2332c40d881311d6132409980b7160616bc67889249eeb088c4744d5787263cac6ab89b091bb087410a822311b93dce018840a9eaf2a8c7ab84ec86c72f2c1b14c558fa60ef40364b638dba1d7a215c42b0f712ae662a847f16c60b2455c4f698b1e3da27b8c31111b93dbe18683589d5f206c5d388c31d5d3db615b864a9ed71bd43ac4f698dca1f3a7b3c82f118530de2648ac6850b0a140b54bb19a1e30dc5d84f65898e132409c426d8dae09b41504e478af6391a7b1c3f309d93d8630586349ebf1bac3e74f5d8f3616843ee4f55833a2fda513c0f5045a0cb2036c06d144d38d65a28b331c6a344446f4f2581ca03d446f4f2381ee2c8275dc6351cab1dfc1944d9b8df62abc5768d9a9c9b104c33385fd109e39344838e549d3f0c4407283289b172ccc4934a1f8c163aea036ca1f00da3b5c0368b5897330cfc4e2470f89a6362a1e2c67b0c7101b60368b9917063a7c1a080f912ce27ec4f8870f18da169429584f90a9a0f12701cb45136b088c491470f93f627c44f487910b4a380c4cc8f2319463cac387895112a63a3c55b8ae913ee2fa43c686a90cc219cc4fa822513693c8e51583629d3f03e428f84d109f60cb41938af1168a088c3ba8e9f07bd330607c8f251e4613546ba4b99868601b46608b8306822e627a9cf251e453b560068f529aeb0ca41128ed4973303e47a681771e5627840dd879d1eaa27c438785a51732255c587805d162a22dc2a681051aea13e27aac0f909a213e42a68f4d13c21e740bb81bb1e56259c587859d1ea625cc1964f4f8aee330a660c06d0686147c2958341173327044f889e91e9a16940bb89e1037633044ab89531d1e23cc57489f71b3e27e45cc8d2b13e92e6633f8b989dd727e44f88adb13d135466a88d9680db01b4716cf4f13dd320e1a089f08ca30d044fd442b88562512313c2cb06b110ae47e8bdd0c4e1392036c6511c5a01b47ac8e2d068201b64b389e313f61e442ae8343138201b44cc81bb06f6380c7758c790b3a25144a48f5317ba2ba447989730f1a175c1968661092a033c27683e70856) (ReplayFast.packedGroup 6 0x26142958979124e259c5868327065a1dec6eb897b0f1a24b44978aed156e31ec4c98e3311be3e442bb8f910fea2f3c2c48e9d1c853e66312898a9f2f003c002800d11be29ec7c8497b8ce608944c54039926e23cc4978b4912f600e435d8a8514fa188a7c8c7f50f993c7633083e7081a188434085fd110523ee4b38f95001e00340028f911252249c02480470086011453c81271e3a06c40e680cf11d2157c47d878d0cc2095412b822505ea2cf475c48fb809201144978937154623cc65e88fb0ba53e467c889671f2b0cfc4b14f93931619bc4c74f9181f23c727c7ce19079a0bcc4df4f8d8f2e24f271ec37f1c793cf627884f5025137ee2ae8b7c86431e344978ab716922a8c2ae86b71bf636b419087c09bf7157435b8dfa9bdb205c6f68b029cb3127c6f98f470b4a158c2ea8e59036a291479e87369d8308847604f1f8a563c7a7c5c08f10dd37b66f68cd69f07157c7c142ef87a60f3417789be91eb0f341e982f9137d220e47a88829c73014471c4f8989a2147c27c4881910224ba7c3c7f11725348e3ca85510f712c1e3ce8b06927b0db449e449d8fae1be42e985d50aa2127246ac0cf1c090e9e1868a2b17960e9c46a8d2302d123d65998b451cbe23d27c2c30d18753e0e0da85d2852b0a5415e82749f03033c4354dc586f21b146e2412b81ea04ac21e4be1873e2f8214cc29903093dfe07981868ce31adc33886209efb00841fc4dad9b5a188a7bdc05d0d020952611c60918453d063438f4082af151c0ab4031806211ec2074f7785fe1e74563404f844e013a75ac4d90222145a754c5651ee53956204822d1caa18ea70cc3d3079607544df4a338f3a0d2c5f1812f026228ca708ce11077135d670c84fb000e3dda352c4cd09962e7c6dd86a496eb0c440768d7487fb100c1fe8ea889ef2dd43438f1f1802085c1f0435d89ee0d7475a44f793ba0dbc4cb445d88ba0054005801307be0f8c27b4f798ee633d26c8cc1115da3642365c79d0d9506662d3812f0a122b640cc4cc5998a30a243cc87906453dde0158e829ee71afc7b5c3830f8134de3c986b10f71230644d88c091032a8c55b888097472e8c4d34c03896e1d72539c609180629cc60082171a6d3d8e2d285089bab0e7c1a581910fb9359e642878c96d71ffc5b546f78dee375214ccd6704ce0a62371c66f0dc52a465488628856b0e741a482b50fb53d367a68b589ec3114422d86ee9eab1ea43e64f5188a2116c3794f4d81da3c12117c0070022043c11780e5024107c635d81f093db13145f28503020e27b279fc5050a0604242434f3d8fb21f7c1588d929e7315947884b638d0a2d8a799c007005a045443548d98cfe2362741ce8302493c760228f1c843708b410d83e29e5f03e429481289e57089434282588a3314645ad4f23882619b43264abb8932128c244448b89162aec3834eab87b20f6c2834e7f8db61d7a6f1c6d51ec128fe7568de294530f641eb8a291cfe28fa733c2d91afe399c3994ded841a37b2271c55b0a9e138c7554d259a4a0fe25a0c7f116813c365488c329db70f9c330843e886f146c21b841e94df156c7b14a5d85fa0bfc4f04a41948229743678a6e9db3067c1d945b1832a16c275dc8dd06493ac65ca86e517413abe334864a8d471a8c16485c899eb11740098cf49d5729f431243098612097c5f14d238f62348a740c7b11d013a8623d8f729b03360431a4e9b9ed61f625c0c05f1701389e3448e269d0b2ccc5a28e85194603c46704e8593363dd45e54e31843a12fc5998f3d065934662aa8d189c531a243ae4e2780ba2e5a6f5ce9509ee0ff475543618cc60d825f0c79d025e16a45f08dfe8d933d0c3644d238d420d7a575c7790f4a1e9c69146c995d60c541f046b58d921ad445c49b78f6226da630c20918c1378e36d86329bab180c32440eb846224ca020c0eb09f100ee020803b0861371e5788101124503ae27b8e9501d60f7a6c3c30d188936163eb864a9aaf0cb4192830f174531863628c609a8f182c6f54b7588021a1c5ba8f231a8d35563d487ce9aa71bec33586489a8b00dc1ef4d239d5a13da68ec6df1bc5209641287ce9a2701747664a538cda19945294a3b808200fc32646a58d86188230aca010f3a33f21eec3d707ba28ec337862483f71a940fd861489bb032c26e4cf58016005467a4a0f941e26ca670cd630659325e35487ce990703d46eb4c5583c221722d5c5ab135d31367a689c08a9319ec2a44a0f8cc219a43378a0f0a9228322d5c6610cd219bc2d54bed968a3dd25dec4c519c12e763cc8bbc96bf199c5af46998d5e1a623a9c6810ea52cee3ff8c4c9543344c757448989123cfa24ec48b09392a3e3b88dc683e3198c0f84a7f87023b6a53ec3dd1a3927ce33389f28d331e7c34c4027844e009a51ec00f1e191d4e2928752878b18241e244878082121a4fbc52b1b0d276602d8f18924b19ec74d486b83aa3552394c0f11c611aae2bf8eb08b5b11ec79945ab93ae27642a4c60917390efe66187ce876b03d4072892286c32fb42fe8dd4839f1ba436a8b5c836f004c0058ea082db0f5c1ee862082c323ac2d741558ece192a095cb95081d017e02f83bf17060d041de8a7918aa137c0958f2f0cfe0554112860902da34440d1415582563cbc33f83bd14f2315426f89f502aa2a5c296805d09662a846a9841b07ce)) (q (ReplayFast.packedGroup 6 0x27522fcc5f913a9075e0eb89d483b7076c4ea41c7838e27520e4c1c913a916d62da89d48aeb15d44ea45738ae627522f6c5ed13a915c62b889d48bcf179c4ea41d983b2275228ec51d13a9148e29189d48a4314844ea452d8a5a27522efc5df13a917ae2f589d48bc7178c4ea44b9897227522f0c5e113a912d625a89d4896712cc4ea45dd8bba27522edc5db13a916ee2dd89d48b7b16f44ea45b78b6e27522dcc5b913a912be25789d48afb15f44ea45838b0627523fbc7f713a916062c089d48b0f161c4ea45d98bb22752401c80313a917962f289d48a5314a44ea457f8afe27523fec7fd13a91fce3f989d48ff71fec4ea41d383a62752400c80113a9149e29389d497ff19fc5ff406d8fe21ff403647858dca1e12441c65d11053b163ff8e408d571de43d287a70d553ac633d841b0c1d3a761108a7893d70cfc4f54e9385ea321a590c4970ac2175a175c4010a562c8216fc2eb05be022a6f3c2cd048123063448e0c894f085411e86791bcd0fde23083f71182129a6f8c7611be21e32745c23d14d924f63cb893d15272a4c0bc4e5b8d0e305a724c1d51d1537de0288df69c87028c0944e4185ea319a630c37f0cca17f46304e2385761c1a70cc47708e21112170c60d07c90a660418782852f0b845d88297027a0a6232fc56b0cbd13ce27983289bd7010c59d4d8b88363ad2620c4210fc92d9616c8c410f1927565b289d5168a37ac5b289d501ea362a6f5cb6513aa0c9c19683111e111aae3558dea9b4319e43ff82f50d9e19fc3ab44f78a5613da63fc7ff18fd220e2958882876f26fc1ad426585fe037406d80d504ca0edc1a845fb8ed224bc551893915aa0c8c0ff85fa86cf0d9c1914d8d866e193a6b0c89101ba29f26acc0f91f11352e2098b911c9230ca6a2c38118f1349e1778c67038a2ec200bcb33002d333e17987ec971328445c48cce853b0044134829d1e75346e268867b0f05333e65f8c47164532fe1898315002d2e264fc80f714562e2264ac5890aee297a002c0051a3531ee0028f8e85df001417748f5800a23d214cc0050531220e00288828437001410d43fd800a0ff2636c0051a8913de00284f698cf001470c4c23800a388a020c0050081262e002898a98270014636492b800a24aa607c0051dcd2fe60028ece97ef00147624bf1800a3b42153c005054d25c600289709533001454c4bcf800a39025e3c00517ed2ece0028d58934300144d04bb1800a2fc21efc00507bd0f9600283e488af001422b4b6d800a2db2544c00515110f8e00283e285c30014170444f800a113a4e4c0051391008e0028022842300141084bad800a2f1a5d0c0051759124e002849296c300145b049bf800a26fa590c0051641022e002808a97130cfc4ed4b23996e276a519c36b14652c6611e865695cf278c012c999004a27e2547c5a919ce174a539c005077a113c22b8a890fa601b45c085cb0a521aac22e48778ad6036c1c08a73064621ec43b8821128a31643df4a738eca1dac62b463f8c7e319a0fdc63f03f51a8e31f86a2910729cc44148d991b2220a53ccc23110529b67bd8882945318fc65f44378c7e10da4fec63f1451264e75888828d931b2444145918b22220a41cc8391105263e72d888293172a3c44145498a92220a1e2c3c5110526167a1888292f72ec444149799b1a220a4b7cae71105249649288828ea71d4c44149679a4e220a4b1ce9311051d0e31f874292bf27f444149279ac2220a47dcda11105203e407888291bf3254441478b9742220a3c4cd4b11051e1666788828e43303c44146378c6e220a38dcbf911051c5e5d988828e27304c44147119712220a11fc23f1105195632a8882847b08f4441441b8836220a385c71311051a2e38d88828d031c5c441467f8e16220a308c611110519f63c288828cf71e2444146798cfe220a33bc67b1105197634088828cb719e444146598cfa220a247c63f091d172631f85c8848318fc12046578cb6220a329c6591105183e32e88828c13195c441451b8c7e29b2210c7111105107e3298882810b183c44140838c12220a03ec63f0841012631f8720808f18fc34540458c7e107a021c677110500e631f878a801f0bd4342875e800b259c7ca8967068201f40428083000a2c8c01c804312de0764797400592ce0d040028985007225bc02180450a462c62002c00514f1003623a848c800b0c640078005001a01244978aa3008e390c47440499f261e32023c03903b2010c0228121019e1314042808309ce38142a689931f2e20043e98f5507760f3201cc9670092011c021800f000a0114006892711f625ec4948e9d0abe3e641f38a79067e3e4c4b1878d165e24b4497893712be2bb45518ab711e6146c4c2852f197a1c7406780d30042262c090832d036207fc2eb8a83007212544c78689087d146e0078005001a249c0ac89290a4a25e41f6898b18761dd43c08dd718f6264c007800d000a259c02480450a36167458388df1f2e2f3c2df847d0b253e6653c800f001a00144bd8929124e3a742af8967067e258c7c9878d125e2a8c5a48b3509ca033c3b3832d163a07fc7cc4f9392ce0cfc4b180470086198412b825505ea08947c94e9d94f20014006800f11d2259c19f8e43839a010c00780450e5204824bdc9671f2a29e4002800d001e03e402180450242073447488fb0a3e) (ReplayFast.packedGroup 6 0x2ea27cac6c70d663e5240cc67307da188473286291a3e1d9c300801f01a6139440c85570ad220c27cccc9b0c513e5e5518b4909ca13b426384c901b222d47cac203153534e65518b491a713e4631080d901a629f27c7c8331e1d3e2e112800900a238e412a82e504813dfe2bf87c89cd301b47344a279ad62ccc51389288eab18cc23787549ed316dc6204b9f88c22e7a785c1c90b7617da767c1ed0482095a570c68905ea2b82765c1d907a52a561b68a949d6f17cc23885f69cb3160c3e44e1b86da282214ac20b07e218920cdc1891531022618683cb079a2a64044819b0f620d5c5e58b45052938261d68ba11532076c1e94dfd826204d454d4ded87960f340e48a989bd70aa4150809d1abb067c6ae46ed88a2116c3764dbf8392076c0454dbb98d21f626cac06d1a1d34be36f8d2e9b2723c42e840558106089433b871d00aa068a6b0c4b308853576163808a9a0b1a246f54cdd978e1d72177c2ef0796076c4df4cd98ae6160c468452181f23c9c0948ecb18d510ee25986590a42106c666843b0bf2110c6578e08999b200c0ed81c91d9d332e6a38eb6914b229448b4c418cfa3102664c06d199a3da40094c9582a23cec0438e1a98bb026c128489b913610da36bc7a31f2109ae13586d70541310e1a1817782ee270261cc57d0ae232e23e1cf89159e3a0a0aac6f50c1101b603687c302aa08945ac47c394f61f0c5c048bd917a3582612c8bd1cb1305645e8dec8d4b22f43524bbd917a3372519c8bd14652e7e45e8cc889c722f427146b5917a1ad254dc8bd15352dae45e8dbe966f22f46c94a7d917a29f2428c8bd10a12c0e45e8bbc90df22f443749cd917a36ea4dec8bd18b926ee45e8d94937322f45cf44eb917a13aa4bec8bd1829258e45e8cca926322f468248b9917a2c0a459c8bd12f9227e45e8c42901b22f44064815917a2052419c8bd113d20c645e88b8903722f440d4817917a20ca03dc8bd00f51dbe45e8830886f22f445943ff917a205a1b2c8bd166d080625785f880db2dac03681550f4e1e9400989bb16b901b65b58a7b0f521e3c03689c30402198433b86850f1a26e449642018f52270c4de89cd14f61e8c3c7876f0eee18cc1f3847707fe1f444e587ff13b619d424f878d125a24dc57688ad085a10441b2896280db26f43bb82010f1a0cfc330863308ee0ffc3e889e900da24c2100c9bd139a29ec0aa8227042e113c3e1878f0ede1de43bb892d15da309421b863308f611dc10044378cee1a1c3428cb719b20cfc2ce8eeb022210da612c7a914ba05540ff893915aa0cfc11087a917920c8a4e6c80113992dae1128154937b05543d389bd044a330a4dec1550f4e1e94372801313770cfc4464155986a05543d38777198618d433b8c3502aa1e9c3bb8cc314f618d4330878d125a1ea44e1878f0d0a26e657683658e860e6c4e04155917a32541de8a7b0f521ddc0aa8b6b13761b9461c863b0c6a0f9c1ff84770cc21f444008dfd184a0d944ae89bd1372127c3c6892d126e24d457688ad1156334467184330cee1bec7c58736984b198450289b314221e3449a88ab0cee127c37d8db705061cda4ddc7a70f4a1ea43bb8013002a002c50383df06ca18ec37389ba82ab1e9c3d28155073b0cfc65c4155992a1f0c3bb86e5187218ec23b81550403033c19f8c251efd05563d48a5d0eee1b9431d833f1e1618d433083e70f8629ec3d4878f13c227944f789b11aba29e44fc8b5b19e21bec4968939125e0e745578ad515460c8c44884e9040e08046c581549eff266406d89ee9e171ddc3728c39192a37f617482a8992b1f0c53d8b810eee357453d87a70f4a1ea43c78a190dca29e44ff8a2313c62bae1cd8cf091a328640098015001629ca3e1c7c31f1e1f0c3d287a71d5a1ddc7bf86328f871e943d38ead0f461dbc3bb87c30c6618e460086e50db21f14468801307c22bac4b147c38f4a1e9c75687770cee1a143e1863b0dca1f1400a800b15d51f0e34286770f4a1e9c53d8227042e092c575858900261f0c5398dfc8f871a1433b8a7b15d61e943c787c3192a0f2c1c48cf095d71e943d38ead14f61de457584fd0a52147c0738f0b11ed3e4e5768e329f1f1e943d38ead0ef23e4c27e8589002600540058f8e9f271ddc3d287a71d5a3dfc31d80e7042e1ddc3d287a71d5a3dfc31d80331f1f1a1c4634f7f8f4a1e9c37287c5002600540058aeb1ef714ac4634f4386de3c42797c2f507951bf637e82d50e6d22062ae88810f1910ee20d852108753c261128e9e9aa31d74123865693d713446a840a78be6029c2f749cd8b061f4245ec9eb139a2d145998e5f11793c1e2bf85ef09661b6439f8d4f0ee61f926f5c4b30ebd237e6f5808318762c7433b8b450eea0c440138a8911bd3b9e2dc87e486bb0d74768c57f0f993b3e0458b610e161d72749c52d03b217e20ccc1b5033100161de8004856b1e7415a4dd58f3a3752611c3bd1845362e01f8f06947f114451f4ccf839a3dfa4eac6891d2520162928d8a8d570754667435d8a4e1aaa1a2c34506b901b63ff806c8b97172c402452f8b9614ba0eec5cb03b9165e2e585968b27172c2c948078b96201a404c5cb101112f62e584bc8983172c26044bb8b9612ea248c5cb0921171e2e585c68b2b172c2ca45f78bee27522f8c5f113a917d62fa89d48be717cc4ea45ef8bde))) (q (q (ReplayFast.packedGroup 6 0x384c1e18e3307722fbc309878f1426289452b82f50d122754186805d03da0904247862684ab025412a8331898a01042d28bbb12a2255c45b8be5179a0cc4320884e812b054c26280410b4a14041a988c911da24b43c68b5b0cda1994207895112ae22dc77b8be5179a0cc43208b9d109e1e743cd8e850abe13942e885d3012a2e7a207c4c50b4a38cc5dd87df1d0a1e6c3cc87030c86157c7c18d71103e13942e980cf012a118458e898886a7054c26280410b4a14046088aed1c263bdc7798be5179a38cc3ef81091d0a1c0c321855f0f1a24bc49b8aa311e613942e885d3012a118459b415380820cfc1a089c502a624b45768e3317de270c1a8cec513b5054e3c68b5b0cc219b433289db1a16272c08fc2f513aa1ffc3ab805d03da379a020c33f0682010426f8153138a0d444ee83531396047c496878d1a5619d44eb89db00da1ffc4bd411f867e054c1a989cb068201041a889dd138a2bb471989c31d8a276c33a811f0f190d4e19f8153068201041a889dd138a271c2d2842300ba19741a9879d0f361e644e18ec513b6103c6088aed17ca2f343ef81050822105c37a8657114208fc4198bf90ab633cc09088ef019e2a8c65e440f867e054c1a0804106a227744e283530f3a270c76289db0f321e6c3c7865d00ba108c4e385a511da24b4679878d191a20cc2d589d7114209e43c284171b322b644a987df0e5617442ea854d0abe06c41df89971dde391c013872900ee0bcc0f64353867e054c32e805d08460d04020835113ba27144e384c50b4a1f4c5dd8e1312a2255c46488ed125a22dc3c68be5179a04141988411082e213c450840f0a9a153c2ad855f1066265c34685ff039a275c5ec812100da3ecc38f8b190e510d4626285a50f222ce42ae8e1312ae36c446488ed116e272c27285d1179a017432e845482a70d4412a83510f3a1e3c2808153083a010426283410b4a1f4c76b88df1d0a157c1a98eb90f1a24bc55184e71e6a2a2a1a9c2f50ffe0f4c1e587cd0f9606c437085d3074e35cc47743518a02054c20e8041098a0d0419f85a50fa62eec709895112ae2324476892d116e1e345f28bcd0662213c207835306a23b5a207c4c51b62225408c43538aba157c52b89ad1a563eda1a8c8df1d720bd43ff83d3036217542e984290abe37844d141538682010476b842309be169428087d30cba054c6088aed1c263bdc5e68e330fbe1e6c3cc82550822105c37a88df1142195c74288330abe117c3c48327064a033c1118245197a103c21f8bdd092a364a12ac7910f3a2ccc7dc41539192010426281530f3a3a142af84e7019e0c9c1888ce082a70104496878d11da232421184c50b4a14045dd895912a2255c40588b71dee2f945e68109020e0cc420b884f1142226442281190a9e156c2af883302721a5c1a88e848233139c27285d10c3211847be404186820cfc7de89d1138a010408c89cb023e1e3469586610cea275c4ed808318020bd4485823d042e1c5a08fc341067e27144b089c70b4a24b449b893518222bb447988ab1c660ee45dd87df138627743c787631d8a14144ed8109068a19d424f8c251b3e1bfc2a688510f9e3c5c51c41198a02197402e852b1d0603dc485823d0c222f0c12a89d509ee26bc0ff89db13ae323435d866f125a37c46b44041867e01044ee80e709aa0d044e285a5023e04643db89cb12b613f40a98479080e1f3c4eb878f06a634aa4adc54d0b1215dc1a280131b42276a3dbc05d0a5604a21a2c6751dfa3d1a0a9cd0901ce135400384f909fa1f3429587ff139610344ed86750a920efc3c6814d125a3e4c4e1411f81ce1354003858d039a31cc66784fd030614ac23d81431992103208cc0e709aa001c0d88bf9038a0b8c11f811902a613e427e87cf0a56047c4ca840d0cee095a0a9c54d0b1215dc58780130f3a270c18a82708233039c26a877b0f4e1ea4684815312b604640664041867e039c1a089c50b4a14043e987b50f222ce44a8895712a62adc4798ae90f1a01043db8997068a15941c18ac113861ee44d781b10d52285474e89bf13ae39246958ef48f6f039c26a81cd0f6e1ee42a684f909fa060c0c3852b028216b44e589c30cea38fc47d89da8f6f198435487b70ba2125439689db05ea0f243ac82cf0cfe3b4c0c1814102760eea020c0e709aa00440038c7917d22e944cb86a90a9a073402084fd0306061c29580c30b5a11ec4358e9d00ed3ef67de8fbf95e2223a7decfbb12a62ba43c68f7b968a223c07c8c13163a0cb41118c6d11ce13ec3398f7a9f7738cc67080f9111d33865158ce09f73380c5e58a129f6f29c44ee80f116393ed64eb89d1110601b44e58fb30cea276a6cac7ff1b293ece36c87ce9f6302542e84faf900607641e84f178b4a3c5a076c0ed0202113a71bc78d126e23cc4968aed15d21e441de817d0aba38dc3628b311561239640a88e48b2319dc0ed8ccd039212cc045870b047e195c2c8841c9f5b027c04d843e9f570c541db814701153ea604186529f4f19cc7884fa58caa1d627d1c6c50f813e8615f82409f3f2a64179813d076d2f9e5a48aa30cde1adc6fc444d90061132393c4130bfa0fb4496892f126e30445578b49115a0f0c5c88c4f0c9230cc048842d032a0ae45f387270915369e24a87271b4d3dae2af8f6a9f3b1a2425984449f3732046d64ba9847e) (ReplayFast.packedGroup 6 0xe242d287d3066a054c2af8be5066230445128a1311da02242e985cb036237420a9c041066a0cbc0b2802d07420e8c1cd839304aa054c53442558b4a1e442b2825511da23bc4788c1115da2adc57485091c9e1ee43c6868f0e4a190c20b88a50e0909562b287910b4a11842e8825518222bb46728ef30a0a1424727876f0996121c45f840f0c8612a43c6846516cd09563c8892d127e1e345d287b90e5a0e0c23284a9117e1dbc4ae897f12d2087463b416582ca09547de83318aca1e442d284c519ee384c46488ed1df109560b2802d00820e4c1c485a5144a3ef42af834514ea0cd45f28dd1182206c466d4165805a01041cd816504aa26b44cd830d187626a43398e37052f269c5788bed179509560b2804104aa0e240e68dd082cb010412a8331052e1f541c9899d00820e6c1c989ff005a28944b683a1074616946c3816514350cc612a804107360e4c1c485a512ae254c45b88f315d21e3419a8be50a1210a42ea81b11ba227fc7168d8713390a5e020839b072600b41c485a51a7e393c3c78a25142626b4186835b027a2d846e542558fa600b42e580410736095450887d3005a172c12a80410726288c1c4808884ab19d41a2878d126e23cc2d28d9f036201041cd8393071209541e689fe84ab01041c9838904aa02244ce42558b4a367c0d8802d00820e4c1c48255079a289212ac55d1b0e223a05ec02d00820e841d1839b07260e2428087d3138e25844ee89c3138a1e4405e89cb04aa172c73c89db0cea0d143c6854d0aca15442b0892d126e24d44cb8aed11e622ac69f849d148a06c478b83cf12fa0a5c35f89ae84ab02f44e58501083a00b44ee879100820e4c4e2839b13860e242d28333066a0bd412a89d7079206c40e68bf9132e159457e8383135e1b7411082670541095617a87910b4a34ac6d1892d0cf22bb469f86f50cae08fc5fc83c8817b00b44ee8041072627141cd89c312c20e242d287d304aa274405e89d700ba0cc44ed82f50d120f240d881cd17f2265c5d48ac10cca3bf2198c7230b96319c1e682a785c62fe212ac79100820e841d183930b4a05962628cf71c26157446488ed18b611842e9816510a1088e15383c905ea172a05ec617084600b44ee87910082169426f80bd0106196c4418bd50a9a1aa43dc8335127e09546088d82817b140403e82548073020c33b8c011632115a016c04107263d64020838907260e6c01c80bd0f1a24dc479892d1822088c4978aa3074200b41a942c5867e270a016c5a51d8a00b41628461098a139458d8f3e805b3b143d4854d005a26ac2af82c59712299a016c1cd07922a647cf813d197e060c0168184844702f43c68935115624dc479803900820e841d1839b07260e242d287d30e460f0c78b8461094a15342ea873903721aa411188070fa1088e3548d550d52266c4e789b30d76283403687ce83df08f422b40bd817a07fc020839b058a059e1968c83064902f601c804107360e4c1c485a5067e0cd41118869119223b41628167066238bc51580bd1ef5059e262816706a61ea41868e2f179628ac1ac81ef019e02f401980f1155a32f21a9c9ff14221ffc79741679d0a157c2e985d109ce059c397872d019e058c1498a2b141d0b162d2804107120e4c1cd8039067e0cd411188ed06a6232419783a10746271c4b089c306a224c440d86750cde226424389cb1ec62b6445b8953058a13146798b370eda34fc34889bd02310b164eb80830cc227447da8f4f17a9088e33085a518222bb45f285050a120cc43b184111a7e1bd432b822306a219d4337825484471ea41868e2f179628ac1ac821d042a088c05e8a8905890d4e230854d08f20d4c33a866f094a17540d88e85138a270c4e589d7132e0f243d4808308c60efc4d08f9e88f311842a681590abe06e419885d50f5212941a8830d1c5e35545e58a2b043a085411180bd08ae32521a9c3531d0a0d42231c2271cb511867d885d288ab020c31a43c38b4a24b46088ef30a023bdc49b88f315da0f0c2438f3f192235dc207c6f9148a121423185d10ac621421e1c5a5125a304477985011dee24d4455893711e62bb461288511b3d07ee3478704819717442ea81b90add02565768c110b4a1d9c1e1850280731f4c280803900820e6c1c9838903f60254496878d067e198433280ca812b025402085a518220cd45f240cb819627fc5088b3b1419032e1a8830d1876032a1e1c7610c8e34fa1a9c9ff1422266c17a87ff1bc107ee02085a516b619a449681fb1b21025619f809483f70ce4790409580820e4c1cd87d30a0200e41c485a5012a185c332878d125a0cc40fd80cb06a30d444e241fb955e24cc19c8d9081971ea41868e2f06b207ec3c180cb09ba03e45e7832a8663270c504815381f22bc46704095812a270c5048b1f14190256280807d012a271412a8ec515b6276a04ac30d0f522f2c5158b45044a2fc45324041812a1404020807d067e0d041a987910f3a0cc43c6892d15da0f0c0a989dc87873efc7dd43318cda199412a86690cca0cc428d8a2114e23b145064331844a2f2c330833111990d4e04a8501008201f419f8bbb12a63a3c574878d0cca09547df8f7a866301741128f1f04b2286c17a8a6684ab27444e58f1f13ad025619f809504aa27743c88e1306623b8a12ac09500820d042d287d304aa1e344968c1115da)) (q (ReplayFast.packedGroup 6 0x10942ea85a903223e3c1a183410d261a541a6828a8167189c339878d125e032c1eb83eb01320b4c49c839106860d041bb81bb07e22d24411892d15da2abc22c8bbf02d61acc5898203016604b46c5416b9066244c3838be1051502d61e080988167080c13f82371b1605ac42f80b3016a2574419409987220ddc0dd86730f1a24e444980cb0bfa24b45578a3b126e23cc31383c702de06f45df8c4f0c96109421381e70baa02640cb87d7057506f633985fd0f1a24b4557839106ee06ec49c8893078e05bc1a080cb07d60f5c51d893711e621b40f2861f040608dc4308865071e0ffc0308099037a0a3c21388310d2a19221c7c343071a0a2e62689e083cb19cc2fe878d125a2abc1c88377037624e444983c702de0d0406583eb07ae28ec49b88f3125e2d24436862716261acc1c7883310be244c15b81e50516018445c8b6b032e388c2ea84250c910f661ec85d688e714e429b85d0872716846c443918682310a0f3c6730f1a24dc47981bd089217f44968aaf147611cc430839109161f5c3ea83930ba6175429a8425158e2efc0f3880a872319cc3c6893711e624b455785fd0b460e442e985d50a6e14d42128ac703ce2efa239c91512c61c1a0dec1bd09420f6629985d48723065c1c885d5084a202a15dc81b11890a0e141827d16250a062098649057228ec4058d8b10c6133403d8507032b06546f440cb8bfa19cc3c6892f16921894104828101950a1e2a784e4850306ec1a0817682e7139426484c7153505be15d8f6c819717f4339878d125e2d2431081730d8e1acc3628625050e0a04101892d155e28ec49b88f31272224c31383c706820f6442f8913188605bc2af838f102a238415b864b1c462dac3eb84a101950ade15b823687b319cc3c6892f169217f4310834102e61b1c359883318860e3e2a9816e8513202c217882d10c505ce36286a90ce61e3449b88ad125e2d2449c88930c4e17f41ec83d71486291c312842d04120a0414389c702e615342e78f871aaa0f1c71a838f140105ce339878d125e2d242fe83d70c4a08244e381ff0d8a291c3548aa302de296c4cf8a3101fe1634239416f8ce61e3449b88f3037a1acc2fe892d155e28ec4978b491272208c449862703760ddc2eb85d302de0f641eb87bd177e189415c8281078e065c3eb848a82df1b1c35985fd0ce628ec50684250c4a082c144816f02e614ec0588f94941b17f451d8bbf0c920ae45d387070916244c2d1883294071b1c3598aa30ce60fb452d8f9691a71e1c4f848cf86d61e746ff83091bf9155e263855709c905c61f684ed11a6233c4118aa91e5230cc10582030d8e0a246fe817083c724e44978ad51692078a4f6c2db17d526a633789a887fb1de43d287a707fa13f204bc6fb082a229c45189ed17a61ccc04b849b10360e8c4dd49ed8d5e1b0469d8d89086d26f6531804113dd11ee23d89ab911e2d4223dc9bd0b1a2e3c66781cd01e6060c061886b0242014403b847b135613f43bc8adc805b00b44e949bd96ae27145248f051aad26ce35d87309363274c4d7c041138126b611f8250935716342408cce9353082431449a789461ce24cecaf111ba2b124cdc59f13d9265e196832706222372153cc67054e31ea45fca99190d18ae4d8862b117d262611f8c868c572ccc46e832d064a03d4315435d90020d72201c403020213ea2e3c547034e171a352c7670d4925a63348b0492bb1a4c699495b8dee2a6a4acc0f90f6d1ca602e872892af34dc3dc86c31061183630683130f0518b604186390c76010c378462b861e3dc20aac6a90c5a18ac0aa873089c3138456348df8ce61e3476f892e919b2a64124822e917f0cfc4d748b79be2302a183c307186d22964018eca912b1f643ed83a30b5d0a6603682989107200c1e683cb03922d82434c8011da1214e2fe86fb1b5e188421287309017192432682b9046d0cc619884fe865f1974197480796663aea3c4c5a10f363c4c0bd8461151e21423b6c1ad08d11cbe0dd8c1a8e5b15dc3d384d31a9d14262bb8bfa80c7018c03083050a111ca634382588e4b088462e8e728e0739747c6468f8d121a3a34bc2ed11811a462db85730be91a3e02e852d1ac1191e09a812f11710d1e1a38765069919160d88d9e8c871044571464181ce280a313cb5b190a28ba309c05117b516ae017898c89bb19a426e456f8f2238922a8c3eb0d8e331a1b3c1d90a5204a217fc2ff06cd146e4ed868513ad14261848a3289bb1bec678878d0ec22b9224ec05d0a5a049a23cc78d18d232ca234c53f0b8d119627f8e431c3910a623484650859103e0eb81c701150f0e26a83e286a71f943f48bad059e3b6219ac1d7096a17da198c4d508060f8a197c611047a3ac214bc2310cc21bd4322867b1f51095629384b30bf1088e4018c9e82cb0cfc4cb8b33168a23a47ba8d1082330bd479540fd8a5a2d3205ec2e70cf208fc129409588c221442e9408995da022420b8d3f11421e6441940898faa2b1c04a825480830cfc016c0bd005a01041d1839b07260e242d287d302ca022407e84c5065e0cd45f288d7182223b4496878d04462a8c3c8855d109e11842e988530231088e5128a13135a073411140fd811202f40b28041073603f414b899a81fb328c5048a05188a14ac3c080fd1bad0956348841702a7228c21b4089817a00b4020839b0726) (ReplayFast.packedGroup 6 0x1ae4271860102e5086611482190785244e4898aa906550cc619884f8955308a41e14a8b87da33124e7c3c309f5233610c8c6c8c57273c31547df8fbe18aa313c6270c550886110862a85e30bc4315427984f22332309c6130c551c96392862a839f073c3154a6784f23d8223dc27908f518b613c862c8d2f1a5c3154a659ce618aa531cab90c5529267af862a84d709ac3154a439bd618aa51ecd270c5528e666f862a853b0a7431542df85be18aa51bce9d0c552496492862a8c6f18dc315495f92be18aa1d3c279074d0016002862a94673b04315422f84f208ba513c2791ea12096412862a94472d8c3154a159bc618aa508ce810c55283e718862a9403389c31545498a9218aa425c84b0c5509b6136862a934f28f4315437584f20dd24cfcea50c5523ee47d862a82d309e40b4414d84f205324cccc7d0c55262e50a862a92f72ec43154963946e18aa011c0230c55257664c862a928309e44a0494d978618aa489cacb0c5522be457862a921b09e45e448e1972e18aa46dcb2f0c55232e13c8b4680d701ac315429b853618aa03cc27900f11bc613c86f08dab1b5431546f384f21bca377c2790ddd01be037862a84d309a431542e985d218aa039c27900e501de13c807684eb09e413a427384f209ca151c2a30c550a96152862a80e301c431546e98dd218aa375c6eb0c550a86150862a85530aa431546d18da218aa370c6e10c551b9e373862a843f087c3154213842618aa10cc2190c5508a6114862a85db0bb4315421d843a18aa462cb4918ca3e6a461c92f1546230c64d8e44918715745518b49129a3912453c7871dcd228e33983ed11961e3244cc48d0bed21ce5d5862a8a43304c2904865844a2eca431c5230be5005e65b801713b5218616785c8802f397c00b48578efe262a421cc230c55005e5a28016907b26fc1e4483b8bee17cc238848c905b2af44994823810e07145fb480b8a3e202a133c2670c55202e2688d97159e3a541ef47df81ca2ee23cdc25104a60174023444781ce373c75a429f853e18aa0adc67b100a106c02e865d065e2dc45b6413787be13ea058c4c70b421e6c223853b0f1a1bfc496892f126e2bb46748aa311e62a3c14a8cd5050e37d423085d307fe2264422802102b602c44098d25026d1f5e37d86690a751e663cc8d168813289c5998d6b043610241ef47d59666248a086c4c7021a210c41840bb824e02ec094477d83b21136226862a85d71df44fb82ea8eab15cc2db834c8e6b223c4e8421b81f231ac10d84fa8e0f15c450c46dd9036230a349c30f1c9512963fd8692812f17f437d892d126a2abc57688ab1b5e2a1c1c98415012e229c4518873177a1cc439984a505b906460c884188d3319cc3c683ed125e3e5c5a48a031a3d154624b85508d2738246f640cb8cde032c555465b85b6269a325c4950e69189e3d78b408c3f1b6c3aa46118cb2203a115c22b0c55181e116865b182d180e3fe8d0e897f12fc31545cf99da18aa2cdc6dd0c55154e5e289d285671ce41598730868f12cc1a3453b9b761e3229cc3511381088634382211c1914de29181d909a2148205cc04107360c141b68797174a3c4449f89490cda19d422c8aed11e60c241a4834b1baa3d743ed82b504c622c43828b21122a244c48c8607108a206c56381b91eca02e441d45358862377c216451d896614b466684ab099b14fc2fb42f185e21b846f583ca89970e6c1b68e10895712cc74944a195f21394395849b01122322245c0150016004c1f044498c220f92213ca4f0aba295a212c2210c5502a63ae8067014712f40548081014607b412043fb8d7e1cca1ecc6030d310f067818b86871f19d40bc8c851941064e2d3819286a30d044e2434d89661fdc2f74347881e17da177c9d70ce6272a044c5a515da304469f83930fbe1d943b180890a050aee182839b17c50ae6177862a852b05ec23088168513166c315428580da25ea140c55d0f7109fe178862a84f71b3c77842378b1231fa0f3c2d1092a31420f2c46102f62a820dec3df0c7106562fe83ed07e62c0a0b2c165133106464518bbc82d727741a889c2825b0f5c44d83fa81c330442658ac70a7237a2048c5fd0ce602440658098812317f433980910c4a032e5a48b8a8123104c2fe86730406024406588db10ae0d041444091882600042fe8673120e24345578b49115a24b4310842d01222d6c36384ab1ece10ba065c4130ce6032c04888ad126e1e32065cc4f0ce617f410183410826192415c8a3b10160a0443183db1d56065403d40b58a3a2b4a059c6b30d8e20ca04cc6730529000633986270f1a24b44978937155e2d2447980cb07ae0fac1c881bb01320b4c16b8341000202cc05a844907b2109450640b58bfa19cc51d83ff10c2206c47588b90d662c4c1018237189e192c38085b2816717f4339878d125a2abc51d83ff10c20fac1eb893711e624bc5a485d30baa154c21288b910161acc1018b1280030e440dd86730f1a24dc47980010aa633e2000c6730f1a24e41c880b506860d0404c82d306ee06ec06583f107d60fb41eb893711e624bc5a48823125a2abc22c85fd0166192432584250baa064400086b3162609ec1a3828a800320cc21b885f107a08dc000820301c20a1458940b38ce61e341c880b501320b4c1bb81bb01960fac1eb893711e624b422c86270166))))) (q (q (q (ReplayFast.packedGroup 6 0x184640288570c2122ce17686790c25229e0d581268fef1fdc27b45b98b7213da0adc52b02b5229672f88a5065a085459988e6914b397c0728b4511cd22060728ec68c5702344df862b02ca157c67f40b18a9e02c209cc2b502720d2a431c2f511491ff6174829e86170ffc45c881304c60c2c55f47e189f2357c48946dd89a614a42b884f886571dec1954187830e0592173c2e707961c2c165865689531b74254427184e23eaa1b9c7b5141e0dca02cc07f096a016422181270176106c08a47a381f214a45d9475594d601044fd457b8af6059210cc8cd043213ea2bcc57902c91cb646d82e904ee0a7a36bc7970ad63d0a348cf7f0dca1b4c19b46478afa301a2dac5b510c510ee06d843a84bf097c1318a9a81231ff404885731ad9189e5518b49140512964c78b190cf6107219ec20b1f29024604884f7067a1ff425288d119b21b7c3e84603881e148c5fb45ff97022882257c56908d912963fe845d8d9e1e943e543e587da0fcc1fa88b2873b17fc359862286a70d246ff825d0c8d0d361688dda867b07643fe8c8a866f15fc294845c85f30cfc68e4091894a02420ebc39d16b9024604881d70b063e1a0ebc4af03ae09d64408a1883af02442b98f868123024425787a30ffa1b7c17c86d7143216dc783834d0bde17cc0538a1b142e12540eb827485f31b7c36c8091095e1e8c3fe834306820be465c85b70ae61cb452685ef0be6029c13a8735092a075a17cc4af0eaa0054005801307c21a3a0ebc2f906a5024625787a30ffa1c8c0eb85b90b6e176468783370dbe1b8468680150016004c75983e507c214b429481b71a5e024446c433783ae17647c341d78f461ff40eb84950966178c2948a4d04ea38b417c87e50e7e3e1a17cc7fd0f46343c62087e117260be43548413169a17f433383ed198d02460488ec284eb1fac39f8b9283af1ff40eb87eb0e2a09d420787fd095e17d434888a684eb1c543fe84af0dae103c2fa41d78ffa12bc19b82750dae075c2fa4275866e02043fe84af03ae17d434885870b062a7400980150f4632e419e8b5d061a189c13a8f3a866f1e8c3fe83371da238b219bc4af066e180c2b988a78b0622061a08cb88c071e8c3fe8c41066e14b45268d0f0bea0d4c10887e10eb60be4370809117190cde3d187fd188212bc4f1860314421b5c2fa835304221e1c3f0875b143a1aa42968a171a960cdc4f946d78ae6160c50c4603895e1e8c3fe860311021b5a048c3ed012112be3fe86cf15fd0be63fe87a3114e12bc3f588d3143a2e840ed84b905f217d43ad86cf16e112be2db85bd0ffa1e8c4538b7f1d661b7c2578b7c96ff1b3c7c386cf0ffa16f42ed8b7d978e1d6a469c7fd0f461f941a088d296e315cc2c18eb2857b0af413a4b6b865a0d044b94b6785c60f22286c051025204842868dc896c727146318a24969b2e345104b47867e3af25a0c70b0eea1dfc11f86790ca52cee59d8395872a278a59dc34117312cde58d833f165f274402f89c481ff03fc0b2491586da37ea45dc915122e204c45d80d9197a16ba56ccad9121236345c84b218aba1f02501ca03103123a606780f1185a059243dc0cf01e232f42af816490f32f7457484e51db61e3243ac2250651154e7b484f689570824474443b86fa082443c832310f6208426f8617063221d43328b21095610ec2a68cbd0aa52c867728b3507ce0cfc58fc75313e121d61918875171521e61be8209067e27a433988790eca297432f8ec513f521e61f6832310f221ec3b388211ce12c6e5c089e2961f2dfc0b249df80ae02ec73e46bd81860d7c1ab81a91a99173e17483d281e703cc0b245618d7a15843e044f79c6a277a23dc06d0b9d0dc61b8847a880b10143a94401880213dc07384d51ab51e4e292867b0f2511ee1be847b02c916062c0816495fb036c66a4af989321cda0e9c1d302c92b961b78b7c91eb1a24601415587ce24d44558937115a2fcc0aa4883900623d44414ae3861e3a9a10dc4010a5603e45c2821a95bb1b143328adb994a2a52569c52b1b512b2e1bc8fa2958b127c219422185d20882560c66f16922a8c6188c9b1cc91e4e32e805d065e20145b646ad8f261ab40be4aa981ea0144094437395520dca4cdc99b1535261e3cf8986957b167c67d4385870a22244184ab9900612aa08cc05d02312ab6167840e955713ec79385ad05512aa61c0872315170ef452fc33f15cd283e1bf81cd0009281e37087cb0ef6201a4d1c70b047e25ba422c4af1cfd04e609c8845102d13ce279863891eb26fc0ed88f4872f199c2fe83971ba62a2a487c2cb07a123a63628876884f295c2138565188a268a46ec4f5006a3672440c6e50b062e4a36bc573143118ee26480d309cd08ae11588c68c4b375c193422b8456265a271c6390c761984354817c84570f7c1f08423019e03e4078892911d2138c47b8525124208ac4738a070c4a248c46e8a01141e1d4c1928b5b1cc624dc2ce88f315de03c4227845701f2164c44583d5121e025c36b8f248c4b220446e8624940f19943a94625889e2a2422b836f1796281a115c3df07ca08ac343863889c703e449480f111d2157c06783df07ca32f4551892f09c6239c11586390cc21e32271c0f91252033c07888e90abe32f4551892f089e115c5448c8d1402297a114c0f518dd06561fa819482e7335c3148c2b0c4a) (q (ReplayFast.packedGroup 6 0x122c30487750c5a00ac0d1864107bd122e245841d0a822722173c7f7074e154c33e82e68f4f1b3433c847d05ea2f1c3a7875b0b7a19f41d387e48eb71d6c13a47a5868228623adc0910ae238b432a870b80be3b5a36fc7911b551b3e02f878d144a24bc3c88e6e8cab2e0c5b145638f223c42256c8c51715117e2598659088910d61968165005e01da1d3c67d0eee1eb43d582e7891618220cfc7ff0236108433e8a7b0fca067c29f87cc833f1ffc08d84210cfa29ec3f383ad16c20eac045819f1b42002c2458013089219e430442859afa1f2c3678de4833f1b7c258875a8293004c0a4881082370a143d387ff0f960b9c08d87ff05ea0f4c1e5819f0cb211743ae8435132a0e9a22ec70b0caa2e6c04542e782361ffc32c82e717f2322a1d3c4b70ea22ddc0454285874e0a1408d87ff08ba117c00943a78ffe0e9c22e858500290e9e08d87ff0f4a117c00a428582361ffc14283a7095a117400543a78cb21ffc5ff83a70015117e25683a78dbe2e12142c11b1512113c3c980911d66010465c411b8ffe046c6be87ff02360a1413d8a0701221c8c1d386df14821b3c0db848b0026002c00a85631eaa19e417a82e707a6117c1e545639a5624b4576845907aa222c22489350b1a1f14235804111ee346c17d8dd706d60e6c3658b0705760ad47ae8263187e0be445843a78ffe046c142827b0f961dec623427b96f616242bb8d0904f61f2a17cc6c70ac601941f58836850b046c19f8da10ffe11ac3e887cd0f4e0be208dc7ff050a0e9c08d8b53169d0cae17a8b4085e3082406d8c2d06fa2b4208dc2f101220e9c3ff873506560a1408d82ef13ae1e3434c892f16fe2a8c5a486a91d19046e3ff832b0f4e281c3e687cb05ea046a34ccc2d165234aa178c7ff0e6a0e9c1958285019e0bc434c82ee85e31e9c3ff8b89019e02443ff855f0f1a24bc5518a5b0d3225844eb82f511be189c0ff82f107a52e262bd87cc96ff15ec3e843a786561e9c3ff82f5154a272c50387cd0f96046e1e986990796046c0cf83a7132a0eea5a0c1cd07a51a6617a87ff14560f4c19383cb1682117e0cf83ba86571ffc22e87ff050a117c4478b7f1d8606dc1f686731a5624bc5518b4906561aa47cc8df8865734ac4978aa30f961a6446f8c2703fe033c1954b858cf230725bfc7ff0b0a1dec193832500662ccc5a2844e88bf1ffc142845f154a1ffc142845f169e1ffc1428b5396a6024439183bd1a5624bc5518c2f14bd1a662a687d088bf25844e389d116ba272c4eb827b08be1ffc3e8854d08fe163c46f869903fe09fc1544b7d8cb2300a08bc11713ad2dd63378d7e944328843398b8b07da1adc3398b4917ce18a418f8ac113892dc6292807c969b01ac0c240218a5203cc2c084f88033008400c83da967f03cc7c44b2d8d521afc2128634963315c459f4b038b6e1fba57fc579167d0d7e079858109fd0a76134829d028a0d7a562c825078512463878490957f1bd42ce87e48a2f145c0d5849095671bd43f54a1182822842531c4c509c9014e02980ef0251293625a80aa941b01c41544507898a121c28348618b261f22381c39b0e051fbe3f288610fd11f4e09e81ae8b2f2f1c71441dd8e2a1f9a0acc15903b9164e0ac85928b2b05642cb410382b2040a0bfc1590b2901e60ac807880eb056403a407382b201ca0a8c15902a1053e0ac814e82cb05fc0b24185830a05920c0c18102c9060e0c181648b0f161c0b245758aea05920e0c1c102c9070e0e1816480d701ac0b2406f80de0592077c0ef02c903ee07d816483a307440b241cd839a05922c6c58d02c9038e071816481d303a40b240f181e20592038c07102c9162e2c581648b1f163c0b24145828a059209fc13f02c904f609e8164827704ec0b24143828605920a0c14102c9172e3e985ca87771f4c1dd44918fa61242024c7d300911c7e3e9871e89ef1fbc27b47e58fca13da3f4c7e909ed1f9e3f384f68fd71fac27b45bd8b7a13da3fdc7fb09ed1a0634084f68b87170c27b47198e3213da1d7c3af09ed0ec61d884f6875b0eb427b43ab875613da2dfc5bf09ed17162e284f68d171a2c27b43a9875213da38ac71509ed1c3638684f68843108427b47e38fc613da3fcc7f909ed1fc63f884f68feb1fd427b467d8cfa13da3d6c7ad09ed1eae3d584f68f0f1e1c27b47af8f5e13da0b8c36b02e1199e3338a0c86a70dac1a94295951e0a52524c76716051cae3958da680c70dac031427984f20ba2521c45314c5197e1c1865e947f185c78e46118cf6184228ec8030a391c961748724944719e46a8469180da1a421edc67515890bc63ff82f0868f14b41a3410d87b60432143c4c7050d1cbe2af872e93531aec4d44a1b8d0a3e2a507c7910fb5280e26a8b74877f01b41df49f380da2cb247ac7b315651ff610e87fc85ef0bdc47a429d86260a72223c51f088d181e04186068e53089439443358a5a0cd24cac679175108461088a428203040472a491385da288a46dc7a511b5234e2b988d2900b19ec40248e7844e3d02006c09f001910062008a248e4f28744b68a21142e294c3938d2a81db03b44ca48db8da63c6a063c1151a9a031a200c091002d0bae1758400910f1bd444384f68b6f16dc27b48d98b1229223f9c7f309ed234e4008d6c91a3114c51f48cd9532071471d4857891e0a8a047c08f1cad) (ReplayFast.packedGroup 6 0xcbe0ec88030bed093e67880168493140403e8cf1002e26bc34741fb8ff6076402b824707a20bd454c82e3049e09242de87eb1452172473a87ab0fd107964968aed126e23cc54781e482f712542e68e9a80f724b4576893711e62a3c2688af70a2a16743ec817b08c201ec5508917084601140fd42bf8cfa108412383a70b2108ee3bf8cb10bcd045653581d9099a14b402e849d020a04545c881ab082217c42f98441092a1fec32e86fb13661502018c52303b2017424e832f02260afc54c879b0476022c25a86ab00f200c423f850f0be1190629185bd1c5518b61bb85ff81e20cb22f5c94109ed179e1888a4a85f3125c17c42c78b7a2a62139c30f061a1dec3ba827312820b1c3f345e5862a0c4c48545db88421f9a22ac0830cfa115437886810f5616ee30481370839164621087f90fcd154e03780ef030d150e13383588a8329c415f8a76801300246dc8fa11c710afe394871d057e35ac1204513966a2ca45ad44cd8cea295c3378a710cd229dc38e823d099910162028792899b3c24303892288bf26245fc4435968a371a1f1c43517050d7e1f1835e889b03cc3878824886b2e043288b4515e203e47298a72881b03fc2c087e087c716b40c3439789ea3942126c05d12b2265420741378b721e1c3f240b58b721e1c05a411d8cfa1f9a00ac5710a5203e4005801500260f8c09b402988fa0244014873b0e7a1a6c3a0873f072e10341298259059a093437984350c5a103c22680f1023a13342cc444d8052024423e869b072e1034196424d84b2230474f80510f46093221acdbf08990e5e014869b08fa02442a04275975e2e92024c2cf00923b3c015c057048d00a6015809108fa00a42a041f79396071e336878c805700a4015847d012210340e388030e9e1fdc4608396838f024423e8029081a07dc46081c70efa1bcc34287a31c723c2412641c7812211f4014840d03ee230401581c7072e1fac29f8274872f11f4354854d0c5a38b402f8a170cda1b3a0fbc09108fa00a4206802b05da0b943a586f314363c2417086390f460f7c20580150a7e0d1a0e3c1c7012211f4014840d005607dc17682e50e962f1c3a886f3035a286c78483470bee14a4126c2e1034507de048847d005200ac0fb8685049a1bcc16584bf048107de015809108fa00a420688c1008a071c354854d0eba094c12c85db0972178c1658051011609040d481f7002a048c2898571019e38b40d18a530b221c9c1a08a9713e20e5c4fa440d844a1bcc10e424d838e00a423e86a90a9a024433087490d0a1bcc10e82510c5a164413a853f0a8617dc3f2811d1601071e014847d0d52153404885dd161e07640e3840f0cc21d2c34286f3043a18b42c885990fd6150c16587e504a21dd46ee41a583a60f4a014c6cd08fa00a422f840d08b6024421a81a5161e179c2d58598834b11f422d86cd08be06943a3843510c600a4206869f0d52024412685d90a52154c2cc87e501e22c2a126c5ab0b3203c4094824d065916ae07c8c131e4e36a2290c651144910d64318b3a848f0eb41d5808a834b218c0d241fd81f214820d2c6cd08be00a401586a90a9a024459d81a50e9e1fdc2f285ed14a607f42c880f90c81069636686d1167611f4014845f08b602440e381a50bb612e42f18247151203945018ed50246166406184348b231b3c7164247861e0854123832889172e0c5ab42479982166407841fd817607b454441a5838e00a4350869d0d3e1b3422d847d0d5202443ae8bc70b22176429485530b321fac3f281a9034a1dd43b981fd024203c424541fd848e092408e81fd019a2a222c8c5f70356048c09385bb048e092454481fd061e2cea22fc68908be0b9a224c6890966200c58842e78a5a017407e88dd1f3900a6014868900521d1c00386cd08b600ac23e86a90122011422480510b220b9c2ec85290a46154c2cc87eb01de04840d481148b23014400385dd161e179c2cc80f71d06398c7a98b3a889300a43a587471d9500a6004802b0892200c17a875d005217ac487824088931b3422d847d0d52024402885910bce178c2ec85e50a52154c3ae87eb0b322f1c07781a90241071e0e384488b230244173845f838e17b4224c5eb19b90b9e0288aa9025203dc32a402b812219e401582e70892200c3a6874f0bca17b422f85ff0b22015c2d5825888bf017407e88dd08bd164625285ff1512015c05d444985ce1a7c01586790d52024422485910ea217ac25c85e309660f4c2ff464198263b322ffc4a50bfe2a240288129006609622ffc5bb0246043c088808b083a08fc32b45bb81ca039c32a45918cf202443ae82f505ca2f1c20785530bee06ac2dd849d024e107451145538a9a122c294852d1c5a17fc5c08a25142e19cc256448b8a521952224c6790cfa1f943f385db035a3372173c67908fa122c3fb83a70aa60b9c00580130891122e015809108fa1bcc17686790b22094c11f823d0916200c6df83d28917122c3168b811dda0cb2316c5710f4a30e22c8c47d012208742a0c863091719545c18706805702440158225044e18c410b848b10060bd42c883d2891719545c185291e9a273a015c47d0cf21b342cd80910f4e0964129823d0916200c316802b07be004c2b88e9f0ca9122e33c8253047a08fc12c808305ce02443ae875b0bb617ac25c85e309660f4404581a9034a))) (q (q (ReplayFast.packedGroup 6 0x304c47f42d380ba2e0c0408391036600543518a7b05a619f432e82d71c5a03e42958b1502b6304c387819d0f8638647418d4d12f2004a16bc67d06ee06ec2af866f16ca1e341c48937126a23cc45585d3110e2dd2169c6a30d760d040858e2d01f214ac609840318de0ca4146c1ff0ed9042e2fe866f0d760ddc0dd855f16b62d943b6892d125e24dc101820b155e2a8c4798a3b02de296c31d8cff0ba6204c0cb83fe81031a8c00a81b307222e0c17b8017010238b408582618d8a1482040c05d0d1203e44ac852b033a1f0c70c8bc702b2165412b8081096e27645138ecf1f49042e02e82f7002e1a2421183770376157c2e684210c220d04290896513ca27c42ed8afb098a24fc4a58945129212542f78879182221b45ee88f307e60fd42088e05157a169c5c882d3194e18ec085861d10820a340e5826110650b4e16982d709510bde00b81bb0fe21a2402e82f71c5a03e44ac852b18261c3c27c819d178e3a8c0ac42f780ba1fc453d86890abe0bdc35486c70d661f243d2867d084218442c147a58abe17f4332878d125a24bc49b8aaf154623cc51d8a5b0bae3e5c3d1c49507ce111217bc05d0fe229ec34482f7178e173433e842105ca06b43f245cd8cca1e3449789371a7223cc1f385d7092a111217bc05d0fe229ec46081ff0eda19f421082f705ca26542e6476d8cca30f21d7c3e714c50bde3d7842105ca265417b83ae8eb717143f44445888a2dc421f475197ae3b3a1c8c3911dae0e445ac474998de311a1a1c6511c5a0d0c29c866f0d7612b62ae84ac86eb19bc35d8375041222da3a3c23106751cae60289431ef213f2107caa307da0a1c5a48d390ab6083a0e0c1c1027e060a383ca85191d169e69485a717c919361f98d388bdb127c6cf85e3957e1cc22f0c21d18ed176e2b2837b0f8117665ac821d14021d2450b45cd9d921f922c1c42105ca1db43f242a58b0a1f2c15287cc85cb19f42ed41c983b2277c2f185d903910476345811c858f2a642de87e884471fec11182c705c91206351866f002d076e2c28de48393076c35585f51e6611fc03c4015890200543fd858303922a641e54583890200543fd83cc85730ba415c457d96d2270a282c461048d120600a82470ff611821e3ca990fda3ccc24080788767076c29489de8763210c5a74379867e2a941a3c93d13c1088e3fd87af04461fa43ba85cc85cb074c1e742d98cfa1eac34087e684031fec0ec8706826f15f4100412b8b7a2aca043c7af1edd00563a58b83010e14a407c8c131a2613e40948015081e17b42ee87ab0e322c343f240878e96021c53d87f3068604dc0438091002e1a8c33781b30e960d0c16c86bb1c5a1fcc53d834113e232344968939125e24d460888931156260c39c8d7f092a1bd44e082e502561cfc29685f70fd60ddc5da42e582ee27a41f684c515462d246148557164a3e4209bc341189a0ecc09b41b38e960d0c7ad8ee11381021e2c18e2d0a42021c29185b90e961a8c1d881b3002e1fdc54b85e105ca0d1a0d9c6a30e960ec40438b830f0e148c2dc884d152e017439f834112e6141461a856b0d4617f41bc86c505b2198c7b98c51127e252c4a28947155e224c47e88ab0c42399c1f986f50e5613dc20883890c9a0f1c56681b314c1021e290874b0d461d1c00b87f7010e2a5c1d8c67307da0ec43c64747868614e43a38b0f01e203f454b8c8101951d3e21086790eb91cee69687be8bdf34b456545838d46160c3a545e1896617bc68245838b0638b22cbc66f0d6e329a2c1c5210b060dec2b588a317061d1c00b8a01152d160e5c1845d843a17fa167c0f30f6d04de04887f314f61e1c2dc85230e7604dc3f48583059e3b6454e8898810f12cc347807d010e11742cb45058b720174296865d0f26106c41c825915521904249412b898a0174296859d1b3214142088105093a04942f0812a87671e1c2dc81370fd20b3c76c83b3035212723a6c92f15462d2440c427784ee0a8a3a5ced716b11d261f686730f1a3d5c49747478cde1cf23a0c3ed0ce62a8c5a48d391a32159c107473f961e03c407e40158afa005239ec56b0d6e12b2393c36f13fd021e04387268e771fcc53d85b9026e17cc55687e8870b2adc1c287c0876324bc5a48ab71b89083e1f686731d1a18a43108d1f003e180445e880d10b6083a1c2cab71692370c3dc8d3707e61e543cb8384875f0ec404541dd8f5e0ebc0ee46598ff219645be82bf80ce0afa173c2e7157117be01485ee8e4f16f41a3471d85e60f22266c2f50cf21332111c1d30752088a266c7fb0999143e071850e8e0f0f4c1e683ad12f50d7e2c0852901e60d7a34ec7e9079e16f44bd43138d3a1a6c407429d86260a72379c6eb14190a6e0a28b4d030a26fc14d83568da30ea43f345b58ae607642da46cf848e1fa2351c8a516a91a7e1d6824716c22b2232bc7f9039a0f341e983ad16c119563f185f48b9b1ebc3f583590fd21a8c33e45c9861a093a2a1c7af0fd61f9c3c385c680e3162c03881868a831e4440d8f3111d6225228ac6690df62d6c64283fa8a1f05040b243b7876e04f404544cd88421d7403384b9057d12d60e8808a88c3076c5b743b985e6091a152ca670b25093e3d783af0a8500be15282a1005e01d2124c24f19e2005c4ee8249139619b43c6892d15da0ee4220c8630a71093e4d78091049d) (ReplayFast.packedGroup 6 0x37fa11ac42104dd04763fa82a70afa27040cf89db0d76272c11a89d10a56047211ac9cb00ba2d245518c1106d60c144e389610abe18ec69c83e707ea0fcc3a989d3098a32f44c380810406266a070c163046a277435186c500c219f400080e113b612040e5c1cd0f1a24bc49a8ab711563e344e187af07522d9c1e482d105e61ccc7d583b70dea179427b80ef0a19038600a8163046a277435186c500c2000421082f501c219644e182ef15b5058e0e5816300020054351808f0902029453b408f8ff2023a137c2f50cb1095e21087f9038607445b082be8397058c35182090002195c24080170d7637c453b837f1815058e11a80610002067c53d87f506fa1204351820900c219f400a80170d760cfc3c68965127224bc49b893503c621b45a488f31156036c06b80d107ba26a431189ed0c02072c12b81b502c6205c16a829284af17b4383423583660002001c601000507760ce8a9908bd06b600380f7129d047653d87f50cfa01740ad82e5048e04743f48bf9114e022a0d0c3d912121bda0b8c15f05e62a6412381c30799057e1e983cb03a2091a070c2f50ff20ea43d780e1079e1dd44c081d106b2150c1db826f1281041e3d783a90da21fa41e683cb0342124a070c7f90f5e0ea40ee83cf0fd2068425a40b383fe17fa030c6a30cca05c4030815f008a005405980170d7603840bc849f0eda24b4497893503fe2abc5a488ab18661ce4168879b0462313c2ff80a514d20a4453540e1802a02cc00b86a30d7619940b8806102be295c05282570d4502ce00086a30cca05c4030815f008a17f400a87230ff2195c72082f5035a02944c88a4713f6284c0328305111e03e46e0829114d6104c2a88835050a1acc05988f9013226e472687a1153602b40838e03124637dc6b240b38d66104c2fe8aaf01c23c8c62480b3046a3c3a142c6a30cca02941424291802a1e1c28f8d59169616fc2d584770b290a1635186650bfa34ac3b6892d125e07fc5578b491d3e188449183e700a216ac128851f0462313c53541ad814a295a0b8c06102b300043fa808f054a06ca047c69f1e5d01860af8001002a1a8c3328061011e1aec0ac89cb13ba0e3c49e80a501a70b444e181cd0519023e00b87f90cca023c4ee80a50655023e3fc866506560cfc05289fa80c31a8c332815f000200543fa8a7b00c21c8c35d8159008e272c695849f125a24d43b68aaf115607fc39c82d104a609641188057189e091c15689d280c300043fa87b50d46057c1de8015002e06cc553806112c2271c0b589c100ca09ec4e84065860a0dac33285fd0abe0fb4313808f120e22a403286c70d6605c406980d9067a2a6c12f8f29046607ac4814061800229ec3fa8ad70002005c7628a5d0d4600540af8665036615f455382d7067e27bc4f2896506fa08242fe862311f2240c22c8c11155e2b54436832301ae0344142878713e2104c070855104be0a440d680610ec61e7c3338de8850b000453d82371d8a1fd414242d78412157c178876b16bd0a3e6898f2704b10a361d483c884c32ccc196832501ea0c3c22b415f88461a8c2fe8001002a057c13080170d76198c14682a505ae0a3c0ff8b5b014a24bc5348b491b4a2b4a17bc1050e8d0b5e33186bb0bfa157c5ad876d014a24b449789370406082c4c88a4713f630445578aa31a7223cc543863b07e633fc0e588a1102e3e0c2d385a3082a256a152c001002a1fd453d87cb0f9a2d1423e8e5f054a2bc454486ee851b1a8c00a8261002e0564331800102be0a3405289dc855b1e1c00b80010d4617f43f387e90dea17147578a9904621e6a146c0010d460054130801702b2270433186bb02be01742fe87f514f60a9c2be8305051a274429582ad03fe0b5c03e8b5b125e24d45a488ab0c420f9c21e84950e621bd4172824709821f9c2c48c7485cb07544ef42d794f6000402e878709a227dc169879b03ea242c0888b2a85a71e1c53d87f505e62a64123875a855b1a8c1308017051f1aec3b6428d82b2271c4b086630d7617f42af8b5b0eda24b44978ae90406082c5578aa31a720f640ca863b07e63a1c54d42618002017417a87f90d12066e3a883ca82bf01740e6815f002e1aec0d982cf0336095e14685fe833705644ee89d102b2271c4b086bb0aba38045ad876d15ba165c3ca8935138609f445583a912d2066c1e441b986fe2c820d9c1cd0fea0f341dc8b4082bf0bd43fc86890ea20f42047c4c70aae1e84655406587da157c2fe8c331ade23e4481890111fa1d8c26384c908b221b44108c2d01b2019412f834f069206b40af812f02de080c147808f06150196032849708d906b6148815f069d0206067855f0b4e188c0408a8314f9056635d82090ed902963628383014902060d881b902c604841498291020a0ab4283400180023b5c5ac800183660054351808100020d044f48a2f123e042e57481788003005c04080150d462e0c0d9800104c21a8c00a81b307220ddc5c1808100022a5c2908673014b1594653400194f61fc4000867d0cf21084172898f0fca303c0d68bc70e9e019c54e84bc8003000454b408181021c8c5c1839103660054351805d05a62024085867d0cba0b5c71680f912b214ac0ad819d0f863864741846902b2165405287ad1a62095c20f87e485af137c1a1410b8cde1aec1bb85fd021638b407c852b0ca2)) (q (ReplayFast.packedGroup 6 0x7fc21583e701ca1e4c06889f081cb129c72f815881a30cb42538e5f05ea000402e845f01ca1e4c0688dd1045e0e244df87db096e1bd41e3875881cb0bd44ea805d08be020411881210a4a04147078a0a813303d407288c70f2623da032c16b00e200dc00086a305ea397c0328991148e27ec04c804114ae29ac344805d0a4a07b44408b6c80cb397c17a87ff033e0a9c5a28b3307a60f2c4b5888b07aa2a2422b844f12422fe403281b7059627520b5c0370e16000204cc55f1a56189c4974071806e026403880f100021a8c729832d042a223c6098a2b15e2358c4b98c6d08ae113c54484cb09f6147c75940d79dae2bc45b5409980021a8c03886c50f22157401b817d0cca19cc140893f01322bb4078832d03fe10ac1f3894911e60bd455880d71ca6129c0accb33118d035e72984a71a8603463a988f68133000426f8b8101e20cb46a18f0480e300dc038824f01e20564196407180020f8c76b8037806e01c422089da80e300dc00b8863091500de03880d113b60264351800107062e1c4a288fd0f2215947d389cb0a721b1400086a305ea1a2402e89c11182232c02081ff006e274c589875281331a8c068800107c627144ed89dd033e17f44e3896100e205ac4e0836b07360c1406b89cb1a5624b4497893508b22bb45a482f905761b2c04c819b8d2a233a06bc2f5033e1ffc344805d0335034600080710d460df4068879118c215947d38017067e12ac0528661167627bc552852b05ea020402e8e0d0066232a068c071002e0cfc0008b3b04aa1a8c104800116760a443c6892f16922dcc1eb83e70eda1b1c2fe839d126e23cc49c8ad5125a116419f896514ee1ffc76282f50afa29743ce82ff1eee10ec06780d701a2130c4f788cf099e0e2427e8e1507a10a4619f80010d46199412ac11b13f501c603889db04aa0a4435186c517062714152894515d20a4c3c642a5952a220c4e142938d46198433282ef0a5a12cc29c880315721474570429180e2095429c86a30d8a276c000879105ea270402089d304de05f436f89d10a9a2cfa137c6a30cca0bbc3c98279006e1d4a12ac07100020f8c4e289db13ba093e3ff832a83bf156c363864c80e3077c00b824f0d4600041bf8b87067e25145748b0f1676200c12a807113dd09561de8069157234ac552424f83be122c00086a306fe2e1c4a28ae91a56082419f893f0d8a0734552878d049e0b3c4f7424f80021e44351855d085615bc30c831b09c10846262878d1eee24b20efc00107c6297a0aec00107c62d5a09bc833126101c62c082550a5203cc09b84ff1d2e04a200ac5790a8e060a001c7870f5a16fc3f4400182ba0054108800300e21a8c000824f0902005c2b2829103be09ba148c6b7095909be51c8dd7188e09bc50485c917f10a163a489ee849f1fe404e4211800611740384151871e091c60f411d81ce03dc485407180e205743da800300020054351811d05d2023c108857d0752262c5fc81c5049e099c2f2831506ae087c0a886ed054108460ae86a3002a000404780170aca077e1b78596823b15941c08597002e0e042b287f9147a15f43cb8fa7023a1994788411d823a2a920afc3d10712091c02b825105ee049a038c15d0006000400a86a303be057c3fc8017042201c43cb8369181501c60e6826f039a01c2137ca0904af0ea44c54211839a2744038c98b01e60b3c1238071097601ac35541df8d4605740018001077a00542ae81df02be1fe400b83210d6e271c1c28b8a83bf057400180010d46198433286730902095c08e80051395057e174815e82e328e425f87d48143091c1e6409d843a0ba44cc83d30752091c108809d01421ff4350872c82bb0054001826f02e200044cb843514d2033c10e82e90d46291c4c8845d14721f7c2af892303be05743fc869914ea120452b878d04f224b44978513155e2a8c1fa83f31492139a13cc65d1c19021633e80850d02194a137c17114ed077629f87ee82e3000c00081638fea05762e7899903aa091a08ec42104fe1962070c2e9168101860be888e80070574000806101c21a8c08e801502c6005c2408003194a3aa2043c51f1e4e344c4118129153226b45fc408180ba19740ee812880071aec33e8081111e03e40438a57093e1e344978935169222ac15987310e721bd4168800306523a7c3bd85e700a226b45fc894f0a1a0eb427b4003948e26440ff8e030c520e7431180ad07e2000a043c65d0f6e2fe4171845e8103291c4c886bb0cfa157c3c6892d127224bc49b8c1110da2a8c5a486271a7223cc31d8a5707ce0fd41f9875314d621ec65e80810f5e0ea4043830d06b60cb42e382150bd5020652b805d13222d0c640808082c7023c000415d8d46000407081710ff2005c35d8481023a00542ff8e5f03fe057425681630f1a2074497836d16922adc6eb8629073a188c6d68d23188e1804213897f1e0202b44e641638d460054070800102e21fe424084ad03fe07341678f0104f20f2440e83a91c35057607085ff023a05665998e02823b0564070c01502c604744ee86a301c20004047848101490476070816300c2000400a86a3033e12040cf89db0d7629ec3fa89610cfa0a9c4e0857d0f1a0c144968939125e24dc49a845910da23cc455811d13da127c2f68731056606d437a881b0fce1f9448c83890b3a1c242e8879f02ba) (ReplayFast.packedGroup 6 0xc45538059013214a40ec84df000200343c880370e46120435186bb00ba04c407e80bb070603dc62581a5128a197447e8b6d119608f41688a6d18a607fc24a8c9d0dc50266000800d0f2200dc39184810d460294605813106fe272a02ccb5100621a8c01b86bb00021c8c240800d0f2201640ec86df0f1a302c2b5892d125e0dfc6088b4913960264296805d093a014c32e81e9020a2cf460489d280b305f45a8403180b202cc2118031042a2cea059c00d006e00047168b8114410266000800d0f221a8c01b8c0b0506145202ccb3b006200040068791006e1a8c02c84df0a5203e4609816b0252008427d840f07060f9c62581a5128a08fc47e86e303fe29b454f4059967600045c08ed68063003435180370f6a0dd429c86bb00021c8c240879102fa0342006c0cb0062108c02c80370e46120435186bb013207640068991148e02cc534852903f902ce0db812701650036065809900b22ccc4698031168a397c2278a8907aa222c19b800d111d026635180370d7600040188d2b125e0164560809882bb00dc0008723090205743514195926a22ac4978b49125a2abc01b80010e46120435186bb10a5049e3a6878c8063032c0938059032a295c0188a69022b07644ac4031832a295c065812700b200dc39184810d46137c35d872303b21cfc296805d155203f405d80cf076a380c0188a6b0f1a24b4497893518222a8c5a488ab1bf232f41f3854d02290656065812700b2064e4008461168a07645998e5f0bd212744634127824e01640b6cb451666397c490415d8dfe39aa093c059166600040208b451cbe0f5444588c711ee1e4c0f881ff049a059a065c00100b20f8c76b405980b2032c4e080590196277400083e3138a25844e38127001a27442bf880100021a8c0ec8529054e17cc4e1859d160e31a4695400d9002108c01b80010e46120435186bb0f1a0fb4496892f1a722bb45518b490a9a37e440c8621019e074c3b08187030600342fa859d034e1f7454c89a4824f2704000804113a625844e3812713a2134435180370d7600046958935115636dc33d849f0e46120439889ed126e23cc4968aed08b2108c04380f3023a37cc17c8985148a2f844e14127806e00043918481093e1a8c35d8d2b126a22ac39886f913da24dc456892f036e02c40ef83ed041610dc219882b0099032e093833f0d4600dc10480cb02ba27bc29481d908461c8c24086bb13f620041b8857f0bf205b41d98d2b1c3a3afc0f1416d9b2e11bc4f5415d80020f8c4f141278d4600dc000820907c61c8c24086bb1a56127c6f8892d125e24dc49a8aed169223cc455816d1352335c4f682b307d60cfc24f8965174e367c67388511be622e202cc00107c6064c4e5815d00b227444e2835d13b901660c989c1032600041f189dd02ba271440089cb138e017429681d9054e049c4e181950cba01642f4419382ba0cfc4f4839513f6064c32e88010a5a076402c85e90939064e40086a3006e000422582d11d9505760ae89e902ba270401b86a30d7608243b6822f032627bc0ad89f083271a8c01b86bb000208243b68723090216946468df1125a24bc49a853b18222bb45a488ab0dfe2eec31189ed0ece140c0c98486845f1a8c01b87230902082435d80010f1a24bc5a489a907ce05b44968c110eda2594058889f1142105c5e68b1e82bb2ad4000815d07c608ba126c001006e1bec39184810d461aec3ce839b105a2bcc11882d10f3507c601b80010e46120435186bb03e2385c16a82db11f223f45578aed123e24cc5e98333093626ea117c001008200dc39184810d461aec3c6892f169205b419f896113a6025c0f4c7530a4a1e4c01a808082bb00041f1815d138904d62b4849908d904be3ce888506d60d24131825d1bfe04bc09a8953123e2aec39c82db095e0d4a0cac6a3006e00041cd882d007e06520d2c0010f2200dc3518c4b128a23f435d86fb0bfa198c6a081e91a7a188410582db07ed065635180370cc617f418280010f3a1aec656882d06c225444aa8233109e21640ca419b85921c7a0acc80f06263ac4166871e826307341674037806e005a032c80305ea069201bc6a302b200040cd8065006e200c17a81a507062e1c49f8aed11060c640ec8faf0712283c37a8449026208bc39a413180021a8c0ac8383170e24fc5768b39141e18544a28bdd08b21e44032856b114625dc50289e906120c1415d834b1baa0ad41318131026a22ec56e8704845f14a407c816b025106de1f68a910f19066e01b819b01a2056400087910d461b1401b84df1702285c339865f07da1e344978b49016618a20cdc037033600040ac87910d461b14032873f049a14b4347805d070638b45c0841b1f3a15ac50e83e7098a1cea0cdc6a30cca17f40ac86c500ca00dc0cd81b71c5a085629480f918263d220dbc6a30cca000426f8b81142e3c343c6419b806e1a8c0ac86c500ca000439f852d00ba0e0c7ce8b8707ce2de20acc159002d05ae07c8c131a250566000806501af0f8c431840080cb019400b40d19c5a03e406b407186d601c2032c03700ca000404cc88f168a397c57880f907860a141ef832d008213ec28f8efe80e30c141cd82bb03361b2a032c6a300e201941c1800118f224fc576887f014a19841e08cf70abe1e447d3816b006e00043c886a30d8a397c2538099065a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc10f898d0c262fdc37984390975037600086a3000a19bc3c6892f1692335c0588aa301be05cc41f83f3102903563d4829d121603c45154059938e28ac30a40378632122c00086a3000a19bc3c6892d032a00344978b4915462bb422c80590f3a338c6688cfd016203540ff8205067e07344c58389195a1e643ee8117178200da06ac0010d460014337878d125a065402c879d19fa0354006892f16922a8c576833f18560f9c1f681cd13162a941c48cad08f22c7a06ac0050d4619bc00080b10f3a1e344978b49154624b406a80dd063e335c45a83e502e501660ca800d02d605c402c81ff067e2784174826d0de632e42bd8145039a262c5a689be80b31a8c00280010cde1e344978aa319aa29bc6778b4912722b5402c84df1702003466b8c2b086e20c41fa830111120e1c1914171832a0c7c0b84195867e25920b8c1cd0d460014337878d125e2d241ee80dd01aa033c551800d02e60cfc1f6898b13d227844df806b1c9221ac546816482d71c8c02c800109be2e04002800d144a172c07041158f9a15ec0ed405980021e4426f80050d46380400f400580b204540028131801a11745a841158262000402c8b8116b205ac00281d3001a04c44c582e910c6210c4ed89c712c205c44e5805d01fa14b408a80bb01de270c48589bf00d625720b8c6a30d6e00340bc8741125d04561c4800d00ba127407e852d017606a4077890b022a269a0b5c00503a600340ae8131800a003422e411580021a8c118882d04790016002805916a2001402c888e800b001408a800d0efa005c24086a30e7a00340b8812783b2049a002c115026205ac002810d00021a8c072c6b70dbd00160ec800d0902001407282ee82d7065408a4131822a00342b5816a822f0ba413c411580b200045c08ed70002016459b40eb81f22ccc10c832c81af28b414e81a480b3035c00680010d460164293805d01d604543c881170262069c625893f0a7203e410e89591d3e0ca4609819d081e3a0c3ba82df164e26b2098c00d0bc214e208bc0eb168d0456000811701d7076407e852700ba02ec08a81310e46003400086a3032a1e44075811d0062253411889331212254c4c583890e8503ae00087910d46003417487230702312c19f893f10962abc13c80eb0f35069e0d3840d1222270a0d3c37b0e4d06960c384ff030601bc0a083de80b3003402c899d1675045e1f1874a80b300042948059022e076406b87230d4606543c881a5034e270c1b78c0a834f0034174898b137e015c724811d12be011c0f641a581ae1a8c08b852900b2065400087910702302a0cac00d02d707640aeca77024f20042e740d7802e003408680d714022e0c0068a0116b1035e294800d002e0bb406b8b8301f208742d5816b182613e42d688e104a200a4151848f0cf1035e294810d001a005c17680d70cf22d6410e816b04b1045e587835e81af1a8c000810d142e19cc4f1896d0a52035c3c885fd008a045c50e8d2b082624b44978aaf1692313c32482330e02049c4e28a0301f205ac741412785fa39ec3528ac6822f04342948b3b198235642d5816b1cc6177479e410d90c6005a072c1d905cd035e00b80d7000102be00b800d003e38b413f8001015e1e4435189ef067e274451c87df08ba28044948565149e3e9c339836f0dbe28243548872803f049c057855d00021e4400b86a3001a057408b80e50ce60fb469588df02fa24b449789371186186c35886c310fe2abc5768aa3156e22b44798961138e27045478a63184e13941438307003e1dac08689571066217441788a1052a0784217833b1b0a1062072c15d001a09fc2ae80010f221a8c4e5821d14721f7c2ff80e5118e19940be8f110d520dbc4398a04822f003413f80010d462804344805d13aa1a5c4e0861303da08c4020890b13a62014292826f0bfa045c3218f3682bb003413f855d00021e44351884306e63e9c2b18aa50cc2199422f4127815e005c0008b810aba00342ec86a2815f02bc4d5411b996a032e28b8510805f09fc01740af80022e040578017001a1a8c59880cb1a5624bc551800d0d463d2c01789dd11d2265a065c00d1662005c7a5802f14ae28044ee402f8dc200ba057c00117020cfc05786a31a5624bc5518c2f15cd02be19f800d00022e045988017001a00044f189fb13d21ffc08d899900ba1a243a840618116099c1ab4037912200043ce800d0d4609945378c2b041a2a6a018c23d129900be4b187ff1d8a290c07089990b9e07546ae802e801b02bc000800d0f2200dc39184810d461aec01886df181615341c18af1168a03fc729892a80b3330429b80f90f0235d2018c0af00620164000800d0f2200dc39184810d461aec030893d0dbe1e34605854d125e0e0c56081d3141203c42ff80cb030502be02c8001001a1e4401b86a3015e24f4605837f0706270c02c8423006200343da80010d4600dc35d8723039a0d7c2e5838f01a30b4463340af80b200040068791006e1c8c24086a30d761b7c3c68c0b125a24bc49a819506fe21fc5518b49156e22ac4b089c713a230c47468d1502ba0fb42aa8203041609f43388d1f13822a6c39c8769106602bc251885f126208e419d40cb82823c02059c38907920266168851480b3003402c809907060db474240a581e2189204cc001001a1e4401b8c0b0d4501863c8806080b3) (ReplayFast.packedGroup 6 0x37631a800081af18f400040d58c160002057c59b000102ae3428000814b1b640004085844a000203dc68700010036006801b13b9003600d800c806f000407c84df16661024349832d0a3e08b447b401b800203e40418677180208947848dc1037900364e083510036003403d80010ff614a4041867718020bac2668037042e04741e18b1906ce191c5ae8245010901ee00082eb139601ec1c18565011e276c043c6bf0cea329a03dc00105d6272c33b867d010600b420e86090842276c35f86750395003600d89c100020bac4e5800d0042218c4ed8a930079008600082eb010619dc6008021005a1dcc1e1841d047a249a006c00700020bac4e586770f222584041804113a6134433d802d0706159479c80b90cea270c00b88d1001900b6000867b0a3e03cc0e6882302462fdc54c8111047e259a00dc02d003607643fd806f800219dc21282e904b200ac1e8401b8cfa000411088fb1396276c00d8178805b00b44e0404783b214a4079858103062b3c06b815708ca17c2016c001010619dc6008425146e0ba449281cf0e2e096411f823d00ae2fe4045811d07be043c09186dd0a3e00b201bc001010600da021c0010086351a01fc00102ea179a01ec6bf07062fa201bc639080e1152018c9c3005f0ea4111401b8002272c51b89250cea127c0aa400d800230047c285e5136e1e0c3d98b5c800f185c000400595da23cc4558c248003001c00d802f14620014000800d13ca010451a851f01d6007e19f89c680372e0c0008b81003e00141f1856503761a8c1bd8c79129223cc01b834113e213443c88fa713d2006c3da80f91ab2100c6ad8c6f08ee16542a283031ea500be003802f13de00bc19f80070e6900be01e8319091600f400280010d46003419f82e900de27ec0178481002e1e34496892f155e2d2401889331b5e08c4208879b03fe212c0238b7280630004002800d005e12043c68935115624dc47988ad125a2bb44b282e9003e00fc4f48c2513e2134428f808701ee039c4258921006209ac025846b1bb20f6a037c33f000a000400f800d0d461e442b283811e723e9c332803f1549011e07384d507ce356c2238eea807f14ac08b808101ce212a01ecf4b00021a8c002800d133a2704037804105d2274c268851f00f6277401f8017007a011c0bc89cb00ba27dc04b821303da25341188933120e2d2424782a10d521bac6838a3f0a11025e28f80ae808f000400b86fb000a01044e9851f09a2258400686a3125a24d404b8aed1156108c3658db7008e0a3c2be86a90156047201ec00d133a0004002804100f6277401f801713a6134400f86a30026056c33d80871a56127c08e892d126e26140188aed115a23cc2be804b1be60e6c3cc803c80f700344ce89d3000a0004351801f0aca01ec05280e5002d02be08e8ec712150296391801f000a159400087910a3e134400682e90d461b7c2b1878d0d521ac4361836f014a15f421180ab023a2aaa055c26904260a8203dc01f000a15940008791001a26744e986a3002634ac7d386df06de1adc35886c30afa01ec00b40a58d4617f44b0892d155e001400089cb03ca275469d8c1880f7147c4b0800500020034459895f0cf6242c088807a80df1a8c3398665000a00044d78012807f1ffc13d4037800a2b7c000401f803e2d1c00f800d08ba14e200fc01f000e00fc098401f806e0004006800508ba007c020833f01e607344e9851f09a2344c094401f801a0ef4002801f000100fe2c6800d039a03cc0c38553007e16b460284fd0ef22b1201fc0f30b1a14ac1fe844d066100f6002849f0d4610c41ed841907d6054a00fc01f15cd00de002800d000202bc00fc0e10e46172a00dc52b0a3e2942003c4df000e007c0024007806e000426f8b811e9600dc00086a30cde1e34496887f001a001c01e803f12ca25847078058800f000435180050cde1e3449b88f3000e157c67f892f1546296c49a88ab125a2bb426f8b81001a02c400d8ce319a221bc40b8cd312fa1ae4419401b801a00dc00086a3000a19bc3c6892f1546001c2af8a5b0516010400d806f00b328e46eb88068037001400086a30cde1e344978aa3000e157c52d80b1006e18ec4968aaf001a127c34c801b11be03642fe86fb18aa3aba01bc6a30cde001c00280010f1a24b4576855f126e23cc4978aa301b6316454784ed07ce139c3b38a6f1dca30bc57e8cff14b618ec5a48aaf032a291460a87db02de0e8458f89e8800f000426f8b81006e3d2c0008005006e05dc351866f0f1a24b457680070f3a338c6688cfd0d962c1c1cd8cf10df2168400080050082003422e896100de121400dc6a3000a19bc3c68937115a24bc00683ed041e06442164007806e003402c8961001a00dc02c82e9039a270c4c589bf00ae01ac055849500021a8c002866f0f1a24b457683890f3224dc479862b02ee22b44978b491546001c6778a6f19aa20cc414806f07da10cc615801b009901be000800500821a8c337878d09be2e0404b801280b328e4052401393a607a44e54007806e0734000800502ee0104006816b0d4619bc3c6892d0e46033c02c806f000e02b406a81830a9a163c2bd801301ba07fc2ff89c30bca284206ec6a30cde1e344978b49154622d479680dc81ab05040648807138501be0e6800d000a33844e189d305d2262c06a83a5137e)) (q (ReplayFast.packedGroup 6 0x26c43aa833f0442005c08789e8804309a4174826f0041028600180a10196039e4d889bd0eaa0dfc67b8bc4800f27444e089c712c2270c4e5855d000d032e22d84d701361144001808304d2088a064c7b309ae2edc0e281130b82052c0d740c584d209bc0f7820c81431144030c2210006018204dc0830a4a1974407841b048a1c4416681130e3e2bd478c808a80c309a417482ad04de102a01cc145053607440e189bf00c100de041865d02b100860578003010609a416081590345006e0de80159d420aa2006c06d045d002606480c50302048404d8076800b163459f40038006006c59d4003801a00143fa80030a52076414b82f680070014001800d0fea19f40cf80a100da020c00d82e704d2069c15381b3083a095430780790c1212ec16686ab0d02091c0458de50b861fa2001c0050a3e134410a800d0a0200dc3fa867d033e028403682e704d20a9c0d98255097601e4355824700060b646f24005801a0554004800d033e0ef405082e7002e008400286a902ea005419f896513ca27c44f089e90b4a1e7424f867502f214ec23c892d126e24d437f839f15da23cc45585d513da3094428401584d2006c0cf806d010619ec68d8015062e05bc01c40058042067c00b826905ce020c132825d044a037c6368015067e25944f289f113d219d40bc892d126e001449a401581ce147c33d8014804309a400d819f1362147c33d802102ea07842bb85091016039401cc98f047a1c7c1618252804319ec28f82690036020c132825d01be31b408e8015909a208c2484009801a01b44348009033e028404182e704d2069c153841d004203dc0ba87c70976005403c86ab137e00e410480411d6500e60418269034e0284006806d029a268401c819b06b1005603680f3039a1cac00a82128043020c13481a700da09743e780df0aee13c41ef821305ca0c5413840098106147c33d84d10012085401040bd8b1a0a8a050c2bb00190086041851f0cf61b24065400d801a008200fc23f04cd003600f800d005b07643fd8461014100360068021968e0082006c02d148e27ec19f800c805b02f400f802d0042023c00b82e706f1011e1a389e8805b02f400f867d0f5e0ea42c8802105ce005c0168a811d5100b613482e70106073401683c9083a093c3048243008d0be608b818714b102f60108319003e02f4245400989a623d4004821508ad0a5e2db85710be509f63fd87af07521a7205ec67d010609a40d382c105d202f412c825309a61eb402b823f047a1e0c123808b17f2115c06480c50b8606ba010c01b138e003200fc01f004109364f28f4505f60bf462389c6803f279400d801e845f03dc0ba8cf4844b01b42c687ce82f709a4041829682ab01b443440ab8156005a0a4c23d07bd048e2df87e481d7127c0aa4021801a0c64245800d0632008453b404784d2020c13281730d3603ac37840438a5203cc2c0824d008d0086021800d01060cfc00b826905ce0c1c4f48675021e00841c08ca517d1043e33a85cb071e1b7c1688565168102f60b982250425010e431800d067e010c10c80e7010619e40d3816f078608bc1bf82f505f21e4405e8c790aca24fc4a48aed11e6043c2ca845b0a7e048c55889f08247147c33d811110cd043e2b28791101613f44f880e50b4a35ec0bd8a7e817b1c8c012404385ea020c33c81a705f2010c13e817304a6096405e84d3047a015c5fc83df0116039c087814902461dec2788bb71ba10a5e132815502e500562698145002a279a004c7b3052d0006004800083f707ec0004307965a000208cc11900010b861708000847708ec0004303880a0002180cd9500010be6468800085ef1a4400042f191b60002007c00f000105560aa800085df3e1400042ed90ea0002175c9a300010b9e175800085bf138c00042d7908a0002167c4f30001086e10d800081732b8c0004007800e02e2164c86500010b0621280008443088400042bf8dce000215dc54900010ad60038534855b18dc00042a5933e0002151c47b00010a763038000839f073c00042998e4a000214bc60d00010a56532800085271ca4000429185320002096c00702590a3e734800085130a5c000406d80da0002142c61f00010a0e50d8000807300e4000427d9996000213dc0070a35015602a800084f3118c000426f9c720002136c5fb000109ae3c2800084d319dc000426792de0002132ca790001020e041800084c71e2c000425d8e36000212ac9930001093e4938000849b3a4400042458e26000211cc717000108ce1e28000846328cc000422f91f60002080c101000108b64738000844f244c000404f809e0002112ca150001088e6c08000843f0efc0004219911a00020d1c1a30001085e50f8000842b2fd400042139d5a0002107c9f3000108364b38000841725c4000420986aa0002102ce890001080e736800083fb2f440004027804e00020f8cd03000107a6680800083cb35e400041e3963a00020f0ccc30001077e0038d0a83b71c8400041bd851200020dbc2c1000106a661d8000834f300400041a5915e00020cec007162d06463668000830f1b5400041758da600020b9c639000105c6317800082df085c000416b844e00020adcac30001055e34180008283001c1fc41318db6000208bc6e9000103de372800081d7101c00040e58c62000206fc6330001) (ReplayFast.packedGroup 6 0x157c06d8e2109cd00ae19f802a806f00dc030c7f500da19f41478107022900ae00380090fea067c03680030cfa020c4e889db004a157c1348255006e272c11181790cea127c3548937126a23cc455802a806f007c5fc867d0006020c13c830300ba00dc0908103017e030414840378fea01b406383ad03561fa2012c06d0b0a0092015c5e30ba10096036828f0f9a15ec5ae40098006001c33e808304d2007c00489ef13f627042ae8bf910860dfc01289f1006e27a420e802a806f131400f8bf910860ef4034855d04d2017411a8017006e1afc49f8945063a30445ee887714c632f41f380cf024204140618b91030210447d6843f08ea1302012c9c1000627bc00f8bf910860dfc18189e900c209a433e84210ff20bd40338757074e0092015c60908420182004c009000e007c5fc833f14ee09a4001808f002e00ac35f80730a5e272c172815080e7023c00b8269003e2fe401586bf13a6000c4e8855d0cfa020c211805d00aa235c477891d0b4e01cc7b58cff128a2f745318cbd07ce033c0908105172210442438609087e0b543254073810609a400f8bf90006274402a88d704f20174047801717f200ac35f89d30aba01cc5ee89450f820a040f4878f0752179438e83b680e7298c65e83e7019e048408280c31722060c0b2841108fe3eb403b405580ba023c00b802b0d7e274c2ae8aa3156e07cc53187c10502033c1f381e90f1e04841d480c30d7a0f2406f805506b5002619f8007001101860438016804b048c01240098a02004c181800313a2007c5fc8269011e005c0bc892f126e24d455b88f311560024015c2e90582262c015825880ab1a840fc82bc803f19f4345801e808307341d483c91532044c2e287d2806f1afc0dc40098cfa27744e5855d122a270c3d783a90b22005c35f8675093e1cc444385d0800f001c02a8061000638b4041826903e2021400481731636005c020805f143a19ec01b8a170cea03ac0bc4061967601560458007033e0ef403680030576005c04f89ef12ca27944e080a113e20154552834502f215342a7855f125a24dc49a88f311561f3c354808880ab001c0cf8003013e27bc4b289e5138202844f8826b00c2108c00b826900aa02b40ba81d680c3005c3c680b100e624b202ac05d010609e413589e5000627bc13482bb033e14c403988c91dca07342bd8bd900aa01fc70582f3043201841e4407380ba108c2d284c5002e30445e68ee9082201cc0828cf30ab623bc4788aa310f232f47c084c0815b1694262806d0f9e098c2a683e7094102864f28965000627bc0cf801704d20aec33d8303154a19d40bc849f016224b449c893502f611645768ad503b607fc10c82d105b602b426c829105f60c5448689e106461e7466880db039a32ec09c409f833e005c13482bb0006010419f89d3002627444e389610cf619d40bc849f016224b449b893502f62bb445681db02de05ac16a82db1216136414885e513860e6c6688db50911022e13481a9168a078c0428311004e0f7c1194089982216945e68ee919e601cc33a849f1b3e27b4159818b10a101ce04484170df2054a030c14d0775015603b808b027e0612003c003000e38b402f874a800f001c1348003010601545998085047e08f40b98bf907be2aa414e80f504de01442978a9902260482004c08504c9001e001806101ce002428080070d5229dc1818791004a005c039810f154901ce00189d1002619d40be4025826206440eb40078cf601841de8003060629dc1348025000e2a9419f89ef13c201a448a893d129625144fc8ad517ba0bd4175826f014201cc06d809f192501ce0888bf904d2038c435807301150286490823d041901ce00180830276060475080de804b09a453b830300c2000c0398aa5067e0dfc4f7855d174a158c4a2867517ba009406d856f013f2cd40ff83e701ad01ce53b879104d2002418180610006020c4e889cb0aba027c0bf838318f23ce449f894b128a19d45768bdd002e18ec0508073019e2cd41f380de80e719ec1758bf905ea0f44134826f0bca01cc02b886b03da044448540738cf60bac5fb826904de0e0c63c893f15da0c0c039808b0226032c06686f50e8a393c241859d035e051c0a4820c819b09a433d80830c1212941f0850b12e9032e0eb84bd0cfe1d62050c2f504de1e4479c855d12c2271c1c489bf141e3d7402b86f5051207b412c8759121607fc258811103ae21ac34687b10d4e033c12d8bfd166a1dac3b383ef07d207ac54d409f92c2271c00189d104d219ec0e6809f12a62ba40bc801705ea374413789bf00ae07b4485811101c621aa04fc1cd04d2020c04d8179002e0bd46e8826f071226fc50780570dea07b4304875907c2027c287409b8aba1e441de892f126e2adc47982810f121afc35a801710aa1e4454781cd077a374417a8389137e283c04686f5037e3c52030c00900c2088400a4061822e061c0eb4021800609a416082e9055a01841298ea108a609da00ac00305820ba400a82ac8013000c228845b01421aa401086f101ce19e4298845b077a000c33d84d7013629dc17a82eb019609bc5fc80ad022205340f4800717d20cfc5528a5d127e25144f7896513ca278422c8bdd00d2002406d88771ba23914103838907d2097c5f1400988a2038c0a180090199032e17a80c48043028435480af0042))) (q (q (ReplayFast.packedGroup 6 0x26c44e085250d96270c15380551c321f1c2c9822d08b615140a685e505c205a406e40558006001c02e807b00da087c3e78c9701922f4c54c84951c1a0394222405380060734003822100621bec334806d084601ec02e8bd91d9e0b4402d8b5b125a24bc49a8aaf15da2a8c45587bd07261ccc39b86a90d5e1b0424a87cf106611142a688a107ce298c27284151b1d00c6591800302ae001c052811e804f01b43e680270f9500be1ae8007800e008401840078062015400180530402086c003807d00c2005c35f802f111e15ac1c1852d000619a403d805d0526079c22140558062000c01780550cd2000c149822105a20e0c09940558006086c02a400780a61fec0ec852d005e16e43c385f31d6e001c2cc406380f6317a018c05303b200bc1738001800614b403d805d01fa0004018405580aa01f400b806180a614b40178ab90966055c657832f0a7e166202ac0530a5a005c55c84b310063c2c0148b611a09014e001805300aa086c534802f00f60214599811904763bec170801705da05cc06783e70a25015653b8053805e1594211805300ce046402a822080a70b9c017856500a601ec110838300c227044f889ef01b631c401c8e070eca005c19182f503fe3832030c02f04420e0c2b2805300c20cfc4d8405380a6018c53b405380c6014a033c38316662d1451c822a80c7149402e88cd0525014e017856504420e0c0298061811e015601c801680a7000c110838300ba01ec2b285250f222e944a2894917ba23cc02d8519002e0bd413781ed16da044405d81250362033c2eb87a3166900e60018669195100be01c873f14ee00e40018055002e088435f86690a5a074c1de805b005e05dc1bf806900f6017405d82191c1a0b4454c80b70b7a1fec2f9402f8006088402a80170cd214b40e980610ff600bc19f805303f601ec4e180bb1f1a2db44a3816f03da22ac70582d11532091c09583fa80c3000c1108055002e1c0c16280030442015400b81d300f6017403080991d9d01562968ab90966200c2ba8ae08083387c0014039807203c40f1403980b6088453b80030aba073403d8039002e19a45ad86bf125e329c36f81e906fe01040e5877100a900e60e6803880b70b9c5a8404f80f622fa01cc00302ae01746e882f50ea1002603d8085001206a43bf8172806f1ddc3bf80d519e9005618880e9064d004e2d88b90800f1fec3d685b7066a1b3a001c08b1676001c00980150005007e03680f71cb1000e01181630fe619f40368003010609a400f82551b7e00e403183ad048e2a6402d8037044605d46f285730b6e013c22b84db1d320a4202dc27900f2016c52640638fe619f403687e905b216dc6f240398fe601b41d482c7079d00560018015166d00de0b781e4802b001c009802310020aec001809100da020c134801704aa07641538037044605d400a89ef1382083c4f48cb913c2036c33a878d0b6a09b410889f0802b1aa40118003067e27444e389611396270c33a878d060a0e6c4968ae908b22bb4031801507de04ba01bc003010609e4296805d01fa00c605d81028057200476e8f55004f15cc0f04023900201b42c387cc80432ccc5a283b5004d00561cd807100c60fa436081348027022c0108013002a29dc001800709160cfc0ec87fb099a27bc037801701b615ac7b9894517ba2ba4702817913e20c0c4f4401b815e006a010ca770006004c5c08b57002600541c08003000e008419f8aa513de15ac2b188630cea005a010c791002600541c08003000e008400b833f04420c0c29689ef0d7e27c4011856b098a315a011c0cf01010086003880305ea34140148ab88027008c33e8015000627444ee856b1382001c00f80131396008400b867502f21b5c49789c3156e3dcc1a88dbf04f9004e01189dd138200541a8800313a215ac00383bd099a005c110801317be3dca011c01513ba000c5c089c513a215ac003802307062e944a28bdd15d2004c4e581790219004e4e281d90006274421180fd11aa004a011c26900062e044e2808305d20b041108022804319e40104015802a2cea010c021010610843fb8285074d008633e808308421fdc2dd4015800e005401b87fb005e133400b80e100420de453b402193ba00c449e89ca802b00e401b8007002a008453b806710c600ac00b406784d2000c04182e90582008e30981a2804327744e589c3004224f4086402183a609a4001802105d20b044c581cf0c2608e416583bb0aea08140e080e3018900560038037002a218c00b8023005629da030c3a516cd00ae3c8837f0d7e2a043dd402390c6005c00a81d304d2000c4e889c113ba272c35f867502f21b7c49a854d0aaa159c455865b0046107401580e301de242c0b7823d040a093a015c183027a030c54c886b1079008e00189d1139605e44978ab7125a2bb43c88961138e09a428085230cf6008c0c483a315321f74507826f0b3a1bd442684a51215008e52285410742283a00ac1d3077a000c1748015022e061c01581cf05f2008c49d4037806e2cea01cc48b00062cba01bc00703a609a4296805d0176014c5b6816f1d1500ae2ba8038800f022c0038b3a804f26d419640078116001a004c1a903c62d14188802707bd001e00380090056067c4fc87f51382083c00189ef0cfa00dc4f481790cea127c49c892f02f6018456a8aa303fe) (ReplayFast.packedGroup 6 0x2ba455188f31156065437e833f13c20f6402483ad048e023402b81d50032157c06d85d7036a13aa00cc0030036278400c8a9902f22ba41ec8669093e24d445586fd125a065449b88f3115a3044000804513de06b401289f1082639840268db2804b1e1c28f84d11d6a08640128920803305e449b88ad12722b5400c820705fd0126001800102f224dc45689fd11e624bc551892d18221fd402489f11dca104c027804b1922226a027c003126e23cc456849f0fea19a402489f10826012c15a402583ea094200ec003000a00cc3fa80070002272c01282a71386127c4e0896102c619a43918179125a24dc49a8ae910fe304445688f311560f6437e804f075a091c1d5808d00ae075402989d313be14bc7308db30826137c00e804d992201340968827150a06d43b74053800627043fa82a713860c14012806d0f0e014c4e8855f0ba216743f287ef1452114c22d886080a72a644e081ad0a3e025c0b7815e809f000c49b88f3115a24bc551892d155e304400089cb093e1fd401289610092274c7308db308260074648804b025a157c31d83648097000c49a88ab126e23cc456849f0cd210a4542834d0e7101263fa806d0f0e0b4c3f483d10b3a1912019c007000a00cc000801b032a012c0e6800914ee0cfc35f893d13c201241c7404b800605e449b88ad13fa23cc4978ab7125a2abc24f866914ee0e042b285611b7a373479c8cff0bae17444198761036a238c45c85b31bde2412019c007000a277400089cb02f224dc479892f156e127c01986bf127a3aa4069838e80930b4414640338012159457285d7138606c412b400980060ba416081cd1316091c02b806b04a2123c14f40079646001400187f9000202ac17a800701521c545fc400780061fe400080ab05ea0f44054870d009100160018005000e1bec3348b5b125a24dc49a8aaf15da22b447988ab0f7a0024019801b0077000c37d8393093e36dc01d87370dfa1b0435782db137622e45d3818d1b3d00ce1de82a30a9a006c0018b5b126a22ac49b88f3115a19a437d849f1bea00ec39b85d70b52024c4378003055e0ac426e401b80022a92004c0030df62d6c4968aed0cd22abc3de8935115600044b089cb0012013c4e0400980061bec5ad8935115619a400089cb093e1cdc49b88f3054615346fa85d70b5206c4049800312c20ef44c5886f07120abc26e40078036001600180050002002437d866916b624b449a8aaf15da22ac3de80070066264452b804f13f500ce00186690f221afc0be40078006002437d8669000a2d6c4968aaf0f7a24d4455893711e624bc55b8aed0e46172c019800701c100ce00186fb072619a400083bd13ba272c3c88d15141e1ab424f88330e6e2c2443882b101260b72004c0050012012c53b8003000200cc3368aa480130024002404b800600044e3896113ba272c2ae866d0f1a158c36f892f0d522adc00489150706270c4968aed0156026a004c4df001100ce2ae837f0ac50026000801705ea0022003cd4514ed00160038033000a2d3a00dc0030002005c05587ff014a0c0417a875f08e2028a002c0030002006c37d86690096001419f89e913ca25943c6849f125a24dc49a8aed11e622ac1c98054800b000c00d87230002001419f8eea8097000c03682bf017a236417482c1052a07f41508075091e0a6200dc00300da000400b80ab0ffe029400d4033800600044e3896113a227044e589b10cda001401986fb093e012c02988ed123637cc02acdb70e6e1bf436086af05b62e9c45c81b51b3d014e001866d12c2271c576804f123e2ba45ad404f80061bec1c9849f1b6e1cdc37e86c10d5e0b6c09b89ba8097000c268851f042a00140368001008a0afc15188d905d20b0408d8295036e01d427a8e488067000c036800103be005c05587ff00370bd411b80a3001d001e0038b5080130b0400b80ab0035001e004800714ee000c0008d45128a2a9457481c68013001c01987230b96038442380030cd21bec00087910012127c55240339516001a004c6bf06fe34f2003c003000227744e089cb0cda1e34496893515da22ac00387230df6127c02085cb0e6e03444e14007800600044e5866d0f1a24dc47988ad125e2adc4968aed0f2226c44ed827b05ea09bc003856518f21b7c1c186a905820a9415481a500ae01d2003c0030a3e134400089cb0cda25844e383bd01e6073459f8aff09f604a45fb854d0b162d741f3804b05562a3c3468433187e0252000c007084600240c98000805f00cc0814023800619a43ce86fb0fae2d6c2ce89350bee22ac43e4001801200bc0ec80070002008a018c02b138201044e1400980120b9c001800700a600c40d987f500f60a9c027805b01b62d6c19f8939125e278456a8aa305fe3b940ff89f105a63832027c003000e014c3fa82a700ba01ec01881b30cd21c8c0b1806d13a227044e1855f16b624b44978937126a2ba443f8aa311e622ac1ec804f00aa1f2403180610b262e54238844480c71dc43c38203075e274a027c30503120e646948747009d0186001845b03b901560018961138e1aa40f08531160a0b4416a8751090a32241e840538006014c11080310df619a403d805b16b624b44978935155e2bb455188ab00aa0cfc1be8ee501b627c459a826d0a4a0f9c324841100c50156001805d00f61bec334800700da)) (q (ReplayFast.packedGroup 6 0x24b44978ae918222a8c01680250052009c1f3883302e6238c03d800900322a5a002c00f000e00340098017000200cc3f9801f0682006c036808500220ca43bf877518de09cc002805104f2002c1788a970dea1c643c68603081e24b44f88121020a00ba003c00f001a0c640008341051605dc4f28965010a00443168013002e006c01181bb006a2d94497893715d20e341c58aa311e600b401d8cff00622a1440d88b9113a00ac01e801d0281000e3f9801f002601b404285b90f0e000c00380b9042e01ec2774013966600dc17081f0801f00340428011001e00fc00083630026005401c4013807e003c008800d010a00041b18013068203c439f8a2b068e2a5a01fc00d010a2ccc00b80ab006e0b840b98b4507bd0046006821d00020d04424400980120042001c7ef000500f6143801080771cbc00840378506000a01acb5b000500ce02f801080632bbc008402f9cee000a016c3d9000500ae6758010805314f4008402788ce0042012c4e90021008e2af801080431314008401d81b2004200dc669000500662098002802b15ac00840138022157401c40119356003407c81e2800300043a5400f80021482006cb8300022d62003c01f00da0014006803701b90016001845b16050006000816d00090006007802d000a02142ff800f00220064000806d0f9a1614196826101f2164a000c003000a027400a80850bfe0bbc334800114ae26445238a13093e0c140098a6b08260684003801b111e14bc2af878d098a0b9449b8935103e091c47988ab0b3e012c67f86fd1171006e00280850bfe2ccc00a872301f237045808c130652248c3bd803f02020184076859480330044002800f0fea0082009c003093e021433485010416223c2af878d125a24bc49b893515d22a8c47988ab07b218ec67f85d10bae1bf40c784eb10360ffc06c88eb102616cc30284c708e62b1a008c015000a02142ff82ef0aca004400c81e9007100460018015000a02142ff866900ce00443cb8f38801f00540078003000a02140b3879d15d5003e0018005001e27ec4f2800113d20054334808505de06a4196878d13c21dfc637892d126e24d43ce803515da22b447988ab19e208c401d8389100237b2008c00500020bbc502400f800a003c177801503b200440008013008e3b82009c003000a0bbc00a87910002004c01e8703128a042c50240138006009400a4011801e001418c81770022000c0e98005003a1c0c7424011801e019400b400f800600443c880130aca00540078019800619ac002899d00b21b5c44740158006001459980850002005c055828305c205cc0d183df01f20b2418782ce801f3dcc35f800e8027001400a8b45010a0cb419280ff01f61dfc5d183df05bd004600089e9000600140008085002229540ce828302b62ccc6e088c680230044000800505de28141b7856504ea0102008c0050002078c5a280151a69003e4a388ab1b6d00260098d98800b000c00280190012003c39181d90ff600040fd8023004e0ea41d6824707562a643a88a7702ba06cc036801f00360b940e487c902ea0f1c514817103ae177c0084027800607ec007872303b21fec0008045181a0f4454c82e30b7a19043f5883b0dea18fc514852901aa114c3d5848d0fd217d42a68223049606dc7288121020a29dc0d98aa5067e27c44f78e7701b6232465e4023800a006400489dd0ff6009a008c7e504a21dcc120854b0022053a00dc003003e01b402280b50b721e1c2918bf7014e1fbc75a802f072e085a004c0050032002400780010036008c1d483788047000c33481d90ff60f441688a990b7a1fac37a8d6707f5006e00181d90ff60004022884305d20f44123833f005227ba007c1d90ff602ac00b800f193d002600d89c10ff6002428280030e4600044e5866d03b21fec0228c0d07a20b4454c85bd0c821fac41d89d30dea14a420983fb13a22b6448f4009800627043fd800100120ba416082b91386008c0fb4029816a0eca011c30503b21fec496892f10fe2adc0af8d210a52274200dc9db03b202ac17a8faf001f0bd43fd82470972003c3ae80290ca90066002801b0032043401180030cd21bec0ec800116b624b449a8aaf11561ef40158801154a104c6a48e771aa6366c37b864f0c0a0e2419c82b707a2217c1688af9106500ae0018aaf0df6295c4fd84131cee366c19c864e8047000c4ee89c10056270c3ce839b04910066002801b021a00640ec804300061e4405982488033076400c815d003b000c00e879119e1006600b800304fe02bc40180ab044e0064160861305ae12e4129807510ad006e002801b00622f1401980030a46010c0ec8a77067e200415389e10f3a008c6108cf08087000c0ec86690df61e4435f837f1c7a225c49f82d115da32ec507403383b205740ec83b100660e0409380030f2219a437d878d0a7633c42b1892d125e065c2ac856d049a2adc2d78dbd11c900ce0ec815d0e46010c0ec83b080630014086401b8006001400089cb021a00cc00d803112a62ba40fb401b800619b44b0801b13b900ce0018005021a049c4ee879103b20096678801d8712262a00dc0030d7e1e4428a8cf10fae1b7c16a82db032e14cc40d81608033200c0704007873204240cc40058006001401981630fea01b40038669003a06cc153801b093e05e44978937126a) (ReplayFast.packedGroup 1 0x22003418c8b33010a003c0098017000200cc1a089e502ee0a2c0038005019e03d411482e11242000c4f88021006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483201 : (runProg 6 (evenMask 217) (s2483201,get4 s2483201 0) p2483201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h76 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483201 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z4051,Z869,Z869⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z321 71),Z3589,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u101 Z1941 101),(R u84 Z2683 84)⟩,⟨⟨Z486,Z3782,Z486,Z486⟩,(R u57 Z1244 57),Z2170,Z2817⟩,⟨⟨Z700,Z3922,Z700,Z700⟩,Z1519,Z2368,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4073,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1817,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3644,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1124 u94 94),Z2029,(R u101 Z2736 101)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z3829,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1305,Z2254,Z2858⟩,⟨⟨(R u71 Z740 71),Z3967,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1571,Z2385,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),Z4094,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1868,Z2597⟩,⟨⟨(R u65 Z422 65),Z3691,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),Z2061,Z2769⟩,⟨⟨Z631,Z3874,Z631,Z631⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2307 101),Z2889⟩,⟨⟨(R u76 Z785 76),(R Z4017 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u28 Z1611 28),Z2421,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z261,Z3501,Z261,Z261⟩,⟨Z1030,Z4129,Z1030,Z1030⟩,(R u37 Z1906 37),Z2647⟩,⟨⟨(R Z464 u12 12),Z3746,(R Z464 u12 12),(R Z464 u12 12)⟩,Z1210,Z2126,Z2794⟩,⟨⟨Z659,Z3903,Z659,Z659⟩,Z1503,Z2343,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z814 1),(R Z4034 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2470,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4056,Z882,Z882⟩,Z1758,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z331 71),Z3604,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1095,(R u37 (R u7 Z1973 7) 37),(R u84 Z2692 84)⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,(R u57 Z1253 57),(R (R Z2195 u44 44) u59 59),Z2832⟩,⟨⟨Z705,Z3927,Z705,Z705⟩,Z1553,Z2372,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4079,Z907,Z907⟩,Z1824,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3653,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),Z2034,Z2753⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z3840,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R (R Z1338 u92 92) u122 122),(R u76 Z2262 76),Z2863⟩,⟨⟨(R u71 Z748 71),Z3974,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,Z2392,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3452,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z4100,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 Z1885 37),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z430 65),Z3707,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z2773⟩,⟨⟨Z638,Z3878,Z638,Z638⟩,Z1469,(R u101 Z2320 101),Z2897⟩,⟨⟨Z794,Z4021,Z794,Z794⟩,(R (R Z1653 u92 92) u94 94),Z2432,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z285,Z3527,Z285,Z285⟩,⟨Z1054,Z4138,Z1054,Z1054⟩,(R u37 Z1911 37),(R u60 Z2652 60)⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,(R u84 Z1219 84),(R (R Z2141 u44 44) u58 58),Z2798⟩,⟨⟨Z671,Z3907,Z671,Z671⟩,Z1507,Z2347,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z828 1),(R Z4038 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,Z1723,Z2475,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4061,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1765,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z341 7),Z3618,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1101,(R u101 (R u71 Z1999 71) 101),(R u37 Z2712 37)⟩,⟨⟨(R u76 Z523 76),Z3816,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z1271 121),Z2217,Z2837⟩,⟨⟨(R u7 Z720 7),Z3935,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1559,Z2376,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4085,Z917,Z917⟩,(R Z1843 u44 44),Z2586⟩,⟨⟨(R u1 Z392 1),Z3663,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),Z2053,Z2758⟩,⟨⟨Z605,Z3860,Z605,Z605⟩,(R u28 Z1344 28),Z2276,(R Z2880 u64 64)⟩,⟨⟨Z758,(R Z4000 u91 91),Z758,Z758⟩,Z1595,Z2406,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3469,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4106,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 Z1891 101),Z2630⟩,⟨⟨Z446,Z3713,Z446,Z446⟩,Z1182,(R u121 Z2093 121),Z2783⟩,⟨⟨(R Z647 u69 69),Z3882,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2332,Z2901⟩,⟨⟨Z798,Z4025,Z798,Z798⟩,(R Z1657 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z293,Z3546,Z293,Z293⟩,⟨Z1064,Z4156,Z1064,Z1064⟩,(R u101 Z1933 101),Z2659⟩,⟨⟨(R u76 Z478 76),Z3760,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1223,Z2154,Z2803⟩,⟨⟨Z677,Z3912,Z677,Z677⟩,Z1511,Z2356,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z845 65),(R Z4042 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1728,Z2483,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z4069,Z895,Z895⟩,Z1791,Z2544⟩,⟨⟨Z360,Z3633,Z360,Z360⟩,Z1109,Z2023,Z2722⟩,⟨⟨(R u76 Z579 76),Z3825,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1288,Z2221,Z2847⟩,⟨⟨Z728,(R Z3963 u91 91),Z728,Z728⟩,Z1565,Z2380,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R Z940 u20 20),Z4090,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1861,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z405 1),Z3670,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1148 7),Z2057,Z2765⟩,⟨⟨(R Z621 u5 5),Z3864,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1358,(R u37 Z2290 37),(R Z2885 u64 64)⟩,⟨⟨Z773,Z4005,Z773,Z773⟩,(R Z1604 u91 91),Z2414,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3486,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4115,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1899 101),Z2642⟩,⟨⟨Z458,Z3719,Z458,Z458⟩,Z1197,(R u121 Z2106 121),Z2790⟩,⟨⟨Z652,Z3886,Z652,Z652⟩,(R Z1495 u94 94),Z2339,Z2908⟩,⟨⟨(R u76 Z803 76),Z4029,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2462,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3568,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u101 Z1937 101),Z2676⟩,⟨⟨(R u76 Z482 76),Z3775,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1228,(R Z2166 u122 122),Z2808⟩,⟨⟨Z687,Z3916,Z687,Z687⟩,Z1515,Z2362,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z854 65),(R Z4046 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1735,Z2487,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3310,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z871,Z4052,Z871,Z871⟩,Z1753,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z327 71),Z3591,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1091,Z1957,Z2685⟩,⟨⟨Z491,Z3783,Z491,Z491⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z2824⟩,⟨⟨(R Z701 u94 94),Z3923,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1520,Z2369,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z4075,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1818,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3645,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,Z2030,(R u101 Z2742 101)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z3830,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R Z1313 u58 58),(R u76 Z2256 76),Z2859⟩,⟨⟨(R u71 Z742 71),Z3968,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1572,Z2386,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z4095,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1869,Z2600⟩,⟨⟨(R u65 Z424 65),Z3696,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2064,Z2770⟩,⟨⟨Z632,Z3875,Z632,Z632⟩,(R u60 (R u28 Z1407 28) 60),(R u101 Z2310 101),Z2890⟩,⟨⟨Z787,Z4018,Z787,Z787⟩,(R u28 Z1612 28),Z2424,Z3187⟩⟩,⟨⟨⟨Z264,Z3505,Z264,Z264⟩,⟨Z1032,Z4132,Z1032,Z1032⟩,(R u37 Z1907 37),Z2648⟩,⟨⟨(R u76 Z467 76),Z3752,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u84 Z1213 84),Z2135,Z2795⟩,⟨⟨Z663,Z3904,Z663,Z663⟩,Z1504,Z2344,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z817 1),(R Z4035 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4057,Z883,Z883⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3613,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1097,(R u37 (R u7 Z1974 7) 37),(R Z2694 u124 124)⟩,⟨⟨(R Z514 u12 12),Z3789,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u57 Z1254 57),Z2198,Z2833⟩,⟨⟨(R u7 Z710 7),Z3928,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1555,Z2373,(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4080,Z908,Z908⟩,Z1830,Z2573⟩,⟨⟨Z386,Z3656,Z386,Z386⟩,Z1129,Z2035,Z2754⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,(R (R Z1339 u94 94) u122 122),(R u76 Z2264 76),Z2865⟩,⟨⟨(R u71 Z749 71),Z3976,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1588,Z2394,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨(R u84 Z1009 84),Z4102,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z431 65),Z3708,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1172 71),(R u57 Z2076 57),Z2776⟩,⟨⟨Z641,Z3879,Z641,Z641⟩,Z1470,Z2325,Z2898⟩,⟨⟨(R u76 Z795 76),Z4022,(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z1654 u92 92) u94 94),Z2435,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z287,Z3531,Z287,Z287⟩,⟨Z1056,Z4145,Z1056,Z1056⟩,(R u37 Z1913 37),Z2653⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,(R u84 Z1220 84),(R Z2142 u58 58),Z2799⟩,⟨⟨Z673,Z3908,Z673,Z673⟩,Z1508,Z2348,(R u57 Z2928 57)⟩,⟨⟨Z833,(R Z4039 u91 91),Z833,Z833⟩,Z1724,Z2476,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4063,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1773,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z342 7),Z3619,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1102,(R u101 (R u71 Z2000 71) 101),(R u37 Z2714 37)⟩,⟨⟨(R u76 Z526 76),Z3820,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u121 Z1279 121),Z2218,Z2839⟩,⟨⟨(R u7 Z722 7),Z3936,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,Z2377,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z4086,Z932,Z932⟩,(R Z1844 u44 44),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z395 1),Z3665,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1139 7),Z2054,Z2760⟩,⟨⟨Z606,Z3861,Z606,Z606⟩,(R u28 Z1346 28),(R u37 Z2278 37),(R Z2881 u64 64)⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,(R Z1600 u91 91),Z2408,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3470,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4108,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u101 Z1892 101),Z2633⟩,⟨⟨Z447,Z3715,Z447,Z447⟩,Z1184,(R u121 Z2096 121),Z2784⟩,⟨⟨(R Z649 u69 69),Z3883,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1487,Z2333,Z2902⟩,⟨⟨Z800,Z4026,Z800,Z800⟩,(R (R Z1658 u92 92) u94 94),(R (R Z2458 u44 44) u64 64),Z3211⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3551,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1070 u69 69),Z4158,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1934 101),(R u60 Z2661 60)⟩,⟨⟨(R u76 Z479 76),Z3762,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u84 Z1225 84),Z2158,Z2804⟩,⟨⟨Z678,Z3913,Z678,Z678⟩,Z1512,Z2358,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z849 65),(R Z4043 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1729,Z2484,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z4070,Z899,Z899⟩,Z1799,Z2548⟩,⟨⟨(R u71 Z361 71),Z3635,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,Z2025,(R u101 Z2729 101)⟩,⟨⟨(R u76 Z583 76),Z3826,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u28 Z1291 28),Z2222,Z2850⟩,⟨⟨(R u71 Z733 71),Z3964,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1566,Z2381,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3397,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),Z4091,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1865,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3674,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),Z2058,Z2766⟩,⟨⟨Z626,Z3866,Z626,Z626⟩,(R Z1367 u59 59),(R u37 Z2291 37),Z2886⟩,⟨⟨Z774,Z4007,Z774,Z774⟩,(R Z1605 u91 91),Z2415,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3488,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,Z4120,Z1023,Z1023⟩,(R u101 Z1901 101),Z2643⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,Z1198,(R u121 Z2109 121),Z2791⟩,⟨⟨Z653,Z3898,Z653,Z653⟩,(R Z1496 u94 94),Z2340,Z2909⟩,⟨⟨Z804,Z4030,Z804,Z804⟩,(R u37 (R u1 Z1677 1) 37),Z2463,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3569,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1077,(R u101 Z1938 101),(R u84 Z2677 84)⟩,⟨⟨Z483,Z3776,Z483,Z483⟩,Z1235,(R Z2167 u122 122),Z2811⟩,⟨⟨Z691,Z3919,Z691,Z691⟩,Z1516,Z2365,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z856 65),(R Z4048 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1737,Z2488,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3311 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,Z4053,Z873,Z873⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z328 71),Z3593,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1092,(R u37 (R u7 Z1962 7) 37),(R u84 Z2686 84)⟩,⟨⟨Z493,Z3784,Z493,Z493⟩,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),Z2829⟩,⟨⟨(R Z702 u94 94),Z3924,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1521,Z2370,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z4077,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1819,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3649,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),Z2031,(R u101 Z2745 101)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z3833,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u76 Z2258 76),Z2860⟩,⟨⟨(R u71 Z745 71),Z3970,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,Z2388,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3443,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z4096,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1870,Z2601⟩,⟨⟨(R u65 Z427 65),Z3699,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2771⟩,⟨⟨Z635,Z3876,Z635,Z635⟩,Z1447,(R u101 Z2311 101),Z2893⟩,⟨⟨(R u76 Z790 76),Z4019,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u28 Z1618 28),Z2427,Z3192⟩⟩,⟨⟨⟨Z267,Z3506,Z267,Z267⟩,⟨(R Z1046 u5 5),Z4134,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1908 37),(R u60 Z2649 60)⟩,⟨⟨(R u76 Z469 76),Z3754,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u84 Z1215 84),(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨Z664,(R Z3905 u91 91),Z664,Z664⟩,Z1505,Z2345,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z823 1),(R Z4036 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2473,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4059,Z884,Z884⟩,Z1761,(R u121 Z2523 121)⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,Z1098,(R u101 (R u71 Z1988 71) 101),Z2700⟩,⟨⟨(R Z515 u12 12),Z3791,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z1268 121),Z2203,Z2834⟩,⟨⟨(R u7 Z713 7),Z3930,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1556,Z2374,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z4083,Z910,Z910⟩,(R Z1839 u44 44),Z2579⟩,⟨⟨Z387,Z3658,Z387,Z387⟩,(R u7 Z1132 7),Z2049,Z2755⟩,⟨⟨Z600,Z3858,Z600,Z600⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u76 Z2267 76),Z2871⟩,⟨⟨(R u71 Z751 71),Z3978,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1589,Z2401,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3458,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1012 84),Z4104,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u101 Z1889 101),(R Z2618 u59 59)⟩,⟨⟨Z436,Z3710,Z436,Z436⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z2780⟩,⟨⟨Z644,Z3880,Z644,Z644⟩,Z1471,Z2329,Z2899⟩,⟨⟨(R u76 Z796 76),Z4023,(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1655 u92 92) u94 94),Z2444,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z288,Z3534,Z288,Z288⟩,⟨Z1058,Z4153,Z1058,Z1058⟩,Z1931,(R u60 Z2655 60)⟩,⟨⟨Z476,Z3758,Z476,Z476⟩,(R u84 Z1221 84),(R (R Z2143 u44 44) u58 58),Z2800⟩,⟨⟨Z675,Z3909,Z675,Z675⟩,Z1509,Z2349,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z840 65),(R Z4040 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1726,Z2477,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4066,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1787,Z2537⟩,⟨⟨(R u7 Z343 7),Z3620,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,Z2011,(R u37 Z2716 37)⟩,⟨⟨(R Z545 u91 91),Z3821,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u121 Z1280 121),Z2219,Z2841⟩,⟨⟨(R u7 Z723 7),Z3938,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,Z2378,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z4087,Z935,Z935⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3666,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),Z2055,Z2762⟩,⟨⟨Z609,Z3862,Z609,Z609⟩,(R u28 Z1347 28),(R u37 Z2281 37),(R Z2883 u64 64)⟩,⟨⟨Z762,Z4002,Z762,Z762⟩,(R Z1601 u91 91),Z2409,Z3158⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3475,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4110,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 Z1895 101),Z2639⟩,⟨⟨Z450,Z3716,Z450,Z450⟩,Z1186,(R u121 Z2100 121),Z2786⟩,⟨⟨(R Z650 u69 69),Z3884,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1489,Z2335,Z2906⟩,⟨⟨(R u76 Z801 76),Z4027,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1659,(R (R Z2460 u44 44) u64 64),Z3226⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3564,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1072 u69 69),Z4163,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1935 101),(R u60 Z2664 60)⟩,⟨⟨(R u76 Z480 76),Z3763,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u84 Z1226 84),Z2161,Z2806⟩,⟨⟨Z683,Z3914,Z683,Z683⟩,Z1513,Z2359,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z851 65),(R Z4044 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1732,Z2485,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z4071,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1813,Z2557⟩,⟨⟨(R u71 Z362 71),Z3641,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,Z2026,(R u101 Z2732 101)⟩,⟨⟨(R u76 Z587 76),Z3827,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u28 Z1299 28),Z2250,Z2855⟩,⟨⟨(R u71 Z736 71),Z3965,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1568,Z2382,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4092,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3675,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),Z2059,Z2767⟩,⟨⟨Z628,Z3868,Z628,Z628⟩,(R u28 Z1395 28),Z2299,Z2887⟩,⟨⟨Z778,Z4013,Z778,Z778⟩,Z1606,Z2418,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3495,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1025,Z4121,Z1025,Z1025⟩,(R u101 (R Z1904 u69 69) 101),Z2644⟩,⟨⟨Z460,Z3722,Z460,Z460⟩,(R Z1203 u20 20),Z2112,Z2792⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,(R Z1497 u94 94),Z2341,Z2910⟩,⟨⟨Z808,Z4032,Z808,Z808⟩,(R u37 (R u1 Z1678 1) 37),Z2465,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3570,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1087,(R u101 Z1939 101),Z2679⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,(R u57 Z1239 57),(R Z2168 u122 122),Z2813⟩,⟨⟨Z696,Z3920,Z696,Z696⟩,Z1517,Z2366,(R u121 Z2942 121)⟩,⟨⟨Z859,(R Z4049 u91 91),Z859,Z859⟩,Z1749,(R u57 Z2490 57),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,Z4055,Z881,Z881⟩,Z1755,Z2511⟩,⟨⟨(R u71 Z330 71),Z3596,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1094,(R u37 (R u7 Z1971 7) 37),(R u84 Z2689 84)⟩,⟨⟨Z509,Z3786,Z509,Z509⟩,(R u57 Z1251 57),(R (R Z2194 u44 44) u59 59),Z2830⟩,⟨⟨(R Z704 u94 94),Z3926,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1524,Z2371,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4078,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1822,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3651,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),Z2033,Z2748⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z3835,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2260,Z2862⟩,⟨⟨(R u71 Z746 71),Z3971,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,Z2389,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3445,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4099,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u37 Z1875 37),Z2606⟩,⟨⟨(R u65 Z428 65),Z3703,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z2772⟩,⟨⟨Z637,Z3877,Z637,Z637⟩,Z1468,(R u101 Z2317 101),Z2896⟩,⟨⟨(R u76 Z791 76),Z4020,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1630 u64 64),Z2430,Z3198⟩⟩,⟨⟨⟨Z284,Z3524,Z284,Z284⟩,⟨Z1051,Z4136,Z1051,Z1051⟩,(R u37 Z1910 37),Z2650⟩,⟨⟨(R u76 Z470 76),Z3755,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1217,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨Z668,(R Z3906 u91 91),Z668,Z668⟩,Z1506,Z2346,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z825 1),(R Z4037 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1712,Z2474,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4060,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1763,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z340 7),Z3616,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1100,(R u101 (R u71 Z1997 71) 101),(R u37 Z2703 37)⟩,⟨⟨(R u76 Z520 76),Z3805,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u121 Z1270 121),Z2214,Z2836⟩,⟨⟨(R u7 Z714 7),Z3932,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1557,Z2375,Z3105⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z4084,Z915,Z915⟩,(R Z1842 u44 44),Z2580⟩,⟨⟨(R u1 Z389 1),Z3661,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2051,Z2757⟩,⟨⟨Z602,Z3859,Z602,Z602⟩,(R u28 Z1342 28),(R Z2270 u124 124),Z2878⟩,⟨⟨Z754,Z3999,Z754,Z754⟩,Z1594,Z2404,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3463,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1015 84),Z4105,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u101 Z1890 101),(R Z2619 u59 59)⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,(R u71 Z1175 71),Z2086,Z2781⟩,⟨⟨(R Z646 u69 69),Z3881,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1472,Z2330,Z2900⟩,⟨⟨(R u76 Z797 76),Z4024,(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z1656 u94 94),Z2450,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z290,Z3545,Z290,Z290⟩,⟨Z1060,Z4154,Z1060,Z1060⟩,(R u101 Z1932 101),(R u60 Z2658 60)⟩,⟨⟨(R u76 Z477 76),Z3759,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1222,Z2152,Z2802⟩,⟨⟨Z676,Z3910,Z676,Z676⟩,Z1510,Z2354,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z843 65),(R Z4041 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1727,Z2482,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z894 84),Z4067,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1788,Z2541⟩,⟨⟨(R u7 Z344 7),Z3632,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,Z2022,(R u37 Z2719 37)⟩,⟨⟨(R u76 Z574 76),Z3824,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1282 u91 91),Z2220,Z2843⟩,⟨⟨(R u7 Z725 7),Z3962,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,Z2379,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4088,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1852,Z2590⟩,⟨⟨(R u1 Z404 1),Z3668,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1146 7),Z2056,Z2764⟩,⟨⟨(R Z620 u5 5),Z3863,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u28 Z1349 28),(R u37 Z2284 37),(R Z2884 u64 64)⟩,⟨⟨Z772,Z4004,Z772,Z772⟩,(R Z1602 u91 91),Z2411,Z3178⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3479,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4112,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1898 101),Z2641⟩,⟨⟨Z457,Z3718,Z457,Z457⟩,Z1196,(R u121 Z2102 121),Z2788⟩,⟨⟨(R Z651 u69 69),Z3885,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1494 u94 94),Z2336,Z2907⟩,⟨⟨(R u76 Z802 76),Z4028,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2461 u44 44) u64 64),Z3231⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3566,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),Z4164,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1936 101),Z2674⟩,⟨⟨(R u76 Z481 76),Z3769,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u84 Z1227 84),(R Z2164 u122 122),Z2807⟩,⟨⟨Z685,Z3915,Z685,Z685⟩,Z1514,Z2361,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z853 65),(R Z4045 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1734,Z2486,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z4072,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1814,Z2560⟩,⟨⟨(R u71 Z364 71),Z3642,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1123 u94 94),Z2028,(R u101 Z2734 101)⟩,⟨⟨(R u76 Z590 76),Z3828,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u28 Z1302 28),(R u76 Z2253 76),Z2856⟩,⟨⟨(R u71 Z739 71),Z3966,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1569,Z2383,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z4093,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1867,Z2594⟩,⟨⟨(R u65 Z421 65),Z3689,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),Z2060,Z2768⟩,⟨⟨Z629,Z3873,Z629,Z629⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2304 101),Z2888⟩,⟨⟨(R Z779 u12 12),Z4015,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u28 Z1607 28),Z2420,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z247,Z3500,Z247,Z247⟩,⟨Z1028,Z4125,Z1028,Z1028⟩,Z1905,Z2645⟩,⟨⟨(R Z461 u12 12),Z3733,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u84 Z1209 84),Z2117,Z2793⟩,⟨⟨Z657,Z3902,Z657,Z657⟩,(R Z1498 u94 94),Z2342,Z2911⟩,⟨⟨Z811,Z4033,Z811,Z811⟩,(R u101 (R u65 Z1692 65) 101),Z2466,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3572,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1088,(R u101 Z1940 101),(R u84 Z2680 84)⟩,⟨⟨Z485,Z3780,Z485,Z485⟩,(R u57 Z1242 57),(R Z2169 u122 122),Z2815⟩,⟨⟨(R Z699 u94 94),Z3921,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1518,Z2367,(R u121 Z2943 121)⟩,⟨⟨Z864,Z4050,Z864,Z864⟩,Z1750,(R u57 Z2493 57),Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483201 ok2483201)
