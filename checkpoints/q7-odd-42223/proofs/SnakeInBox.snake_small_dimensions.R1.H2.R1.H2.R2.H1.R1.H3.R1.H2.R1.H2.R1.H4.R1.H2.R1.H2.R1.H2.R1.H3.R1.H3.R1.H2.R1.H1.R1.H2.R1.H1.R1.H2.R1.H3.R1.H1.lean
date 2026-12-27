import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2274141 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (lf 2751766563) (lf 12027736546106338197510) (lf 1007699)) (node (node (lf 112711552868493) (lf 1966147) (lf 112711552868493) (lf 112711552868493)) (lf 1053944579064422562) (lf 51132995625029) (lf 3252619)) (node (lf 30238650343447) (lf 450611) (lf 69825498701915) (lf 3440955)) (node (lf 2214846491) (lf 35738356211743) (lf 16175145191) (lf 3375485))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 94569275629700) (lf 1044953874766004360) (lf 17181769944)) (node (node (lf 2214731789) (lf 14362001492) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488437388) (lf 119311441649815) (lf 3162383)) (node (lf 6715326495144419672198) (lf 34638307581975) (lf 1843297) (lf 3260747)) (node (lf 14966579355) (lf 106115691372719) (lf 130857723322538) (lf 11275395112))) (node (node (node (lf 7231862348606289805445) (lf 117659958689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427555) (lf 7315496973) (lf 69827243663455)) (node (lf 1204243) (lf 12819226795) (lf 14564384921) (lf 3195163)) (node (lf 119307817394327) (lf 3825655833) (lf 9445746397716005126304) (lf 3277151)) (node (lf 53330676293649) (lf 1581121) (lf 13503584176538449985582) (lf 15435874311))) (node (node (node (lf 9731907717) (lf 12885549120) (lf 9731907717) (lf 9731907717)) (lf 89464347826477860678565896) (lf 1958095) (lf 140203706269886)) (node (lf 46730922074117) (lf 106114751783081) (lf 53332555817045) (lf 3522861)) (node (lf 102815008776339) (lf 103366643761306) (lf 1603340847951675428) (lf 3539303)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 132507192074417) (lf 10201235480)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 15638077639) (lf 679987)) (node (node (lf 253969) (lf 688207) (lf 253969) (lf 253969)) (lf 11068532859376786243596) (lf 51132995510293) (lf 3326211)) (node (lf 47832447049751) (lf 3959873587) (lf 105785658228184424664121374) (lf 3375425)) (node (lf 2080595991) (lf 34638576148527) (lf 15638257833) (lf 3473789))) (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 1925325) (lf 1007675)) (node (node (lf 5435957257) (lf 17046683732) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 999917878962077846) (lf 3293455)) (node (lf 13745439023113) (lf 93696104703966975552176150) (lf 12986944728738600517664) (lf 3342673)) (node (lf 1318945) (lf 140200686117023) (lf 7315742765) (lf 12482723847))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 14832738501) (lf 14093884496544902529086)) (node (lf 1812127763) (lf 16040583343) (lf 1777817) (lf 3490077)) (node (lf 7969714099905612644488) (lf 4362543145) (lf 876643) (lf 3408225)) (node (lf 88521357631641) (lf 35737953509409) (lf 132507192058031) (lf 17046683655))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 16174948557) (lf 141304358904033)) (node (lf 5704491029) (lf 97318390276241) (lf 6510321749) (lf 3424565)) (node (lf 10478164982626875768844) (lf 103916399599773) (lf 108203214782563847118798886) (lf 3309935)) (node (lf 8264866511433774596240) (lf 581699) (lf 141303419117745) (lf 16107372568)))) (node (node (node (node (lf 1335431) (lf 13892911144) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 14564335813) (lf 8523800631)) (node (node (lf 1302673) (lf 15033172047) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 12544200348022960848916) (lf 3482023)) (node (lf 100615582834835) (lf 3825623061) (lf 123710025162911) (lf 3522881)) (node (lf 6375596055) (lf 69823216705567) (lf 16175145129) (lf 3383707))) (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 1053962173398220994) (lf 8255266875)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 7449468971) (lf 48934106603545) (lf 3227927)) (node (lf 31338296188949) (lf 104465886920854) (lf 123710025212121) (lf 3490133)) (node (lf 53330676293663) (lf 140200551866543) (lf 132507057873069) (lf 1105987))) (node (node (node (lf 1368199) (lf 13893058618) (lf 1368199) (lf 1368199)) (lf 57727112241189) (lf 8707854109071898083468) (lf 141304358887647)) (node (lf 1220629) (lf 35737416622121) (lf 6241869851) (lf 3375401)) (node (lf 972865490711117960) (lf 1531963) (lf 7047241797) (lf 3375461)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 140203773452463) (lf 94568200896536))) (node (node (node (lf 6198790635083801870468) (lf 688195) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 16174948497) (lf 17248952513)) (node (lf 86321931657349) (lf 132503030833297) (lf 6241820749) (lf 3359031)) (node (lf 121508719730837) (lf 103916332482716) (lf 128108608413863) (lf 3391859)) (node (lf 2885984291) (lf 1630403) (lf 9445818464107209818288) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 972891882010476680) (lf 13798732086115580952630)) (node (node (lf 1433759) (lf 1966159) (lf 1433759) (lf 1433759)) (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 3211529)) (node (lf 118209782161559) (lf 1387139474911428628) (lf 140202699579551) (lf 3342663)) (node (lf 12819112095) (lf 106115691405495) (lf 7449960491) (lf 3539327))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 6241755205) (lf 25502367836)) (node (node (lf 11879587985) (lf 16108011622) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 15101272279) (lf 3408153)) (node (lf 84628054252196339615170568) (lf 104465886920854) (lf 123709622460577) (lf 3424599)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 1957999) (lf 14362001415))) (node (node (node (lf 9739988966106397196292) (lf 126456320278586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 57727112224777) (lf 909391) (lf 140754603065566)) (node (lf 5704425491) (lf 11215841098488869093392) (lf 14832853147) (lf 3195179)) (node (lf 102815008792731) (lf 855787295844155546) (lf 7315431461) (lf 3539301)) (node (lf 123705863938201) (lf 141300197744801) (lf 9372026984762097385646) (lf 10201096216))) (node (node (node (lf 9887797121271134814221) (lf 15033172035) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 102816082665643) (lf 6107603027) (lf 3162371)) (node (lf 85772108734596) (lf 132504104607889) (lf 123160135155916) (lf 3506487)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 1071984270166769830) (lf 3252619)) (node (lf 11476967587) (lf 13758931077) (lf 974947) (lf 117658213859356))))) (node (node (node (node (node (lf 548869) (lf 94569274638376) (lf 548869) (lf 548869)) (lf 3020202019) (lf 15503909063) (lf 1007667)) (node (node (lf 95118293049477) (lf 1966275) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 51132995624981) (lf 3260675)) (node (lf 47830836387863) (lf 483379) (lf 69825498701911) (lf 3522875)) (node (lf 2214846487) (lf 69823350956087) (lf 16175145191) (lf 3391869))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 12175328519692063703106) (lf 1040507)) (node (node (lf 3288473613) (lf 15033172052) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 122060287959238) (lf 3211535)) (node (lf 7895918115861830975622) (lf 93694038668630720082395158) (lf 53332690051105) (lf 3342667)) (node (lf 12819095703) (lf 106115691372703) (lf 1941613) (lf 11543830572))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 14027432133) (lf 69826975096895)) (node (lf 1543675923) (lf 16040452267) (lf 1843417) (lf 3244315)) (node (lf 88520954912905) (lf 35737953558569) (lf 9445746397715736690848) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 35738356228145) (lf 132507192090855) (lf 15436144742))) (node (node (node (lf 92919001325701) (lf 13893107776) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 1712209) (lf 17249067249)) (node (lf 5704458261) (lf 132503030849705) (lf 6510321755) (lf 3178801)) (node (lf 981871590655615122) (lf 104466155389082) (lf 1892455) (lf 3359083)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 141303419363537) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 15638143175) (lf 13651140118577370775602)) (node (node (lf 385055) (lf 1695828) (lf 385055) (lf 385055)) (lf 97318390292645) (lf 12544200349672429731908) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 3691405347) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 4228112411) (lf 34638576148511) (lf 15638257833) (lf 3506557))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1794255) (lf 8523833451)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 122060220711062) (lf 3326223)) (node (lf 31337759301653) (lf 93696104730989123407757334) (lf 12986944728738600452128) (lf 3375445)) (node (lf 35736342749213) (lf 105015911309487) (lf 893005) (lf 12483354682))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 15906480325) (lf 14093884496544902398014)) (node (lf 10134659219) (lf 8781505959783715651750) (lf 1794139) (lf 3522845)) (node (lf 972865490711134356) (lf 4362543129) (lf 811043) (lf 3440993)) (node (lf 106113677910173) (lf 11806208975238511067168) (lf 140203907735727) (lf 17046757502))) (node (node (node (lf 10268844169) (lf 126456722931776) (lf 10268844169) (lf 10268844169)) (lf 1044931881915957412) (lf 132505178579089) (lf 141304358904001)) (node (lf 5704425477) (lf 132503030833321) (lf 53332555767837) (lf 3473717)) (node (lf 88521223397517) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3342703)) (node (lf 8265006124671624773776) (lf 680003) (lf 9445818464107210014928) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 11274977320) (lf 1335443) (lf 1335443)) (lf 368677) (lf 14564335753) (lf 7986798679)) (node (node (lf 1433745) (lf 15034081376) (lf 1433745) (lf 1433745)) (lf 103915460010125) (lf 12544200349672429617172) (lf 3514795)) (node (lf 118207768879251) (lf 3825508373) (lf 140202833862815) (lf 3547567)) (node (lf 6375858207) (lf 69823216672815) (lf 1908905) (lf 3408255))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 1679437) (lf 8255283293)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 53332287348761) (lf 3277079)) (node (lf 48930482233365) (lf 12752183462) (lf 123710025179345) (lf 3539285)) (node (lf 35736342732825) (lf 140200551866527) (lf 132507057627309) (lf 1105999))) (node (node (node (lf 1630343) (lf 12482936890) (lf 1630343) (lf 1630343)) (lf 57727649128487) (lf 663631) (lf 141304358887615)) (node (lf 1677893651) (lf 35737416605737) (lf 6376087579) (lf 3408169)) (node (lf 1269787) (lf 11585104751532957909034) (lf 7315726405) (lf 3391845)) (node (lf 123708011454623) (lf 11806208975238511067168) (lf 9372026984762366017742) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 1597524) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 132506252353681) (lf 17248821441)) (node (lf 85772108734610) (lf 106114751733905) (lf 6241820701) (lf 3408183)) (node (lf 6936696433977169445004) (lf 105565801250972) (lf 130857454854342) (lf 3424627)) (node (lf 2886000675) (lf 1613893) (lf 9445818464106941382832) (lf 102265050841116)))) (node (node (node (node (lf 1089541) (lf 16107503656) (lf 1089541) (lf 1089541)) (lf 94569275629730) (lf 1044949476048404616) (lf 2105577)) (node (node (lf 1695903) (lf 1966287) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 103367511405016791359471638) (lf 3227913)) (node (lf 100615985488019) (lf 169328146415636) (lf 8265145767599913156766) (lf 3162443)) (node (lf 14966595743) (lf 106115691405487) (lf 109412288176133265261609002) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 12214460470) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 7315497029) (lf 208915397443676)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 123709622509721) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 104465886920854) (lf 141302345375905) (lf 3490135)) (node (lf 35736342700049) (lf 9371810785588751483038) (lf 69826438324327) (lf 14362402902))) (node (node (node (lf 9740061023700435124228) (lf 16107651130) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 89462576903014139050622984) (lf 1712335) (lf 140754603065534)) (node (lf 1946361877) (lf 97318524526761) (lf 14967070875) (lf 3309867)) (node (lf 120407194837147) (lf 104466222637226) (lf 1603340847951921188) (lf 3359079)) (node (lf 106113677893777) (lf 869299194305052832) (lf 9372022478413690945710) (lf 13087473688))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 5704933395) (lf 3187075)) (node (lf 1237015) (lf 7084346957107568115856) (lf 121510666272924) (lf 3522871)) (node (lf 8117414155484147122316) (lf 35738356244511) (lf 130857387475110) (lf 3449251)) (node (lf 11476983971) (lf 112163408068740) (lf 974931) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 8486466157489704943750) (lf 811091)) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 11068262641749675245580) (lf 46734814781461) (lf 3285391)) (node (lf 47832447000599) (lf 417827) (lf 53332690001951) (lf 3277119)) (node (lf 4228128799) (lf 69823350956079) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 1409392645) (lf 13892943916) (lf 1409392645) (lf 1409392645)) (lf 30239321546787) (lf 1695949) (lf 1007723)) (node (node (lf 2214731785) (lf 15435874388) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 122060287959190) (lf 3244303)) (node (lf 1253401) (lf 93696104730989123407855654) (lf 53332690018337) (lf 3178833)) (node (lf 14966579351) (lf 140200686117047) (lf 893035) (lf 12214255623))) (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 14832771277) (lf 69826438225983)) (node (lf 1812111379) (lf 12819226791) (lf 15101272217) (lf 3277083)) (node (lf 119307817394313) (lf 35737953558553) (lf 9445746396616225063072) (lf 3342687)) (node (lf 87046200935750735069642768) (lf 35738356228129) (lf 140203907735787) (lf 1966087))) (node (node (node (lf 10268778629) (lf 12885590080) (lf 10268778629) (lf 10268778629)) (lf 97318121824393) (lf 1513254010252525584) (lf 17249067233)) (node (lf 1946329093) (lf 132504104607919) (lf 6241869909) (lf 3375413)) (node (lf 1286173) (lf 106115557187757) (lf 61029808365639) (lf 3211631)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 141303419363505) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 335909) (lf 14564253833) (lf 8523800679)) (node (node (lf 9961593105864873607174) (lf 14362001487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915728511147) (lf 12544200349672429731860) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 3691405331) (lf 140202833862875) (lf 3440961)) (node (lf 6375596059) (lf 69823216705591) (lf 1974505) (lf 3539325))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 1925327) (lf 8523833435)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 3154468903) (lf 1777753) (lf 3178773)) (node (lf 18143619768329) (lf 93696104730988573316399126) (lf 12986944728738332016672) (lf 3391829)) (node (lf 35736342749209) (lf 105015911309471) (lf 892973) (lf 12885426183))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 15906611405) (lf 14093884496544365527102)) (node (lf 10403111059) (lf 1450033) (lf 6376104027) (lf 3178785)) (node (lf 972861642219094152) (lf 3825541145) (lf 7181492323) (lf 3490145)) (node (lf 123705863954589) (lf 1441187619047669808) (lf 140203773485287) (lf 85772107743256))) (node (node (node (lf 11342585993) (lf 16107700288) (lf 11342585993) (lf 11342585993)) (lf 8560081976655523119240) (lf 16175079633) (lf 141304358772929)) (node (lf 83418980732527781374738436) (lf 106114751766673) (lf 6510321741) (lf 3506485)) (node (lf 103914654638235) (lf 105565801365676) (lf 108203214782563297027211302) (lf 3482023)) (node (lf 8265006124671624741008) (lf 811075) (lf 9445818464107210014896) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 303109) (lf 15638077577) (lf 7986798647)) (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 130304812884133) (lf 1761367) (lf 3547567)) (node (lf 100615985504407) (lf 169328549183524) (lf 140202699612375) (lf 3211591)) (node (lf 10805829787) (lf 69823216672799) (lf 7449976939) (lf 3441023))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 5436448837) (lf 208915397443676)) (node (node (lf 11879456905) (lf 16107962464) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 53332287332377) (lf 3326231)) (node (lf 84626873552489231146975240) (lf 12752183446) (lf 123710025179297) (lf 3359063)) (node (lf 53328528777241) (lf 140200551833775) (lf 131957302051020) (lf 688135))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 57728185999399) (lf 647239) (lf 141304358756543)) (node (lf 46730922074131) (lf 35737416605713) (lf 6107586587) (lf 3457321)) (node (lf 10404368998033204142098) (lf 11585104751532957909018) (lf 7315726373) (lf 3424613)) (node (lf 88521223381137) (lf 1441187618644951072) (lf 8855513644349823500462) (lf 102264782405656))) (node (node (node (lf 9887797112474236461060) (lf 14362001475) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 8855446076609906966672) (lf 141303419248833)) (node (lf 83572884127876) (lf 132504104607913) (lf 123709890977949) (lf 3424567)) (node (lf 8117288054694580748428) (lf 1564735) (lf 130857454854310) (lf 3539315)) (node (lf 6644097059) (lf 5704884293) (lf 9445818463007429755056) (lf 105563585773596)))) (node (node (node (node (lf 872488965) (lf 139649252048936) (lf 872488965) (lf 872488965)) (lf 92370051022980) (lf 1044953874094915720) (lf 2105561)) (node (node (lf 927837191354318982) (lf 17046683727) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 103367511432038389123694614) (lf 3195149)) (node (lf 118209782145171) (lf 169328549068820) (lf 9371954918371161129118) (lf 3195211)) (node (lf 10671579287) (lf 106115691405471) (lf 16040960235) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 13893025846) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 5167947789) (lf 25502253148)) (node (node (lf 14027202705) (lf 17047617662) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 1777879) (lf 3490073)) (node (lf 84628054252200188107194376) (lf 4362543159) (lf 9445746397716005191888) (lf 3539287)) (node (lf 53328528744465) (lf 9371810785588483047582) (lf 69826438291503) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 139650460008506) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678582308) (lf 1695943) (lf 140754602934462)) (node (lf 46731190542357) (lf 106114751783085) (lf 122060556427418) (lf 3440941)) (node (lf 102814874558611) (lf 104466222637210) (lf 1603338648525766692) (lf 3408231)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 141303419363565) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 48933972369477) (lf 3195139)) (node (lf 30238247673875) (lf 8855234388183685070992) (lf 1826911) (lf 3359035)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 1908841) (lf 3187075)) (node (lf 93469629776035) (lf 1630279) (lf 974899) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 102265856147496) (lf 1106053) (lf 1106053)) (lf 3020234789) (lf 14564335815) (lf 811059)) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068532859376786292772) (lf 48933972254741) (lf 3293443)) (node (lf 47832446984211) (lf 417811) (lf 69825498701855) (lf 3350935)) (node (lf 6375612447) (lf 69823350956063) (lf 1908967) (lf 3441021))) (node (node (node (lf 4630618117) (lf 11543412780) (lf 4630618117) (lf 4630618117)) (lf 56627600613411) (lf 1794253) (lf 1007707)) (node (node (lf 3288473609) (lf 1966164) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 118761685827734) (lf 3260687)) (node (lf 18143619768341) (lf 93696104730989123407855638) (lf 12986944728738600517712) (lf 3244369)) (node (lf 14966841503) (lf 140200686117039) (lf 7315742765) (lf 12214919222))) (node (node (node (lf 188423) (lf 16107618358) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 15906513101) (lf 14093884496544902529118)) (node (lf 3422724115) (lf 16040452263) (lf 15101272217) (lf 3326235)) (node (lf 720660063086346376) (lf 31339772715033) (lf 843875) (lf 3375457)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 140203907735783) (lf 1966215))) (node (node (node (lf 11342520453) (lf 117660629778496) (lf 11342520453) (lf 11342520453)) (lf 128104984289447) (lf 15101206733) (lf 17249067201)) (node (lf 46731190509573) (lf 106114751766697) (lf 53332555767885) (lf 3391797)) (node (lf 10478164982626875818004) (lf 106115557187741) (lf 61029808365607) (lf 3285391)) (node (lf 123708011454609) (lf 565315) (lf 141303419314353) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 11274936360) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 15637995657) (lf 8523800663)) (node (node (lf 1187975) (lf 14362992726) (lf 1187975) (lf 1187975)) (lf 103915460059301) (lf 12544182333624451366932) (lf 3457285)) (node (lf 87421443301523) (lf 3959840803) (lf 140202833862871) (lf 3506497)) (node (lf 4228112407) (lf 69823216705583) (lf 16175145129) (lf 3359103))) (node (node (node (lf 78582687194285503361908741) (lf 16107536428) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724199971) (lf 1925339) (lf 8523833403)) (node (node (lf 5436219409) (lf 16107880534) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 53332287348821) (lf 3211543)) (node (lf 31338296188951) (lf 105015642742935) (lf 12986944727638820388896) (lf 3424597)) (node (lf 53328528793625) (lf 140200551866551) (lf 7315497005) (lf 12886007872))) (node (node (node (lf 1237127) (lf 12482895930) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 14832738445) (lf 14093884494345342271550)) (node (lf 84672462880915) (lf 35737416622125) (lf 6241869907) (lf 3227943)) (node (lf 972865490711134344) (lf 35737953443865) (lf 6913024035) (lf 3514795)) (node (lf 106113677910169) (lf 1441187619047669792) (lf 140203773485231) (lf 92369177608216))) (node (node (node (lf 11342651529) (lf 139650862661696) (lf 11342651529) (lf 11342651529)) (lf 1044928033423917192) (lf 15101206673) (lf 17248952545)) (node (lf 86321931657363) (lf 132504104607917) (lf 6510321693) (lf 3522869)) (node (lf 121506840682651) (lf 105565801365660) (lf 131407277777063) (lf 3359091)) (node (lf 2617548835) (lf 1614019) (lf 8892402629997261095088) (lf 94568469331996)))) (node (node (node (node (lf 1597603) (lf 123156577386536) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 1044953874766020804) (lf 7986667575)) (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 130303739076749) (lf 103367511432038939215151174) (lf 3178761)) (node (lf 118208171548823) (lf 169328549183508) (lf 140202699612319) (lf 3227975)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 7315742763) (lf 3506559))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 6241787981) (lf 25502367852)) (node (node (lf 14026940553) (lf 139653010145376) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 15101272279) (lf 3375385)) (node (lf 84628054252200188107210772) (lf 12282282134) (lf 141302345490641) (lf 3408215)) (node (lf 35736342732817) (lf 140200551833759) (lf 130307833036972) (lf 1106004))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241161) (lf 778319) (lf 140203773386943)) (node (lf 1946329107) (lf 35737416572945) (lf 14967087323) (lf 3522857)) (node (lf 87421711769747) (lf 105015911211163) (lf 7046996005) (lf 3457381)) (node (lf 106113677893785) (lf 141300197744817) (lf 9372026984762365821102) (lf 105563317338136))) (node (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318601250) (lf 5839167571) (lf 1157564758318907584)) (node (lf 85771907383428) (lf 132503030800529) (lf 123709890863261) (lf 3473719)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 127558852591782) (lf 3228023)) (node (lf 11208532131) (lf 5704818693) (lf 1007735) (lf 10469670940)))) (node (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (lf 94569074278532) (lf 1044953874766020744) (lf 17248887001)) (node (node (lf 1187857) (lf 17047347326) (lf 1187857) (lf 1187857)) (lf 8707709974640019669132) (lf 122610110881943) (lf 3326221)) (node (lf 118209782210711) (lf 1499191) (lf 9371950412022486253726) (lf 3244363)) (node (lf 12819095707) (lf 140200686117051) (lf 16040943787) (lf 11274616839))) (node (node (node (lf 13221798021) (lf 12214501430) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 7315628109) (lf 2089087)) (node (lf 7674638256168252833928) (lf 11745452199) (lf 14564384921) (lf 3522841)) (node (lf 84122774184073) (lf 3825655849) (lf 9445746397716005191840) (lf 3211615)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 13503516619794991923246) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826474012186542088) (lf 1827023) (lf 1153061708313116862)) (node (lf 1677893637) (lf 132503030849709) (lf 1810525) (lf 3457325)) (node (lf 120409073885339) (lf 855787295844155546) (lf 1603340847549022244) (lf 3457383)) (node (lf 123708011454621) (lf 1153027620231151776) (lf 132507192107217) (lf 13892780056))) (node (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 48933972369429) (lf 3227907)) (node (lf 47830433718291) (lf 8855301943827497287824) (lf 53332690034775) (lf 3391803)) (node (lf 1302559) (lf 35738356211759) (lf 7047274537) (lf 3219847)) (node (lf 1351717) (lf 12027664488512300269574) (lf 1007715) (lf 16107405340))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe2c2823f04e1 0x7360ee81cd0139 0x2306350877d0dc5 0x18da461c7850dcd) (w 0x1a3437448c58c52 0x13ee21784fa918f 0x108c33f87790e3d 0x24c1dc48c9800a)) (q (w 0x1e1439648cb8122 0x1c4634a8710919b 0x1d5a467c301062d 0x234e37588d18eda) (w 0x1a0433f48d58ab6 0x1a8a340c0050cff 0x14046867d0efe 0x23663bd870c91af))) (q (q (w 0x1c2446dc7910de1 0x1d6e3c8875a91bb 0x8b42ad85690ea2 0x237e30a85470412) (w 0x1c2c470c7850f05 0xf3c472c63911c7 0x23a647183ce91cf 0xa02473c1bf11cd)) (q (w 0x7e6150829d03f2 0x1cc2140c303062d 0x231c3c348eb8d26 0x18ec477c31711db) (w 0x83418a48f18606 0xbdc034827091e7 0x23de0ed809c91eb 0xc5247cc1fb0495)))) (q (q (q (w 0x1f405f48fb8426 0x23fe103831491fb 0x1a2e046868b0d55 0xd72355c07d0541) (w 0x1df434b490182b2 0x240e046805b0d42 0x272482c76f0c15 0x7fc139490783c6)) (q (w 0x242e27986389213 0x122c486c8eb0dd9 0x180c2aa8553062a 0x122a2a9c6390c7a) (w 0x1ba439783150aae 0x154e2a987870d1a 0x18e43b787910f01 0x1e1435c45558c16))) (q (q (w 0x4e4487c6e70edf 0x1bbe34a86ee9223 0x1ce2489c7910e11 0x1bd248ac7950ef6) (w 0x245e3ca86f58ef6 0x48248cc4fd0c8d 0x1e3a48dc19d019a 0x6e4294491d8f22)) (q (w 0x1a5437d491f89d6 0x1924489878e8df7 0x1e0c3c287489227 0x1d32490c5290f07) (w 0x248e387874d8e9e 0x48a492c8e307a9 0x249e19983370346 0x1c72494c1a50cb9))))) (q (q (q (q (w 0x23421186a30efe 0x1bc43c886b69257 0x58a496c1370de3 0x236c368492f8342) (w 0x24c648e87468da3 0x244c1e649338c8e 0x228c33288a89227 0x1d563bd8754926b)) (q (w 0x24de3db888b0139 0x6249cc46d083d 0x1dfc36c487390e6 0x24ee461870a8db3) (w 0x24f641182f5105d 0x24f417382eb10d9 0x1ba43bd86dc927b 0x1abc3bf86c08dbb))) (q (q (w 0x24fe2a387e68d83 0x123a4a0c4f30c75 0x1a343a5494388ee 0x107422183fa928b) (w 0x7dc10f4443883e 0x1d4a4a3c27304e2 0xb8404e47538f0a 0x1b7e3b686de9293)) (q (w 0x1a54365494b8f12 0x116c22e841e8d97 0x253e34886ea929b 0x2546170823b04e1) (w 0xaec4a9c1990139 0x255e3a7878a92ab 0x256611d83a10671 0x15724adc39d0139)))) (q (q (q (w 0xfc420e495d91a6 0x258600c895f87de 0xcda4b1c3a50cb5 0x1db43c44965846e) (w 0xa244a5863692cf 0x14ee29d81ea9297 0x12444b4c6010c71 0x25b6314863892d7)) (q (w 0x188c4b7c5ad0c6d 0x25ce20184a692e3 0xcd24bac23f04dd 0xbac1394977876e) (w 0xf5449d831c92f3 0x25f649d83d492f7 0x18824bfc2c10139 0x243424749818992))) (q (q (w 0x261611d809c9307 0x9ca4c3c3990669 0x2724c4c27103ee 0x1e024c5c3a70752) (w 0x13142a2498d923a 0x165c13b498f88da 0x2602144c2850512 0xeac19849918b26)) (q (w 0xeac04e49938476 0x265e1d78334932b 0x25fa4ccc2db0139 0x6541ae83610332) (w 0x25fe281864a832b 0xd824adc39b12b5 0x143c32e499b84f6 0xec41d9809c933b)))))) (q (q (q (q (q (w 0x1b2634986c8933f 0x108a4d0c3ab06b5 0x9e44d049a38e3a 0x5641d6835c9343) (w 0x2724d0c9a1013a 0x180c31c49a58a22 0x18441c68326934f 0x14ee0cb853a9353)) (q (w 0x1a4c3c3873112d5 0x1a4e37486ed0d1a 0x1e1c397c77b0e5d 0x182431c849112d7) (w 0x1a4e349831b0c06 0x234c18a49ab89d2 0x17fc301855d135b 0x26c603e89a0935f))) (q (q (w 0x26ce2fe86030c95 0x19324dac62f06a5 0x1262326c64f0bee 0x136c28e464f88ee) (w 0xb0c1ad49b78342 0x26e62ce85d70592 0x18da4ddc77b0f0d 0x26f6181831b11da)) (q (w 0x10124dfc6230c6d 0xc0c18a49c18b16 0x271608c89729387 0x19ee33d871b0845) (w 0x1c6e05c82bd0139 0x2724e3c4710139 0x15da4e4c2f905ca 0xb8c04e49cb847e)))) (q (q (q (w 0x1e3c3c886e485c7 0x27361c183cc8f1f 0x1ab24e7c1150139 0x1407686790efa) (w 0x66c05c809c81db 0x1a9c3b387048d5b 0x8821cbc08d072e 0xd7210dc21b0016)) (q (w 0x1e4439a42218732 0x1cd6071831c8e0b 0x27460df89250c6d 0x274e1f185131391) (w 0x244e30185fd1225 0x27562bf822d04b9 0x156c4ebc5ff0c6d 0x192c4c6863893b3))) (q (q (w 0x183c311850309d2 0x11c024832893b7 0xf941d488f693bb 0xc9247bc36b07ba) (w 0xcda4efc615045a 0x74448349e18232 0x278e18188fe920f 0x1d5c31d85ff0ab5)) (q (w 0x1bac34686910f0e 0x236435d468d8dd2 0x23663a786bc8d77 0x1c824f2c0850541) (w 0xcca342c4230d0a 0x16442fa4721846e 0x27a6071848e93cf 0xcca4f5c1190669))))) (q (q (q (q (w 0x130c45b49ed86ea 0x98602a826093df 0x129a4f8c523026d 0x1d4c36949f38232) (w 0x27d63b7872c8da7 0x15da38fc71f0845 0xcca4fbc22307fa 0x1a4436a49f9847e)) (q (w 0x1a8e351808c8d23 0x1af234ac6950d7d 0x259c3ab46bd92ae 0x2323abc6350d7f) (w 0xb7404e48c19182 0x5641ac495785da 0x41430b832686b3 0x27ee11b892692cf))) (q (q (w 0x18ec4fec96b0919 0x1b564a786d493ff 0xc644a7c6090919 0x1b9e373872d1403) (w 0xc62396c34b0639 0x28161068a038602 0x281e08080fd11ad 0x1232504c3010629)) (q (w 0x130c3104a0b8c02 0x259a507c58d141b 0x13a42464a1191ba 0x15342a788c89427) (w 0x2856037841c8a9f 0x156a50bc4c90b26 0x181c31d8a198d7e 0x25ac31c4a1b8c06)))) (q (q (q (w 0x12aa50eca1312d7 0x254a50fc4a5081a 0x254e19b8335058a 0xc5a510c3010651) (w 0x156a511c13d121e 0x151c2bf89d50da6 0x4f43b786e68da7 0x1b9e25a80e309d2)) (q (w 0x4d23b7c8dd079d 0x108a512c317121e 0x51425247238e46 0x18e20a2c1970336) (w 0x28a63148a2789de 0x1232515c6770c41 0x28be18b8a2d921a 0x2122518c4b90949))) (q (q (w 0x2122519c8b10c2e 0x289251ac8bb0c2a 0x1ce2512c30101b6 0x15ca39cc529128a) (w 0x1e2c31e49458b8e 0x1cc624587310e9e 0x13242c9806f0841 0x1a6e3bc869a946f)) (q (w 0x8fc138840d0aed 0x28ee0d4852e9473 0x8fc2ba86530665 0x28fe1538324947b) (w 0x19e63be86790009 0x15d2520c6230c95 0x29162e38a438b06 0x9c2523c3030635))))))) (q (q (q (q (q (q (w 0x292e17b8a4980da 0x293611e85c90ae9 0xa62527c27b03f9 0x9fa528c21704f6) (w 0x13f42524a538b3e 0x26ec31c4a5581f6 0x26ee18b86e98dd2 0x295e2fe85fb145d)) (q (w 0x8f611e85d10ae9 0xff424dc4770935 0x18e4300848a94b3 0x118422d85f294b7) (w 0x13ee21484fa94bb 0x27252fc119029d 0xcd2530c3b5076e 0xbcc4a44a63822a))) (q (q (w 0x262c289865e94cb 0xfbc1f884168cbf 0x29a618088fe94cf 0x29ae02880530af1) (w 0x1a3650d868d0629 0x105a536c3670fe1 0xe8404e4a6f87e6 0x16e448c4a718746)) (q (w 0x29ce07d84989233 0x3da53ac06f029d 0x16742184a778076 0x29e62f985f5089a) (w 0xcca374c6230dd1 0xff45374a7b8476 0x29f608c814a94df 0xcd419981151309)))) (q (q (q (w 0x118422e857894ff 0x2a0623b848c8af3 0x1572541c1130949 0x972542c605090a) (w 0x52a36ac3190daa 0x128a087c0ef021e 0x16c42f84a878806 0x171c2f945f18b8a)) (q (w 0xe7c1f04a898b06 0x299c1fd84209517 0xfee1f783fa951b 0x23f2533ca6714f1) (w 0x140c42a48fd88e2 0xd7253cc85710ba 0xc044ef44d989b2 0x1a9e3b386a6951f))) (q (q (w 0x12a2548c0fb0295 0x188c31c44a98806 0x117c22d85429527 0x26ee07489ba952b) (w 0xefe0498091077d 0x1b36350877d0d99 0x2320e1c08d0386 0x171c2f646cd8d9a)) (q (w 0x88c1384a978cd6 0xd9c48089c89533 0x2a2e1b38a8b073e 0x196a54dc20d0f9d) (w 0x9f41ad4a9d8b8a 0xcc2550c369153f 0x274198c04f00a2 0x2a964fe86389547))))) (q (q (q (q (w 0xc72553c03d01ed 0x113c14e4aa991da 0x253c18b4aab889a 0x2ab626b865c929f) (w 0x18e2557c11f0669 0xb2404e4ab18f0e 0x1c743bf87649567 0x1b0a211c4230b7e)) (q (w 0x19fe0aa80050cfe 0x1ac47e46c381d6 0x1d9613d835a8e3b 0xb7e17882df0139) (w 0xcd247ec7911209 0x2e44aa4905823a 0x1bf63c886fc92ab 0x12381c7130e05))) (q (q (w 0x13cc4dd467d8cfa 0x1a9e353808c9377 0x100c50a4ab58d66 0x11dc0828498942b) (w 0x2ae62018572956f 0x2aee1d2866d07c5 0x15a255eca0b0c71 0x19ac1f14abf8a8e)) (q (w 0x11bc04e4ac1874a 0x246e027891a9587 0x294a4dbc45f136d 0x11842ed4a538586) (w 0x10161f884048bb7 0x147a28dc45f0a35 0x11842ec451f88be 0x175e23085d68bb3)))) (q (q (q (w 0x14722e9c4610ba5 0x144125451d88be 0x91e02882468497 0x9222eac4610ba9) (w 0xafc47c424980a2 0x486027812091f3 0x11d2091c04f0245 0x134038447588b6)) (q (w 0x1ab622f86ac80e3 0x283a38dc4610e35 0x16145264a0f8cde 0x436023810c949b) (w 0x10021ffc04b07fd 0x11402c44018096 0x16e022805a80b3 0x142a284c4570a11))) (q (q (w 0x11642df450b88ae 0x119622984648b7f 0x42a2e0c4590b81 0x12411a410b808e) (w 0x26a618489a8846b 0x270229dc0bb0a75 0x12f44b949c187e2 0x292e2c88a4a958b)) (q (w 0x2ada087c1c9021d 0x1144814ab78962 0x237e2bf88de9207 0x652221c95f0885) (w 0x11844dc41958136 0x26c61b489b092bf 0x108a2a7c3ed0a9d 0x11c503442388b2)))))) (q (q (q (q (q (w 0x281e1a08a249373 0x175a512ca5d14cd 0x1776329859d0bba 0x12344c6890009) (w 0x1a1c00246838d06 0xbe347802e800b 0x232343c6a50119 0x1aa4046468f8d42)) (q (w 0x166e3b1859a811b 0x182a350c7710c15 0x1dd430546a58ee6 0x18663bb86188c17) (w 0x1d7a2cdc7910b35 0x1db401746a98eda 0x1cee3a7873a805f 0x1a8237fc7850dfd))) (q (q (w 0x1dec35246a18f0a 0x1b8638986e08d4b 0x1a3a36bc7130dad 0x1dfc34e468f8efa) (w 0x19f63bf867c8d3b 0x1c5a389c77f1345 0x1de435847178ef2 0x1b3e3bc86ce8d63)) (q (w 0x1a0a30cc7790c31 0x1d0c00246838ece 0x2363a1808c800b 0x1ad234fc7070d3d) (w 0x1c1c36346b58e0e 0x1a2638386888d8f 0x621f7c3ef0031 0x203400c43f187e2)))) (q (q (q (w 0x1d0e44380188e0f 0x623a7c87f0031 0x217c00c475f90ee 0x1d9e41c80188ec7) (w 0x623b6c7db0031 0x220c00c477190f6 0x5600a84308033 0x10c2006c00d0861)) (q (w 0xfa41ff4017802e 0xfa61f4840087ff 0xfa21ffc45507fd 0x117420243e988aa) (w 0x101602888f88803 0xfc2218c2c90bb9 0x11744e043f180a6 0x1c1e3d087068bbb))) (q (q (w 0x1d3a3a1c7cb0e85 0x1eec3af474f8f86 0x1dce3db88728ebf 0x1d9a3b1c7af0ec5) (w 0x1e743b647678f4e 0x1dc63df87708edb 0x2ada00cc7c70031 0x2540ca47758c2e)) (q (w 0x1dde31489bc832b 0x2a2a3bcc3691341 0xda426c477b8cd6 0x5c006821c89b3) (w 0x1df614e82990b62 0x1dfe34085ab0e3d 0x343c2c0150ee5 0x1e46445827b04fa))))) (q (q (q (q (w 0xc9a3edc3010649 0xd6404e480d8602 0x152c47e435992b6 0xb7417683589073) (w 0x17c05f485f86ca 0x21de1d7835a90e7 0x21ee0ac83ad06bd 0x21fe18283070d01)) (q (w 0x220e0358471017d 0x1bca443c3af06c5 0x203418b88f99186 0xb9c1ed49a18602) (w 0xf6c53189569347 0x16824dec39906ca 0xda435549c18b9a 0x88c54883288d57))) (q (q (w 0xda403e829894c7 0x203c40588d694cf 0x13bc0dc81669017 0x2a4630883249517) (w 0x228255bc0fb1589 0x24417e4ac5897a 0x2b2635d813c958f 0xd161a183450f9d)) (q (w 0x14bc1f984630841 0x13f432e4acb8926 0x2b364b3877506ea 0x4323c2c0170f09) (w 0x1b0606481550d82 0x166400286db04e9 0x9d62c38574800b 0x19222ccc0e3062d)))) (q (q (q (w 0x2adc43546db922e 0x100c2c38572922f 0x2b3e23d848c956f 0x2b4602b81bd0279) (w 0x2b4e28085071255 0x123256ac8f90631 0xc8a4f8c77513e2 0x15dc253822301f6)) (q (w 0x2b5e2c38403097a 0x2b6611685470ad5 0x1c1446c88eb13e1 0x11dc25a86e50dda) (w 0x183c4bf49f1820a 0x1384273872292ff 0x191c48a849695b7 0x15dc16385d695bb))) (q (q (w 0x18bc4bf4adf8ae6 0x374275848c95c3 0x14742514ae3896a 0x1c1435b4ae5823e) (w 0x2b9e2c386208d6f 0x6cc3fd4ae9897a 0x32c0914aeb837e 0x2bbe07d813895db)) (q (w 0x1512578c2090ab5 0x19ec3924af38986 0x15fc2ad467b88ca 0xe1c3434af58a8e) (w 0x81c4bd4af7870a 0x2bee35486ea95f3 0x2bf61fe85b90ae5 0xa02572cae5094d)))))))) (q (q (q (q (q (q (q (w 0x10f403a497d92fa 0x4e2013c9e9004e 0x2b8a21ec047008a 0x163442d4aff88ee) (w 0x88c07d833a9603 0x22cc57f88ac9607 0xf7c1d1895695ff 0x343c24b0587ca)) (q (w 0x2c1e49d83148f0b 0x138623c84e10919 0x2c26181834d0b31 0x1c1a585c0130245) (w 0x2c360068017002a 0x2c32587c5b90ae9 0xfb447e4b0d9022 0x1b340e34b1187d6))) (q (q (w 0x6140c3864a838f 0x2c5607182809627 0x2c5e23c84cd0919 0x2c6616883790799) (w 0x2c6e1f583e7091d 0x10e62468439091d 0x123e22984570a59 0x1c8c344830f1071)) (q (w 0x11c022813a861f 0x2c760dc83ce9073 0x2c7e02b81bb0279 0xc1c105868115ed) (w 0x21fc38f4b21860a 0xe541c986a29647 0x2c9e07d8334964b 0x62594c2230ad1)))) (q (q (q (w 0x226c00b800d002a 0x1e1644587849657 0xc9a596c1bf079d 0xffc2b5438b8716) (w 0x2cc60dd8686965f 0x24aa599c4b70a7d 0x122a59ac43d1636 0x149a59bc3eb07ce)) (q (w 0xd5259cc45308ae 0xe9419a41898312 0xf6c55789569677 0x6bc080813a967b) (w 0xb5c0dd83d4835f 0x1ef443c892a967f 0x1f14440892a9683 0x1f24442892a9687))) (q (q (w 0x2d1e18489de968b 0x15d25a4c5951255 0xe141e64b4b8486 0xe1c1e74b4d85a2) (w 0x2d3e5a6892b035a 0x1a02599c50f1665 0x19622a5c71f0a96 0x4041c54b518b8a)) (q (w 0xaac211438b8612 0xf3c0c083548847 0x644294418186f6 0x2cfc5a741838306) (w 0x2d4e20188aa969f 0x124a5a0c8911681 0x239a5aac7870e5e 0x12d450948e789d2))))) (q (q (q (q (w 0x2d6653883de96af 0x2b94163842f0bad 0x2d6e20185730aee 0x20d25aec4b11501) (w 0x18d25afc347069e 0x2d5625a84e916aa 0x1fea4a1c4b11285 0x12325b0c82b06d6)) (q (w 0x18d43c3872f01c6 0x2d8e23b84b109d2 0x2cca499c9330a4d 0x1b1c3914b338cca) (w 0xd4c1aa859702aa 0x3261aa80c90d8f 0x2bce337846d15e5 0x15dc2b982c7048d))) (q (q (w 0x2d9e2d68af096cb 0x2c245b4c8ed12d9 0x125c57e86469613 0x2bf63078705123a) (w 0x191a5b5c8ed0629 0x18da5b6c60f0a06 0x16b45b7c8d10f12 0xdac1f04b7196ce)) (q (w 0x173c32d4b7385de 0x2496492863c8b9f 0x1ce625a87390ee9 0xc2e185830d0cf9) (w 0x40e08180ff11ad 0xccc19a8245139d 0x144c561430d94e2 0x14a24e7c53f0a8a)))) (q (q (q (w 0x23643a6813714aa 0x1dc34e86a29587 0x1de0b381690316 0x128a5bac9830631) (w 0xc9a5bbc4b90a1e 0xb8a5bcc3010706 0x7ec13f42e385ee 0x2dee0ae835c84ff)) (q (w 0x8e010802316e9 0x27a25bac2150631 0x230c4668319005a 0x37c011813d0d72) (w 0x9fe15f827e8047 0x25ec1ea80211591 0xd24586402181be 0x19f438a83fe9593))) (q (q (w 0x17ec23b847b0ad6 0xb14163865a96fb 0x3440d4815096ff 0x1cbc3a68a130a5e) (w 0x2e0627487870f16 0x53c0a681d501ed 0x2e0e0d883ce81ef 0x1a943c34b858702)) (q (w 0xd6c1b38162970f 0x1adc09b4b8986c6 0x23f43724b8b8932 0x12344fa8136971b) (w 0x38c4d049f58366 0x2e4647586f8971f 0x2e4e07189f11409 0x125c5cac8cd0e6d)))))) (q (q (q (q (q (w 0x4e25cbc477091a 0xf92378c3290de2 0xf725ccc1db05e6 0x2d6453881cb1292) (w 0x2407c49499732 0xc0447940f381e6 0x2d6649d831681f3 0x2e6e0dc80e907aa)) (q (w 0xc0407189f10b31 0x2e7e2c68980973b 0x2e8624c860112fd 0x176a57ac20d15e9) (w 0x2e8e2fa85eb057a 0x157a5d2c2af072d 0x182424c4ba78c0a 0x2ea608284b312ce))) (q (q (w 0x125a5d5c62d1255 0x18ac5d5449788ee 0x2eb626487d49757 0x10025d7c4bd10a9) (w 0x248c2964bb1897a 0x1cec3ca8ba09247 0x2cb25d0c6f90dea 0x24b44064b5996b2)) (q (w 0x2ece4ab83dc925b 0xc6c24885590c75 0x23f4377872b0f02 0x7840a74bb58c16) (w 0x1ac0a74bb7881e 0x26fc1c188e89773 0x140c28283969777 0x2e4e1a38b928a0b)))) (q (q (q (w 0x19bc42b84b510a5 0x19c442d4bbd90b6 0x12925e0c84b177f 0x4645e1c3350caa) (w 0xb140d383ba978b 0x4644f584a5066e 0x12b442984af10aa 0x2f041e08bbd0faa)) (q (w 0x216c33788570cc6 0x18d43c18526977b 0x26364c689be8f07 0x38c31c8ac30f15) (w 0xb241dd4ac389d2 0xec13746538ca6 0x24745204bc78062 0x248649086389793))) (q (q (w 0x2f2e23b80e31425 0x11dc50ec4e91439 0xe141c3892a979b 0x2df61118b7c979f) (w 0x1bc51b84631701 0x13a424680e30faa 0xc725c0c7870e5e 0x26bc5b74bd1841a)) (q (w 0x15861a4820d0ac2 0x53c16281990775 0x1bc08c8335066e 0xd2c0df8ac297a7) (w 0x188c1e08bd30faa 0xfcc5c04ac390ba 0x2b0c42a84770916 0x1e1c397861d177a))))) (q (q (q (q (w 0x198c42e86230c72 0x216c337885709d2 0xe1c0854ac390a6 0x215453c89db0932) (w 0xeea085c85d10ae 0x5340a582c5028a 0x42c08c8335066e 0x1824182867d0d5e)) (q (w 0x34406c80eb0bfa 0x1cd418e83150faa 0x2b0c4038349041a 0x1e043c687050dde) (w 0x217427486230c72 0x216c337866310ae 0xc7c3d4884d0782 0x2f04429861d177a))) (q (q (w 0x42c58086208217 0xccc2dc8b28828b 0x1abe2c686208777 0x1d5453cc787137d) (w 0x13a450788569587 0x2e0630984989653 0x127e32e849f0669 0x14d44e94bbd874a)) (q (w 0x17ca4e9c3a50cba 0x2740f482c70a72 0xccc1ee819706d6 0xbbc538833507c6) (w 0x1bbc1a68bd08a73 0x18f4139878d100e 0x17d427485a3052a 0x79c05980bb10ae)))) (q (q (q (w 0xbbc07183e307ba 0x215c4ed8bae97a3 0x2d745d74bd383ce 0x13cc31c87870e5e) (w 0x2f4c582836b0fe6 0xdd41d2885d0c46 0x21443d5853917a2 0x38c09281450216)) (q (w 0x2ca424645399602 0x1bbc397831b0c12 0x38c256878d0f0e 0x21744e988568fe7) (w 0x1fcc31e89bf09d2 0x14e441085ad0426 0x51408588510f56 0x16643008a2c8217))) (q (q (w 0x14e607189a70c72 0x1e1c377872f129d 0x14e607185390f1a 0x14e427484c310ad) (w 0x12b4085884b0696 0x42e0a28bad028a 0x272a0a2c5ff0c69 0x42c42d47f38b12)) (q (w 0x72c5388bb28217 0x65c19a49d383b6 0x2eb62f08962945b 0xc5a085c10b10a5) (w 0x1a1c33e887f01a6 0x37c43f4bb38d46 0x2f4e396831517a3 0xe944b1856f0665))))))) (q (q (q (q (q (q (w 0xb5c0e083d497ab 0xdfc0e0892a97af 0x2f661e683d5170a 0x1e5431c85231481) (w 0x188c37986f511c2 0xc94127831497b7 0x10fc271871e849f 0x18e25eec6390c6e)) (q (w 0x216a5efc4e30c4e 0x7fc1354be18b1e 0x1bbc3ed83150446 0xc043c0878d11b6) (w 0xacc2668b4897c7 0x1f6c52086491626 0x184431188db123a 0xaac5a44be5887e))) (q (q (w 0x29043248b13099a 0x9ac53186f50f2a 0xc5418b81ff01a2 0x26fc21f8be50dca) (w 0x18443118be30c72 0x6a405582cd0602 0xe0c1e683cf17c2 0x20cc3d4884d109e)) (q (w 0x165446446f58216 0x19240f780c3099a 0x188c3ed880d1482 0x133621f80290c22) (w 0x1e565df8be10c41 0x1884339833d1095 0x18da531c10b1066 0xc5418b8639099a)))) (q (q (q (w 0x236c48e88c311c2 0x1bd418087090e16 0x217442586230706 0x213c53186650ce6) (w 0x42c41987a9109a 0x1f544c885930992 0x215c2748852899b 0x198c42d44cd899a)) (q (w 0x212c19e86f494c7 0x20cc3c687110f2a 0x2644531885d0216 0x188c31c87d50992) (w 0x1f544c88a6310ba 0x24745b644cd899a 0x1f545df89808deb 0x198c31047959602))) (q (q (w 0x216c589c58d14c7 0x1f6a3eac7d50992 0x15cc11185b90db6 0xf3236dc6110aee) (w 0x1c4437786fb049e 0x3e2127c3010686 0xd0c3ed86f31186 0x2d2611683830c22)) (q (w 0x2efe127878d0c71 0x201c429885b1652 0xe0c3088623099a 0x42c41987d510ba) (w 0x19f2266c7951096 0x188206ac0d501c2 0x24c429447958cca 0x135c51247d58c96))))) (q (q (q (q (w 0x2cc05a8af30a86 0x105c20f803500e2 0x1c6261866f08da 0x14a23cac4c30f29) (w 0x24c60df84b509d2 0x2512594c66f0c41 0xff42534be38b02 0xca42b58be581f6)) (q (w 0x281437288db0eb6 0xd1c429854701c6 0xc041168615099a 0x214a5f3c10b1066) (w 0x1bcc25988cd1796 0x414038832910ae 0x16345f388550802 0xd1c12681250f56))) (q (q (w 0x8b430a8563099a 0x216c08588330602 0x2e441944be78afe 0x215408283011796) (w 0x130c25e885710a6 0x18541168be7095a 0x13340858833068e 0x42c18088329723)) (q (w 0x2fa60d2812097cf 0x25cc5b284a30026 0x21542c384bd0806 0x1334085824d024a) (w 0x126a5f5cb9110b2 0x236c382832913ee 0x12c40718a050dca 0x2e4442c834710a6)))) (q (q (q (w 0x2fac082861717ce 0x27de0858833099a 0x896114822511ad 0x2f9e27184ed0e25) (w 0x27da284c73f0a11 0x1cfe5c888590b0e 0x16624fbc6730c41 0x41418080e31222)) (q (w 0x42c41989118962 0x2d5a5c8c853099a 0x238446684e912d2 0x13a425a853892d3) (w 0x2fb642984cd17d7 0x18845f7c66f10b5 0x2fb442b84b91602 0x18825c8cb9110aa))) (q (q (w 0x1ab432e4bf1897a 0xb84333898b07be 0x13a429c46ad85e6 0x2fd626189f697e7) (w 0x2fd25f6cbed10ad 0x68c5594bf78b26 0x197432c84a51196 0x2b3442a84b90a1e)) (q (w 0x166437288db0e0a 0x20cc42887ab0602 0xf0433284cd0216 0x21460df83d48f57) (w 0x215c3d5c7ab10a5 0x2ace26688511197 0x2a41bf83811205 0x38409485f7064e)))))) (q (q (q (q (q (w 0x25a431c89a70a5e 0x6fc42984b509d2 0x23843a687ab10ae 0x1c24385870f11b6) (w 0x42c419884f1566 0x1eae5c8873f099a 0x17dc5f08a990651 0x42c41984e90c72)) (q (w 0x4a402a873f100e 0xb62094c4cd1722 0x1894313892b0b5e 0x1a3c37186390c7a) (w 0x18942d486369533 0x13b439182d91567 0x1a3c3718a9909c6 0x2a661bf83810d16))) (q (q (w 0x4a6166812910a5 0x2e141e7837f1205 0x213c094878d0e22 0x29c39f810b1066) (w 0x7c26681bf0f56 0x2a641e741299722 0x1bcc46d88e10e12 0x1c2c4b488529207)) (q (w 0x25a626681bf079e 0x2a625fcc59304e5 0x240c094896911de 0x2e4405384cd037e) (w 0x42c419873f0f56 0xc04427884d0f52 0x4a6465810b1066 0x2c043108acd175d)))) (q (q (q (w 0x166437288db0e0a 0x4a44258667099a 0x214c08588330602 0x12e45f6412990ba) (w 0x236c194810510aa 0x9cc0ff8a090dca 0x1cfc40384cd0c42 0x4a43088b9100aa)) (q (w 0x88c08588330602 0x1cfc4038b0104e2 0x216a3d4cb9100aa 0x1cfc40387a905ea) (w 0x2c0450688568f53 0xe0c2668709165a 0x42c41987a91096 0xbac2f647ab8252))) (q (q (w 0x168c2d6882110b6 0x24743248be10b72 0x212c1c186110f56 0x188c08588330f52) (w 0x208639f88070252 0x88c4e682cd04e1 0x4b43c6832b0e22 0x2f844108bbb0c6e)) (q (w 0x212c1c187ab11b6 0x1cfc40384cd0f52 0x18443118b9100aa 0x4b608588330252) (w 0x201c13882230fb5 0x18445c880550e7e 0x1ea608588330252 0x20cc09486110fb5))))) (q (q (q (q (w 0x7fc50447ab8216 0x230c3d5822304de 0x1ea416689cd0e16 0x15439f880711b6) (w 0x42c41983831722 0x2fbc42b47a98252 0xe0c3d48709165a 0x4a4266810b1066)) (q (w 0x164c0968bc1025a 0x13341a0873f100e 0x197a094c10b1066 0x4b617c89c90bc2) (w 0x14b20adc15b09b9 0x196a266c0a9014a 0x197e2e38659034e 0x1cfe28786690cb1))) (q (q (w 0x271a3d4c1d707c9 0x21a3d5ca890cbe 0x55c0bb8173089e 0x55e0e5809c810f) (w 0x2792131c2630835 0x170c2ba444f85d6 0x55e0ed81568b87 0xc5a403c2050d01)) (q (w 0xa9c2b440d781ae 0xdfc34348218556 0x2bc0c98686909b 0x213e154852f0a52) (w 0x21560a881970299 0x18da42dc115029d 0x84c2d683150c06 0x23be50c89709197)))) (q (q (q (w 0x27419cc1150671 0x240e17982e114e2 0x18da2a5c5490a95 0xf724b4c6250b4a) (w 0x18d24e3c66b074a 0xb140fe4a199416 0x180c31d42c18582 0x2c0646188e1062a)) (q (w 0x2e4611f85890ae9 0x289a5d7c34b079d 0x13bc4904a278c46 0x3a406d87e09777) (w 0x231c3c38a289783 0x2922514cbc10636 0x68c04e865307ae 0x15e44e58053066e))) (q (q (w 0xccc2c485750592 0x87a5f0c351047e 0x9c4004801305d2 0x1284206892704de) (w 0x58a206c053066e 0x10bc2cf8361019a 0x128452585d68943 0xba452444a186e6)) (q (w 0x2f8408583990942 0x2742068621147a 0x15e402983370346 0x272c19985750592) (w 0x9ba085c589047e 0x542250c26b016a 0x9c4264895514ee 0x1284085811100d2))))))))) (q (q (q (q (q (q (q (q (w 0x14c16481a3013a 0x272c2ba83370666 0x42e2c4823f0af2 0x87600480130439) (w 0x1fe43e68bcb0fed 0x28a61818a289397 0x1082524c4f316b9 0x24ec5d74a7788de)) (q (w 0x1f8443281b90e5a 0x2af25f0cbc11146 0x1bb446388eb0f0e 0x18244fe89a6957b) (w 0x2f842798abd0636 0x12bc40a49fd9782 0xfea5f0c813102e 0x27420f841700c2))) (q (q (w 0xb1c28885370852 0x15dc56f804f08c2 0x100c4b98ab90946 0xd601a83fa80c3) (w 0x14461a4833f1069 0x1444404833d1009 0xd241a687d68a6f 0x20241a587ce97db)) (q (w 0x13a431c4bed97da 0x52c018814e97df 0x2fee12183368063 0x128c08b842f0a39) (w 0x2b7e201897315be 0x48a5fec50d0cb9 0x18c41aa4bff833a 0x1a9c362892b02aa)))) (q (q (q (w 0x7c415288d682ab 0xa960e083c706a6 0x164c318c06d04e5 0x1b1603782728d4f) (w 0x1b1c4df4c018b26 0x13c427287810e02 0x5942aa88fd0d4a 0x1f8c079830308ee)) (q (w 0x33c094862f0c1a 0x67c1d687eb143e 0xcd44bb87e1034e 0x3040bf811b0a8e) (w 0x8fc3b6809d0fce 0x1f643e982370476 0xd2c19e87dd0fbe 0x3ce1e1806700a2))) (q (q (w 0xb34139826b0d4e 0x12d441f47018b26 0x1f4c41a89f71086 0x46c19a4c03895a) (w 0x21943b98a71180b 0x12bc3b84c078136 0x2abc19a811b0ebe 0x26c25689f714e2)) (q (w 0x219c0d38a308137 0x12d4258833510d2 0x26c3b187d70236 0xd420b409b980e) (w 0x301e212845b08ba 0x8dc04d823b013a 0x12b403380510b26 0x30261a087d68137))))) (q (q (q (q (w 0x302433883410fd1 0x26c60184ad0c42 0x12bc3f1409b8b26 0x22aa601c7e10fca) (w 0x2282605c4b50962 0x300c60588a30966 0xc241c6832c9807 0x1a9c380809a865b)) (q (w 0xb342c9826b04e6 0x13bc0da89208137 0x16762ce85da8e03 0x30362fa85f3058e) (w 0x1972607c341108d 0x2744c583e30336 0x118422f86589823 0x3016602809c9827))) (q (q (w 0xd2c4bb811b0ec5 0xd2c3b14c15846e 0xd2c6048834982f 0x14460a809c9833) (w 0x218a60acc190476 0x305660a8c1b8696 0x301260ec34b10dd 0xd0441e4c0594e2)) (q (w 0x30861a08840983f 0x29c404e8a2d07c5 0x3096028823b1847 0x229a613c34b10cd) (w 0x30ae4328c298ce2 0x1e4c09888cd16b9 0x140c274897f0faa 0x22d23eac60f0c46)))) (q (q (q (w 0x62616c8690ce2 0x211c11b823b180a 0x144338889b0682 0x16e437a872a985f) (w 0x2d8c2d185ef1796 0x19c445e46f58c46 0x283c4344b638cce 0xd2c615886d179a)) (q (w 0x4a461380d10c52 0x67c1d68a1f019e 0x27408d8335034e 0x306411b823b182e) (w 0x164c30e8c2f180e 0x21b250fc06700a2 0x306411f8c0d0696 0x30944234c15982a))) (q (q (w 0x1bd44244c319136 0x3084421883f1822 0x29742f98c25058e 0x305402883411862) (w 0x188426184bd0826 0x19c13586a7143e 0x26c2c982cd04e6 0x18d457e8780943f)) (q (w 0x30343f586230a06 0x1db260ac5f50b46 0x1f4c11b89770236 0x308660887d7067a) (w 0x27423b84e9182a 0x1f7c02885f3058e 0x12f420987e10fc6 0x1f9403385930c42)))))) (q (q (q (q (q (w 0x3cc3eb4c15941e 0x9ac3538c150ce2 0x26c2c982cd04e6 0x18a45e6409b943e) (w 0x2dfc610809c81e7 0x1f4a610c7df00a2 0x26c3f44c25867a 0x24fc47e409b943e)) (q (w 0x18e249fc60f15fa 0x188c180893f0f02 0x287e281847709d2 0x18d423185a30be9) (w 0x30c63a387810a4e 0x17ca619c9890495 0xc445e64c358826 0x1fa449fcc31127e))) (q (q (w 0x11dc28184e90c46 0x12f43f087e50fc6 0x164c31084ad0986 0xf0c4ed4c31859a) (w 0x1f8c3f486710fae 0x30de26184bd0fca 0x24ac2d184350abd 0x16e415585bb0bde)) (q (w 0x1f9c30685470c92 0x118c05784a30806 0x14bc27e85010a0e 0x1e6c3ee82cd1242) (w 0x1d543c0891d0fb2 0x18e43c5874d0f0e 0x2c8c5da49218c46 0x121c23e83f707ea)))) (q (q (q (w 0x11fc18888fc88fb 0x19242dd847d0d26 0x100c3f3860d0a8e 0x1f7427e85010946) (w 0x276c3f187d90f36 0x13a431c8781123a 0x2ae43f3447d8c46 0x2904326860d0b72)) (q (w 0x2474490847d0c9b 0x276c31c87e30f02 0x1f5c27483c30792 0x188c50786710fca) (w 0x7fc2c987e9186e 0x11f604d87e11862 0x1d542af84850aa9 0x192a242c6350f0e))) (q (q (w 0x2c9435186938a0e 0xc0c5c349218c22 0x18f42a386130c52 0xebc2d187e70252) (w 0x118c32e85f51512 0x14a429787d309fa 0x1f9416683c9067a 0x12f43f184ad141e)) (q (w 0x29ca1e4c6630c42 0x2e1e32e833509fa 0x30cc5254c31874a 0x196a61bcc1100da) (w 0x30ee1d38c398b96 0x30dc3f386131861 0xf243eb8c3b0f56 0x12b425e87e308ee))))) (q (q (q (q (w 0x198c3f2862109d2 0x1cdc3a487e9141e 0x1f7c3ce82cd0b26 0xf2623e87eb0fc2) (w 0xccc1f1823b02ad 0x18a431d4c37874a 0x1f441b385ad0252 0x1e7460888f71732)) (q (w 0x1fa261ec6670fbe 0x3a43e68c3d1876 0x1f8c27484771426 0x12b426184bd0fca) (w 0xb342c986670c42 0x233423e87eb0fc2 0x1de261ec3c911c2 0x1fa43e885f508e2))) (q (q (w 0x18f409485a30b5a 0x1f4c27487cd12da 0x130c19e87e513fa 0xb342c98621095a) (w 0x1f843ef879d03fe 0xf0c1e488e10136 0x1fa21e1cc3d0fae 0x1fac1e183c98cc6)) (q (w 0x11f61a083c388fa 0x26c0ff89a70635 0x1ccc37780dd09d2 0x11dc571872f0f0e) (w 0x20fc1e184bd1082 0x164c31084c31086 0xf7223ec47d0fe2 0x180c18d47cd8732)))) (q (q (q (w 0x1cbc377878717de 0x27f606e8ae30e66 0xe642818a730669 0x291c61881291002) (w 0x184c38286ef0fea 0x1cac399834b01c6 0x27f44e587fd0ff2 0x87a4e5c621095a)) (q (w 0x65c09183650012 0xcd41f183dd03ee 0x2e324fec3990666 0x4a43148a470606) (w 0x151c5e0886513fa 0x22943fb834b0c26 0x7fc16689cb1142 0x29ce51487f69397))) (q (q (w 0x29cc23b8a290ff1 0x2192514c621097a 0x309c23b8a738696 0x272c514812913fa) (w 0x188425e81ff059a 0x4a43778a469397 0x12344fe87331453 0xd2c07184f310d2)) (q (w 0x22ac45187fb08ee 0xb3423e810b1396 0x12b41e1809b03fe 0x164c31084bd0986) (w 0x30411f892688fb 0x15242a3830f1166 0x13941fb860f11fa 0x2d744a188b70872))))))) (q (q (q (q (q (q (w 0x22ac4348c3708ee 0x1efc44988910f7a 0x2af24e5cb1b0c52 0x1bb447589cb09d2) (w 0x38c1818a470dca 0x118c2f988a69397 0x4c45b6852d0b72 0x1e2c3bb891d0e9a)) (q (w 0x209c4b885ad0f02 0x2524454836b0a06 0x228c4508865186e 0xb344e5888b0f6e) (w 0x12b41e1809b03fe 0x188423e84bd0986 0xf0c1a586290b26 0x13f45c0886a8eef))) (q (q (w 0xcd432e823f01f6 0x149a3dbc3af0666 0x21bc28186f508c6 0x1cbc382874b0f6e) (w 0x13a45e584770e56 0xd2c434886d10ca 0x1ddc09489fd184e 0x12b41e1809b059a)) (q (w 0x164c31084bd0986 0x13402882708deb 0x223c3ea88928e97 0xdd41cf895b113e) (w 0x1dde1b38b9907ba 0x2e641ee888b12b5 0x1ede60c83670eee 0x13a40718abd148d)))) (q (q (q (w 0x272e1a088428fab 0x1f544fec341107d 0x1edc09484ad1396 0x130c25e847d0dea) (w 0x26c0ff8621095a 0x164c166874b0786 0x1d8c338801888fb 0xf6c16581568deb)) (q (w 0x1ede1a088488597 0x22ba571c671181d 0x193a5c0c8670ce2 0x2af418d4b95972a) (w 0x38c5ab860917df 0x7fc4b584e9096a 0x30ac61684e90c46 0x19c4435496b8696))) (q (q (w 0x21b261fc8b9187b 0x25ac620c66f0ce6 0x198c436496b8696 0x25ac621cb6310de) (w 0x55c1ed496b8696 0x1e1c50c4c4586ce 0x25ac04d4c4791d6 0xfea04dc47d0786)) (q (w 0x4ac5ae43c38896 0x1d2438288cd0c9e 0x12cc27485290e8e 0x1fa450787e48257) (w 0x4bc5ca8a1288fb 0x4ae23b812b0262 0x4be06e84f31549 0x183c098c5030255))))) (q (q (q (q (w 0x17d401f83c292d7 0x11c435384010836 0xbd460887ab00da 0x198c31084bd1876) (w 0x112c2fa4a138b26 0x104620883fb172b 0x196c19985df04c5 0x12143148129075e)) (q (w 0x1e1c397848d0622 0x188425685a30c7a 0x98e0ff85930cc6 0x11c42098c2104e1) (w 0x11dc20882630bea 0x1f5c19e87d30fc2 0x1e7420087df1426 0x188425e87e30c26))) (q (q (w 0x198c3f385470b26 0xc46494833484c7 0x11c4208ca61013a 0xfc493841b0476) (w 0x1f4c131800900ce 0x1f7c50987d7067a 0x198c31084bd0802 0x9ca131c79d0b26)) (q (w 0x98c13586a7182a 0x164c3318621095a 0xb8c530831084c7 0x8f43d5441385ee) (w 0xcf43e9841304c6 0x198c2748a130fae 0x1f843ef879d0b26 0x164c51c862084c7)))) (q (q (q (w 0x103611f840c9253 0x14a2131c2630fd1 0x13a428189db078a 0x14a41e2864c93b7) (w 0x157c18984928c9b 0x1d5439785ab07ea 0xe142de86488627 0x7cc11a45bd8c1a)) (q (w 0x16ec2cd86cf0ada 0x188c49586870b4a 0x8d62a3860d0eb6 0x2741e8823b13d9) (w 0x16f411a809f0382 0x47c3f385470626 0x128c25283fd0806 0x193427e85010a0e))) (q (q (w 0x9344ed87e3097a 0x1e6c3ee809b0b26 0xc7c3ec87df0f3a 0x1c443c0891d0f0e) (w 0x18e43c5874d0f1a 0x13a413187eb0c46 0x2abc4c243138fc2 0x7041e883750666)) (q (w 0x1914295459b813e 0x1c941ff856d08ca 0xccc34787170446 0xdd41e2838715ee) (w 0x14941e8464d8c1a 0x7fc35346cf9482 0x8ec171855f013a 0xccc55785ab07ea)))))) (q (q (q (q (q (w 0x16f436783750c9a 0x24743ad860d0a8e 0x1d343c387550f02 0x1c442cd84af0f16) (w 0x13a431186390f1a 0x193620187f28b37 0xc4c601859b0fce 0x1e743cd87dd0136)) (q (w 0x98c3f585210fbe 0x11dc49f43138fc2 0x12b425e87e30a06 0x1f5c17a86710c42) (w 0x164c31184e90626 0xc4e3f082630fd6 0x12f43f08a1f0fc5 0x30243388621095a))) (q (q (w 0x164c18987d3067a 0x128a131c2630fd6 0xc4e2018ab91232 0x98e23e82630fd1) (w 0x130c310834b1881 0x1ddc3fd447d8b26 0x1efc1818129025e 0x22ac23b834b10d2)) (q (w 0x25244b88b608b37 0x1cac5ae84f30ff6 0x166c35288fd0f0e 0x12b425e88ab08ee) (w 0x30b445a862105ea 0x38c44987bf0b26 0x18342a3834b10d2 0x2740ce82208b37)))) (q (q (q (w 0xccc11d8c4505e6 0x1a961cc8367066a 0x98c23e859b1145 0x272c5fa8c1888fb) (w 0x24a22cdc2630b26 0x21a461688b505ea 0x194a367c8b30696 0x15d419983370346)) (q (w 0xd2c4354653847e 0xfec0368a768eef 0x249c214809d0012 0x14c1d585d70346) (w 0x194c2ba8333066e 0x1ddc030823f0fe6 0x130c4fb86211836 0x164c23e86cf141e))) (q (q (w 0x11f62cd863f04c6 0x8ec60684711845 0x24a42c98a5d0e96 0x292c538459b85ea) (w 0x1d2c52e859b0666 0x2fba2cdc59305ea 0x22ba367c0e309d2 0x166c45380e3179a)) (q (w 0x183c0988a729233 0x3345ff4131984e 0x4c2110c221019b 0x188425684bd1232) (w 0x11f431f82630b26 0xe6411083348263 0x1fdc28187008443 0x25ac5c047019142))))) (q (q (q (q (w 0x98c11083670e02 0x88609883c108fa 0x4bc0ff86090d9d 0x1a9404e87ff0d4e) (w 0xccc11d80511136 0x2534551412f8732 0x99611d82f304ca 0x2abc132812f1855)) (q (w 0x11f41318221097a 0x4c433885930782 0x4be09483990666 0x98c09784b51855) (w 0x4be1e0813108fa 0x24f418182130d9d 0x9961e08221896a 0x7fc367c4b50fa9))) (q (q (w 0x1c062c9806704e6 0x7fc13586a7185d 0x9942c987010d9e 0x11f4131812f1852) (w 0x6fc1e8412f8262 0x2df4135426586fa 0x7fc1028557042a 0x38c3678bb50926)) (q (w 0x151c13287ad0606 0x194c59b87770c1a 0x1e1c3ad87110e5e 0x13a431c87810f1a) (w 0x9961a884b50b26 0x1b423884271519 0xcd41d6809d0a3a 0xcca2abc993094a)))) (q (q (q (w 0x262411b806d132a 0x155c08e811f182e 0x2aba08fc74b1836 0x11c404e83ad875a) (w 0x9c401f823b0842 0x12f408f806704e6 0x4a44b58677184e 0x148431f84b504ca)) (q (w 0x19e2c9874b1836 0x19dc61383ad05c5 0x306c290863f12d6 0x4a208fca73096a) (w 0x1ebc539811f0442 0x4bc53980670696 0x26c131847d0262 0x27f4259896a80cf))) (q (q (w 0x12f457186208137 0x30641a0809b1082 0x98c2c9847d00ce 0xbd460740678c46) (w 0x1d2c5098c0e8137 0x164c60c8c1f0136 0x26e13180670f6e 0x3342ea859f06c5)) (q (w 0xccc19a823f0476 0x47e31486610252 0xfec2ea84710835 0x1b40048427085e) (w 0x27420081230a36 0x196c5bf823f034a 0x304c1988333066a 0x4a407180f2825f)))))))) (q (q (q (q (q (q (q (w 0x3ce1d283af14e6 0x4be2c9812f0cb9 0x168c274862913fd 0x11dc20984710bea) (w 0x309c094809d01c6 0xed453987af10da 0x4bc1d283af076e 0xd2c04d85931826)) (q (w 0x12f4256852104c6 0x2f3427e811e8263 0x8fc3bb86130256 0x309c07180f30666) (w 0x4c4333866314e6 0x12f425682630136 0x310c2cd88bc81e7 0xd2c03380f3183a))) (q (q (w 0x1882079c09b04c6 0x19c2c980f31886 0x21a2079c2630696 0x22da08fc7950cce) (w 0x4ba095cc1d17ee 0x21a431083a5097a 0x3cc0958795023e 0x19c13185930696)) (q (w 0x86413940678136 0x3ce174805f0137 0x47e11d83b50665 0x4ae0278051066d) (w 0x4be46688e114b5 0x55a098c2130635 0x8861f283dd074e 0x191a131c3af0cb5)))) (q (q (q (w 0x30943eb42658c46 0x306c3ef43a79832 0xcdc0d18332875b 0x11f64b48bdc8827) (w 0x20122abc01313f5 0x55a2cdc341069a 0xb861ee83df05c2 0x19a330c0670b35)) (q (w 0x12f45ad46a7824a 0x8ec1d583328d9f 0x29c4557809c8757 0x1d2e09589268e03) (w 0x102e255840b0949 0x18c23bbc3990665 0x6745c442f385e6 0x5bc0b1419d86c6))) (q (q (w 0xa441ae80bf08a2 0xfc019828f0516 0x13ea03dc07b0012 0x11bc2a1853d03ba) (w 0x19c5f9416f8baa 0x1d0a145c4b5024a 0xa4644f8017002a 0x2ca2228c8ed0c79)) (q (w 0x1dbc3ed44fb8b1e 0x107c29d814c8a7b 0x268229dc06f02a2 0x9f41b0476f86ee) (w 0x1f562c786208f6f 0x97248cc8fd0ea1 0x135c28f425d8dae 0x24a613c835a924f))))) (q (q (q (q (w 0xca249fc4f313e9 0x25ae18080e315aa 0xa424c2c1fb0491 0x1d0a148c89f001a) (w 0x5f40bb808302ba 0x14c200499386d2 0x177602985dc8803 0x30b24cac0531761)) (q (w 0x2440ca49db9882 0x27b63358c3a832b 0x2532196c6110659 0xd3c58f494d980e) (w 0x27ee1a78b3e93eb 0x1c24fec33f1409 0x12d45e540718b1a 0x113e2d9844e940b))) (q (q (w 0x2442509c3b71459 0x442ab49118682 0x287e25f89c48aaf 0x202a4a9c12b12a5) (w 0xd9c1ac480b8f3e 0x28e644c8b4286b3 0x4b252dc89d1689 0x12bc5e6412d8bce)) (q (w 0x2a360078c0494ef 0x25aa3b7c33d0edd 0x115c569496b8682 0x2b563078adc95a7) (w 0x824e7ca95139d 0x11c08140218696 0x2a5630b8ba88207 0x24b2112c0490449)))) (q (q (q (w 0xdac4e9492d8682 0x141622b850493a7 0x2d622f3c5e71759 0x123c4274add8696) (w 0x2b8e6098c10909f 0x18258fc34f169d 0xf9c1874061896e 0x1c963928464861f)) (q (w 0x149c05684350d1e 0x63c22c80470a52 0x1d344bf82b50c9e 0x1e1c397848b0f16) (w 0x1c1423b860f0a06 0x1e0448e8b6d095e 0x10d627486230c72 0x3e259fc34b1629))) (q (q (w 0xd045ce40f9867e 0x2d161a08b8e9687 0x5ba49fc0dd127d 0x1a40a3416f8126) (w 0x13760af84dc969f 0x28ba5acc4c709f5 0x13ac0748477095e 0x2db60af817a96b7)) (q (w 0x15aa587c223161d 0x185411689fd15f6 0x18445bc456b8a8e 0x2df637d875896f3) (w 0x9822b5c57f0ad5 0xfcc2fa8421059a 0x234457a855d0b46 0x15fc2a3820d0d22)))))) (q (q (q (q (q (w 0x293e10b8a4e84c3 0x7125c7c3750cb9 0x80434041c58d9a 0x2f4423e42018416) (w 0x230c470872d062a 0x16ac271892a8d9b 0x188c4b489bf0c72 0x1ee235807a973b)) (q (w 0x1e443b985b313ca 0x2dec1ad815f04f6 0xcc41b4835d0ef2 0x214c1cb87f702fe) (w 0x1cb44e1883f1782 0x222c44487b501f2 0x8341ba834f024a 0x1e4403d87729753))) (q (q (w 0xd6c0af86ab04f6 0xcc41ae877916f6 0xe04429883f06d2 0x1fdc495817f06f6) (w 0x168c2d584ef09c6 0x1e1c4b486370c72 0x229c4138ba9118e 0x27ec16682d105a6)) (q (w 0x1ed4366870b10a2 0xd3c438888b1112 0x1e125d4c20d06ea 0x9e449b827d00f6) (w 0x13bc5e0816680f7 0x87403d877282cf 0x16cc4f2407b84f6 0xd740af878500f6)))) (q (q (q (w 0x1fdc1b48aa106b6 0xdd40bf818b02ce 0x59e276863c80f7 0x1ec495818b8b56) (w 0xb4416988a7104e 0x1e1c42889fb059a 0x1bb446386c90e1a 0x1894313831510a6)) (q (w 0x22243da86030c52 0x9340df812510e2 0x2f4a03dc20d069e 0x1a1c5ce878d0dde) (w 0x1c2c1c2838713f6 0x83403d86cd1752 0xd3c43888890f6a 0x2cb45e4870880f7))) (q (q (w 0xd3e33883dc843b 0xa62366c15f06b9 0x19c41f249e584f2 0x18ea5d6c2ef1753) (w 0x84c3148a4711da 0x27241f24bb18b5a 0x2ec4419835d073a 0x137c3d3883d0ce2)) (q (w 0x2f2617a83e4873b 0xf725e5c8cd1401 0x16342f64bcd8592 0x72c4e48bcd17a3) (w 0x2fd63d3883d02ae 0x286646688e11431 0x118c2c68bcd0be5 0x168c50c87490a5e))))) (q (q (q (q (w 0x20fc25a80e317ea 0x75c3e981a909be 0x72c4e481df1086 0x19c43d3883d02ae) (w 0x19c417c83e49433 0x2fd62638620979b 0x21245fbc4351081 0x210c4e483a90982)) (q (w 0x2fd41f283df0c42 0x207a5ffc7a7107a 0x2724177819f073a 0x1e9c41e83e507be) (w 0x16345ff87d301c6 0xe7641f8a190ce2 0xf941ef82f91315 0x23604687689433))) (q (q (w 0x191e32582b50c8d 0x88450c81cb1391 0x27241ed47698cd6 0x252a50cc95b02b2) (w 0x5e403985ad0412 0x201433883df033e 0xe7416682f51392 0x1da4424862f103e)) (q (w 0x4c2039c83d0f4e 0x1cc5d4439d8606 0x256c50c835c80e7 0x1e9c41e80731066) (w 0x1da62748bb080e7 0x1ca50cc21110fd 0x21fc5ee4073979a 0x1ce5d680729753)))) (q (q (q (w 0x20f40e589c9069d 0x17b21a7c0730f4e 0x2c225d6c5f3088e 0x198458a4bcd89d2) (w 0x18dc3c686ef107e 0x72c4e48bd10b46 0xb241ec81d70fa6 0x262c424862f02ae)) (q (w 0x1e9c1a7895b1066 0x1ce41e807303b6 0xd6a1a7c39b06bd 0x57c4cd435f873e) (w 0x39443f466186d2 0x23844d3831681cb 0xe34548499b9186 0x1f9433287ea962b))) (q (q (w 0x21bc332886897a3 0x3016332883097ff 0xd0c1e6893b01f1 0x9045338358980f) (w 0xef2120c1f703f6 0x2df44ef435990be 0x15fc45c49df8602 0xd62604c81b16fb)) (q (w 0x16cc3be43598576 0x67c04e477d853a 0x85c53383610582 0x303613d801106d2) (w 0xb0416482970b41 0xd840cf8779077a 0x1f400b895b133e 0x443308369010a))))))) (q (q (q (q (q (q (w 0xc044b3429784f6 0x25fa1dec8350583 0x30343be497f8c46 0xa5c008866105be) (w 0xda41ad8361033e 0x161c2004c0d84f6 0x211a608c4210832 0x206a60ac8b91692)) (q (w 0xba44cc4c17841a 0x293a4ccc01114a2 0xa5c3b242398472 0x23941e6429786d2) (w 0x2a3a472c8bd0c46 0x175a368c9d50da2 0x29543254a4f857a 0x236c48e8b7914ab))) (q (q (w 0x1084264874a9833 0xd64527842907f6 0xd6c008800b0026 0x1d9260dc27b06d2) (w 0x11340bc4c1d86ea 0x21dc4af8274983f 0x1d944e0835892bf 0xa740088661002e)) (q (w 0xd6613d829706d2 0xd6c4e0c375180d 0x3034166886d108e 0xda414e801110be) (w 0x2d2a610c27b052e 0x244c5834b4b8b0e 0x293c54f8375079a 0x22f41a48b4b0b72)))) (q (q (q (w 0x9ec43b82cd10da 0x308413d81ff053a 0xa5c14e885f181a 0x244e1b4801104f6) (w 0x2802487c90f026d 0x1e343c386ef0e5e 0x38c27484b50c6a 0x55c1cd87649403)) (q (w 0x192254fc3690022 0x10c413a4b4b8f26 0xa7412083e507b6 0x9ec1b4829710be) (w 0xa72120ca9f0022 0x8e414b877d12be 0xda4330827b0486 0x1df61fd8c108863))) (q (q (w 0x100c05a80bd1835 0x161c15e857705fe 0x90c21882df04ea 0x4413d887710f6) (w 0xbfe120823906d2 0x10c660682391035 0x257e606824110d9 0x9ec1b48913053d)) (q (w 0x1e1c4ec4913852e 0x276637588c711a2 0x3e418e8489107d 0x1226346856113b2) (w 0x13a445a87951179 0x231c3c3863d137e 0x15f4453884701f2 0x257c48985a30912))))) (q (q (q (q (w 0x8e429b8431181a 0x10c4106824105fe 0xcac2fe83228473 0x26642d88c168647) (w 0xa5c00b836102b2 0xcae1b4866104f6 0x21dc3aa8a791179 0x302445c848915ea)) (q (w 0xd2419585a30472 0xd840ac89991036 0x16c41b4829704f6 0x277a195c661002e) (w 0x7fc2a3855b067e 0xa6460488b9108e 0x206c42f82410732 0x26643b2837510da))) (q (q (w 0xa5c13d836102b2 0x5c2d885a306d2 0x90619580110cc2 0xa7416f89991035) (w 0xd840ac82970482 0xcae13d83690022 0xd840ac82ff06b1 0xbfe120827b06d2)) (q (w 0x22e41acc6d1108d 0x176443b85110863 0xb7c15d832b05fe 0x16840ff82cd10be) (w 0x564120829f053a 0x5c3b2836106ea 0x44330827b052e 0x3034218424186d2)))) (q (q (q (w 0xb341ba81ff0a22 0xd2460b86d285ff 0x16cc43688b9108e 0xb3417f829f0b46) (w 0x9041b4827b052e 0x144424442ff849a 0x16cc0ff8c0910da 0xa5c14e82990b46)) (q (w 0x934120836904f6 0xcac17f87648657 0xb7c40d42ff86d2 0x10c61b487648657) (w 0x294414e85b31035 0x24ec467448984f6 0x34429b83cd0ac3 0x206c16f815902e6))) (q (q (w 0xb341ba8809100a 0x90417f848912aa 0x442188369052e 0xa7c0ac8c1e8b43) (w 0x25542d082171332 0xa5c17f84310912 0x9041b4801104f6 0xa640fb82ca853f)) (q (w 0xda414b801110be 0x1ac07a42cb84f6 0x256c0ed80bf02fa 0x16cc22385d30596) (w 0x217c1af829d1556 0x9ec14b8013053e 0x10a41b480110016 0xe64165429f8482)))))) (q (q (q (q (q (w 0xbfe5618af48597 0xd7e40d88b9117a 0x7fc14c820d0655 0x3ac43f432b86d2) (w 0x1c2c4618315063a 0x1694272871f079a 0x1f1444088a711ca 0xb3443683491132)) (q (w 0x206c1af85a3053a 0x174c16583690656 0x90421984290022 0xa7c43d899910ee) (w 0xb2e1b4829704f6 0xa7616f85b30539 0x229c3f48beb1169 0xd7e0c781368657))) (q (q (w 0x21ec14e8c1d0595 0x9ec14b8241053e 0x90611c83690022 0xa5e1e688e312e1) (w 0x27214ec4e91249 0xc5214fc4130756 0xb82165c301067a 0x10c61b38b9912b6)) (q (w 0x122610689ad15e9 0x83457a88d31385 0x15ce2c085728b43 0xa1a2e9c33f14d1) (w 0x15e22ecc2d3040e 0xb5435145798b0a 0x16da2c2c713059e 0x222a330c42d084a)))) (q (q (q (w 0xe0c548468d886a 0x24aa368c33d0602 0xd941ee46d385aa 0x223c30e84a28ecb) (w 0x227c22e845f0d1a 0x297433786631126 0x204433082eb0b1e 0x198c609445f9136)) (q (w 0xcfc547461d913e 0xbfe17f861c8cc3 0x1876106833f04bd 0x106a17fc5a305fd) (w 0x225a019c033007e 0x117423082ff0ae6 0x2c5217fc45f1136 0xdc150445d8612))) (q (q (w 0x70434540378432 0x16434d868688bf 0x1a36103831c8ae7 0x223a2bcc23f0af1) (w 0x2fac21a87df0982 0x157c1f98a368fbf 0x225c3c385470eaa 0x15e42d6821312e2)) (q (w 0xcf4175883d104a 0x198c44f83ad1592 0x109423085ef0bd6 0x226c215842d08b6) (w 0x226c2c683c105fe 0x25343ef888a875b 0x198c449889f0b1a 0xeb61d6889b0cde))))) (w 0xeb4212c58d0bd5 0xbfc44d845b08c2 0x75b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2251510887994791519974630409420804),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,131952268165252),(16,3246919717339086921733),(17,217903139613411996409645965317),(19,6896682827702129255294348120162317),(23,128450877253388956818538501),(24,972865490711134341),(25,1044949476048150661),(26,13691822217),(27,71333560125763489614700677),(44,1188963496839159812),(45,1188972292932182020),(48,77682855937220838348824791),(51,11342643257),(56,1085491218543345816),(57,8892199941622394495030),(59,25942680003083386629978382538154258800297690316804),(61,3579046688406708232217),(67,3813518905222927766863770389971076),(70,13540261456164526620678),(77,8560081978854747472005),(100,28683330126454147512456834814838538996538088325143),(102,117658147291287),(106,118780098020886115820675078),(107,1387139474911371283),(114,14647012060140283273222),(118,1703885825068828578298268649308164),(121,1044930232648343685),(123,65287639638496748743229572),(124,20669980713),(129,1764762774112797123438590556241924),(133,127005875314844),(134,10256777031044749778962),(135,972864941223780499),(143,140200014897321),(144,819742003801809042),(145,963857191877664914),(148,1523770),(149,1499271),(150,631422266413371883133789937798),(151,1878051628054650948),(152,169328146489364),(162,208914457845852),(170,234970917046957106232311787439121556788302328103043078),(171,7600927848764735201414),(173,999920078253449373),(179,208914457829453),(183,633897844481871197356252922001),(192,792376530320781444725915140127),(193,12986944727638819987479),(196,94905178124557991190716439),(197,25502163021),(202,103366643687583),(206,65893578467996486855745682),(215,693275741697817797491660365832),(225,1582186419313723367543556622385158),(226,1947304454500553425822304321011718),(227,1947304459941199242945950717706246),(230,8301962670360853979270),(252,584378427639960483573290868876),(256,14647012054643261980678),(269,11544101029),(270,314472436869256945787946336281),(272,633902376736042989820562350214),(274,1582191373794258791636246970105860),(282,309054892041300613851524846735512389797665676713918470),(284,8523323606392999534749),(286,1148545463831879849),(288,927844339186688157),(291,819750800968704162),(292,1035923583082487970),(293,1035927981531652258),(295,15975411828326790520873),(302,130870057148278909912268836),(304,8620657979698414938801814790144041),(305,1153061708312830135),(306,1720444884563640414),(314,15973802150),(319,128654404575399),(320,169328750559252),(324,6085460710890110692861538700902412),(325,92915242803225),(328,1144042962843959422),(331,4685765762786624143405),(334,32644576180786993582964768),(335,62266579616688621552271494),(338,1924905699427054138844654218362020541764606029068599607300),(352,11437373172956122243097),(357,169329153204260),(367,8892258482369632387206),(368,633887566915123853897371984006),(369,8892258482369363951750),(377,1044941227764777105),(383,1941711),(389,14499438109751106387972),(390,69823067010598546839830662),(391,37726371519691933227391263385283316031883854266372),(392,1153061705091571871),(393,945856316234936836294412550262),(401,11437260579666835849238),(405,131956428963896),(406,11437553315291882373142),(408,12752183431),(412,855784545655709849),(418,756688304644497463),(423,7121289991997915218074),(428,594266228782083530729640501284),(431,693273020692386448246155976724),(453,93696104717478324525588505),(459,2555776747748960717202868393869318),(462,169328750469140),(467,105565331324985),(469,102816619552937),(470,1695809),(477,886437308456641222540566257762),(478,767580859511283963824234233881),(479,1144019321196298385),(481,15906414724),(484,141304358174744),(500,21878325319),(503,887298196832829572),(504,109412279795844),(509,13691822212),(511,21878194247),(512,15436792007),(514,126456052408487),(517,128108004565142),(518,574474001701282437320481636497),(520,77380661222655999282905222),(521,12282282143),(529,33551602663466231138893873),(530,1153054011731837136),(536,77378853383192179278848134),(538,69825498636373),(540,12544182333624451440660),(542,10330573028832560971783),(545,1044953874094424196),(551,72845344643623477736407197),(552,20737523804),(558,11437553315291949621286),(559,1012664271464551554390421651462),(562,184723389906960),(570,1080987069898653840),(574,14611532741313085161538),(578,2474746158139388247277773957398549),(580,486445388363350057),(583,1585320401054588960),(587,103367511432038939215175750),(589,103367511405016791560798230),(591,9445881502955711479991),(592,1044928033423917201),(596,1040453574210543766),(614,12986944728738331500553),(620,8154447273364171366557),(622,999920078253678749),(624,12544222869320035377172),(637,132506252411049),(642,1967628966458137380985054450286598),(644,14462814860124271362078),(645,12913288357382577635358),(648,105565330546729),(653,1008928926708973726),(654,1144037465621479582),(655,1144036915530088606),(667,105565331456057),(668,414379549934419993),(669,5213153737606007750029208848638100),(670,35665710034615109809389600),(677,245139331487481008941919420420),(679,255045572327589054522597621764),(681,31737697362157080349704242),(682,4501537032623404761138),(683,963870936913961112),(688,176475374805012),(693,463909248217456660),(697,193132549882357630730099539972),(706,17614096554156082120668578286408024070),(716,1387155418232799257),(717,100066832883737),(718,1144045712898310318),(720,486445388564725801),(734,14093884496543895527471),(735,1648378493627318318),(736,1648386740300103726),(737,1085496718383702182),(743,1153061708111528111),(745,169328482033705),(746,1080995317913796782),(747,1144046262788374702),(748,11068532868722635128873),(749,1144045712696983726),(750,128107467563177),(755,9408924973208125759665),(760,77380661380310575825158317),(773,15938536383717355175986),(780,14647282313506220326966),(782,10920940896236622626824),(792,1044931881915941009),(803,14093884496544902397999),(806,127008022913193),(807,103367511432038939215175702),(809,77682044239927205229420713),(815,1153061708514517151),(816,1396172513494884393),(828,14351864145614343290884),(829,32039854998555396720312336),(830,14499438098204019703812),(831,1825580282690812405835944039596036),(832,14647012050793696116740),(833,14794586003383372529668),(834,14794766178158820032578),(835,14610172612439680614406),(836,15089733908562725355524),(837,15089787958356128956422),(838,1387139474575925268),(839,14351918195407746891782),(840,3481897),(841,115457101795695840645857311),(842,3547417),(845,3252489),(846,3219725),(847,3350797),(848,15385134061506068627506),(849,14462598659850004201478),(850,62266800995639601359200390),(851,11341864985),(852,3481959),(853,71333523232275341860118673),(854,77076621928289072277954694),(855,17181843672),(856,3252503),(858,3350807),(859,2810137),(861,2629913),(862,3121433),(863,3121509),(864,27204003916433218269806615),(865,14955539120814976124221545636138467334),(866,1044931881915941017),(867,28683330126454147512456834814838538996538088325138),(868,3514653),(869,3547421),(870,986392784616775837),(871,76775645027646455355728055),(872,1396185707835744294),(873,144294678971646624732516993322805295824902),(874,257508454977724304683071471636),(875,3547433),(876,3219755),(877,574474000999981869804061917239),(878,2531629),(879,3481901),(880,3547437),(883,29319587324368660600135688),(884,20737679452),(887,3547445),(888,19607897928538539447156311339269521416),(890,1157514174475042880),(893,3547447),(894,3383611),(895,3416379),(896,64987363732140031550292102),(897,3547451),(898,3383639),(899,756693807639068712),(904,3547457),(905,14499618272979467206722),(907,3252551),(909,1076457628526428294),(910,72844274664906060540878993),(911,14610298737421724516418),(912,104465886945443),(913,15053020595190753755202),(914,213310692229136),(918,1387144421774139412),(919,3449173),(920,3984911099471197782084),(922,1387155418232684569),(924,240188780772717486579109855257),(925,3514711),(927,1148550412104376535),(929,1144003375592931454),(933,963870936712544402),(934,3514721),(935,1035916984536039526),(937,3416421),(938,3449189),(939,196271013724252),(941,3383655),(943,963859390498111574),(945,864780198695960640),(946,9445602264933528371373),(947,819744202422255670),(948,436895897058910228),(950,729666712316706840),(951,4353724367810517450772),(952,1008895386771816544),(953,89070240825428),(954,12617996332616766644249),(955,106115422937254),(956,62266579616690819971547270),(957,631422265417103577517823074438),(958,7969957324525684195460),(959,2211045117290069507489452437585924),(961,36876222431866958167867472),(962,128657491853396),(967,3137845),(968,8043699253277296517204),(970,17114661089),(980,9445602263833278390425),(981,633902378027486221661675831430),(987,1058449279075852442),(998,9445602263834016800944),(1002,140753663361193),(1005,11437512784544570728486),(1017,127006882062505),(1027,14647012052442963558404),(1029,415961757322706005379592093700),(1030,11437512784544570728470),(1040,108203214755541699262816303),(1052,10330573028833030774791),(1062,980472087565864149586362368006),(1063,8032705742153564118512365650313222),(1064,11806353092075854364697),(1066,972864940955304072),(1069,7969817686545936883848),(1081,62870636635070970534658181),(1087,1787965339372404740),(1089,8892123365033620152460),(1091,1148520721598988442),(1119,8892371075659052949640),(1120,11252865191024542220294),(1121,3416373),(1122,25502253115),(1123,3449141),(1124,2150158270771006118228631549427716),(1125,208927879266349),(1126,3416405),(1127,169328549224468),(1128,3481957),(1129,2924853),(1130,1391671665465507876),(1131,1582191371073917402547305542893572),(1132,3514649),(1133,3383607),(1134,2629943),(1135,4058770141604397555753),(1136,3416445),(1139,36875816549438196097155097),(1140,1715907196317270048),(1141,3514709),(1142,3121461),(1143,4685959440663163805732),(1144,4501491993326381367316),(1145,169328549183529),(1146,8892375571561427706001),(1147,5192928270221664118565752806809734),(1148,2548021),(1149,169328549183533),(1150,15237560108916392214578),(1151,1387139474911502377),(1152,855787295844065437),(1153,510089633608678640147733094534),(1154,118210252169363),(1155,8301962670360853946502),(1156,1044931881915711525),(1157,208915397255197),(1158,2793781),(1159,93392766444406249623830548),(1160,391859900516605960),(1162,3137879),(1163,968379479846551575),(1164,13171524772660922433586),(1165,100065961246871),(1166,3383679),(1167,106389051217824416216391709),(1168,65139919988403118505392991128179048454),(1169,11843246596168339816480),(1170,3984911086824867627040),(1171,1144036915731415198),(1172,855787295844196525),(1173,2150158270771006118235229424582662),(1174,292180447927025247431390576660),(1175,1004422574141300882),(1176,12986944728738130567193),(1177,2576168112700718175857000131002448),(1178,141295700672596),(1179,95668115996756),(1180,8892375602351109095560),(1182,97318120980524),(1183,217903139613452532104625856534),(1184,1711434935858536477),(1185,12544177830023884120084),(1186,1148550411701772486),(1187,8560081978304991658116),(1188,633887566915114843949338173574),(1189,4501491969136185868300),(1191,102770058275972434868240404),(1192,8560158545546373832840),(1193,927842139358019728),(1194,927846538478362758),(1195,7600927850414807957638),(1196,869295345141883030),(1197,7600927858112328761478),(1198,1391669466039353380),(1200,70125667260751747770007684),(1201,1153061708312879287),(1202,100616656674966),(1203,93694961032856553415655449),(1204,3113067),(1205,35666447872842963920035862),(1206,25502122043),(1207,25502367789),(1208,25502408749),(1209,127008090284182),(1210,8560329682331811217544),(1211,140200014766230),(1212,8892375573760652378248),(1213,2398328957552069705748),(1214,2398342472749803634708),(1215,1720444883154165822),(1216,17181769881),(1217,11400484201054459166740),(1218,1035923583283822759),(1219,106115422937238),(1220,1044931881915932808),(1221,9408767325230800699526),(1222,25703735404),(1223,9445818456959310102681),(1224,17181253785),(1225,5152276789468475225108085965226110),(1226,15436816583),(1227,140200283398294),(1229,229254348865556),(1230,1153061707440644286),(1231,9408767324131020636294),(1232,4353710855362367897620),(1233,7121298999746791547040),(1234,68010305569566946797682822),(1235,25502122035),(1236,11437553315291949621270),(1237,436895897662816276),(1239,553999933335076900),(1240,62266579616690819971522694),(1241,1720444882952634419),(1242,11585127269531094761514),(1243,139653010940059),(1244,1582191373794443236556237485244420),(1245,549485887541887005),(1246,510089633756279616533794332806),(1247,25502408812),(1248,860223266647048233),(1249,169328750559268),(1250,1040450275608289433),(1251,9408924951217557659824),(1252,8892258491165993844870),(1253,1008906378532036633),(1254,11806488200064675536944),(1255,633902377437140877204492910726),(1256,36876222431851012833017881),(1257,633887566915092320453106311302),(1258,89464310932993562019962916),(1259,25502253155),(1260,169881795100708),(1261,17247764544),(1262,11437512781245968695303),(1264,118209782268057),(1265,1387141124581597225),(1266,56826413396900891879309452),(1267,9445818463005818880169),(1268,12544182333624451366937),(1269,118210252169369),(1270,140203907358895),(1271,139652540383328),(1272,765076263939606970228950638612),(1273,972895730301067417),(1274,84628054292737532555853841),(1275,127558450086081),(1276,127006345191593),(1277,1441187617638129681),(1278,169328482000916),(1279,36876222409345661026320404),(1280,36876222431862007949197337),(1281,1387139475246972948),(1282,1531277205459083289),(1283,2029285979240723038216),(1284,169328549224484),(1285,12544339963460102823956),(1286,17181769953),(1287,1974497),(1288,97019507036796783646097433),(1289,140200014782623),(1290,70126220906306276112539801),(1291,108864805871769),(1292,14647012060141357146118),(1293,486445940535091236),(1294,4501442451533202079764),(1295,127008022913177),(1296,11437512781245968597014),(1297,26598434292055672545771528),(1298,633898146455031147736273125552),(1299,208915732897821),(1300,238056749957140),(1301,9372026980913404117184),(1302,104465886879903),(1303,27808540860944495961063444),(1304,123709958054038),(1305,1144031965311123575),(1306,1144040761404145783),(1307,114362364010649),(1308,72539460291987127899766800),(1309,12987232960764019671120),(1310,9482774999350541476009),(1311,767558489956262898957153607727),(1312,1720444884563509310),(1313,132507124949158),(1314,140203907670182),(1315,169328750395412),(1316,12544177830021266874388),(1317,132502493905041),(1318,132506654728361),(1319,1144046262788374705),(1321,131403183644834),(1322,945851479940961695924276936727),(1323,4390739469092807704596),(1324,103370499912665271219429398),(1325,628911625031406149845175746576),(1327,7969961814378463568008),(1328,9408767324130752200838),(1329,140203907678424),(1330,7600927850414539522182),(1331,56523776100114064710279313),(1333,130857454854279),(1334,7121294495598011400220),(1335,1044953874764980293),(1336,7600927858112060326022),(1337,105558753878041),(1338,972870438983245974),(1339,549492486692315156),(1341,104465886994601),(1342,7969961814378463568020),(1343,62266690297153062937165958),(1344,12544200349672563974164),(1345,999917878961709203),(1346,13134550201577261793301),(1347,127008492945623),(1348,9445881516150924902576),(1349,10478187518766954528788),(1350,7600927853713409859728),(1351,11437445230550160171049),(1353,25502408796),(1354,6937351636593147726148268479406105),(1355,77077913394053208803385520),(1356,517245316191466733386673431436997582520326),(1357,92369177583640),(1358,1153061708514549950),(1360,1058450378587480221),(1361,7600914342914527838352),(1362,4501419933535065227284),(1363,108312365539474),(1364,209460723482644),(1366,1153061707172241598),(1367,118210252169375),(1368,28186722396),(1369,25502244909),(1370,10293634499191645536262),(1371,15973802199),(1372,130857454854359),(1373,9408852893623184130208),(1374,1391662868298637332),(1375,13208400242012188368934),(1376,9408924951217222058144),(1378,14563328084),(1379,8855234388183685071007),(1381,479174069520556074732245631325751803641876),(1382,56830785000684657929700614416927965209),(1383,12544200349672429223955),(1384,693275741697817789794676277265),(1385,2576128492272046993798200480104454),(1386,314473646274691918979631038534),(1387,93700274384203823356239922),(1388,108203214755541697383817257),(1389,123314344747336099095494722),(1390,3578961118363648204820),(1391,628946084066479762274191597721),(1392,14093884482798926413883),(1393,77380661164105355836391558),(1394,76775054668777454925562039),(1395,17181761752),(1396,17181761751),(1397,1008892082800304153),(1398,963857191877664917),(1399,84630378686081857726087176),(1400,13134568226422138445865),(1401,132506252443808),(1402,195720318345257),(1403,119688341966159519812812806),(1404,19647110820271503435890708),(1405,2941237),(1406,8377209640306520406768162532155474),(1407,841868748213791599531883995161),(1408,1878060424415871012),(1409,104465885880343),(1410,633887566915114843949606633606),(1411,176475374764068),(1412,414377898922024985),(1413,963859941059395735),(1414,1053962173263708200),(1415,127558851878951),(1416,1860053724232704050),(1417,17114734808),(1419,12544213862120780636180),(1420,11806208973589243617321),(1421,1531272257522393108),(1422,11806353092076257083421),(1423,435582533303392589543607963695420784451590),(1424,21103076624462356867399398389195079686),(1425,262470492037476332792721752068),(1426,118479416146543790589607942),(1427,12752183319),(1428,132506722246872),(1429,131957100593356),(1430,11806353092076257083417),(1431,886463599936530901493638414374),(1432,980472087565787576298069237766),(1433,1148541614803312800),(1434,254443782487278882599412736104065745586019662980874256),(1435,1531274456747122755),(1436,1585320401323098191),(1437,140200686051478),(1438,4361228154418976123753131645599878),(1439,1387155418836852761),(1440,554629177676250378731163729936),(1441,436896998315450393),(1442,4353814441452332326934),(1443,93695551328668561455898665),(1444,572013781887410217),(1445,15348263093557152038974),(1446,11806488200064675471401),(1447,6235720156976914792593),(1448,1153061708514549982),(1449,1040454672580345942),(1450,36876222431862008754413588),(1451,12544222866021097349140),(1452,132506252026009),(1453,3579060210200236933149),(1454,12544200349122673451028),(1455,864791187838803993),(1456,8265010643660253265948),(1457,17248559230),(1458,8560329690579020873890),(1459,1603338648525578281),(1460,20737392699),(1461,209460723597348),(1462,66499000599488434212601996),(1463,23958863980),(1464,549496335720882217),(1465,77380144655278988483362973),(1466,1387139474911297541),(1467,140202833797318),(1468,11437553318590484504598),(1469,855787295844049043),(1470,131956831232041),(1471,140754602549415),(1472,141301606170688),(1473,11806353092076257083423),(1474,11806353092075854422047),(1475,6937217986825016987094936709685330),(1476,65893578467996486855803026),(1477,19608019702233996458672799008914849812),(1478,11400637341584805478450),(1479,140754602934335),(1480,130857387352233),(1481,3579060210200169750553),(1482,77380144830929271703249072),(1483,292182262422707962826025648148),(1484,9445602263832808628369),(1485,29319587364912053570895901),(1486,7707630115476942362682902230204422),(1487,17181843609),(1488,6308143859172538758806029157777430),(1489,633902075796053851399440351440),(1490,2555776747748960717201219126427654),(1491,1603340846542389284),(1492,7707617738797333633342061898940420),(1493,2576170576490284032236265043787782),(1494,9445818464106941358256),(1495,1441187619047473177),(1496,50581494669332),(1497,419240837358332786945949978333065005547524),(1498,302093036513287634983577862164),(1499,70427898882314430940627089),(1500,972865490711134353),(1501,4501442454831937880093),(1502,9445881502955711504567),(1503,36876591344214489289908265),(1504,10200784917),(1505,9482774990553374711958),(1506,9482774990553374711961),(1507,1044928033423794309),(1508,9445818439364976648352),(1509,1032535083446714748775090651156),(1510,436895897058877465),(1511,21103644591356310488466182758950109190),(1512,1157508675574431768),(1513,983017480915965247210538606598),(1514,9445881511752878268599),(1515,11806353092075854307345),(1516,3568263527607189239452275158109088103233093638),(1517,11474446835877713264673),(1518,119697676216841742720811074),(1519,25502163035),(1520,1008923975550181416),(1521,140203907670214),(1522,118761684787223),(1523,14499618276828764553282),(1524,1004402782663532690),(1525,53332018659353),(1526,105564391800889),(1527,3394597273062366019604),(1528,17181769943),(1529,436897548071272473),(1530,140753059455129),(1531,7896026188505368141878),(1532,96768365985928),(1533,127005875265686),(1534,1153061707440677054),(1535,1157530665806987328),(1536,96768365985945),(1537,123159664853081),(1538,1157548810836099116),(1539,292768064330924073),(1540,131956831748201),(1541,1008923970248548377),(1543,131953609613337),(1544,972895181216448648),(1546,8855473083358961475625),(1547,16107503653),(1548,68625776815223275488493909255620329527),(1560,6937217986825127667559378966995026),(1561,574473698178451860764287623304),(1562,77380144857964064412139657),(1563,5192928270221664150092049441595526),(1564,1153061708514181295),(1566,1157557610821238848),(1567,141302680043584),(1568,17248821312),(1569,17248010304),(1571,129672789905130238207762452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2274141,get4 s2274141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2274141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb443186710849 0x226c230845b05fe 0x3c4032815085ff 0x21fc06c8316875b) (w 0x39418e44258402 0x10ae0f788d681cb 0x2d12216c3fb146d 0x75c4d1445b820a)) (q (w 0x15e62c9826a88c3 0x22e23efc5031741 0xdf41e748118b1e 0x1a3c392852c904b) (w 0x123c59683870c86 0x23643a6870d1072 0x17f418a86ed118e 0xb5c16881bf069a))) (q (q (w 0x14a421b852c891f 0x1d343868b2d0c86 0x17f418a86ed118e 0x10de247834d037e) (w 0x10dc2fe8b0707a9 0x10de10681bf069a 0x2cb2247c5fd11e5 0x123c463870d00f6)) (q (w 0x10de21b84b5069a 0x1f1458f84e5114d 0x123e54988991102 0x123c296c40300e1) (w 0x2282247c24d024a 0x1ee44468b1f09ca 0x2a4c307848f10ea 0x12f42658ae4891f)))) (q (q (q (w 0x22444218b53163e 0x123c45587bd10f2 0x1e1c4df89690b56 0x83418a88c70e1a) (w 0x183c308863f0bfa 0x18221bc437069a 0x161c25c86210b0e 0x2c7a265c52d091f)) (q (w 0x2a4c27884e512d2 0x1664463870d0f0e 0x225443e87c1114a 0xd3430685fd086e) (w 0x190e4868318886f 0x22ac071820d16ae 0x17f425e8a0f1142 0x1604310834d0bf6))) (q (q (w 0x22d2392c60f0ce2 0x1bb426588eb16ae 0x229c0718c170632 0x17ec2fe8725115e) (w 0xd34126863f024a 0x12f435747258c1e 0x30fc45688b90f83 0x10dc307860d0e4a)) (q (w 0x23ac5ab88688e4b 0x83418c86ed0a5a 0x93409285fb0bfa 0x219443680e3069a) (w 0x1834392886b10ce 0x137221bc4370c1e 0x161c36744dd89ea 0xf661ec83348a5b))))) (q (q (q (q (w 0x17f4367c6e90629 0x87c17482708dd3 0xb2404e84a100da 0x9d419984130012) (w 0x8fc2ab80530e96 0xbfc40a87f30b12 0x2dc05e82708e4b 0x1d2e25a8a1c816f)) (q (w 0x17dc409881701c6 0x1c9432684370bf6 0x20e6092860f086e 0x10dc392863f0995) (w 0x193441c81250c1e 0x10dc30781250e4a 0x1c960338bea8997 0x206445281251166))) (q (q (w 0x20e630684370996 0x206441c84fb1171 0x20e621b860d0996 0x17ec2fb874b1085) (w 0x184441c883f01c6 0x14fc23989a48e97 0x19bc52681cd0a8a 0x1e1c54984df108e)) (q (w 0x26ec2cc87f1118e 0x16243a589f7074e 0x21144208805107e 0x17dc2fe88390f4e) (w 0x183c308860d024a 0x22b221bc2ff086e 0x132c21b860f097a 0x12f442044cb8c1a)))) (q (q (q (w 0x132c30884370c1e 0x132e102877e886f 0x22a23a5c8d50629 0xbfc0e6483997d6) (w 0x27617f809c839b 0x1de241ec2ff12b5 0xbfc47b477985fe 0x218e17f890690bf)) (q (w 0x272243bc2ff1361 0xbfc4a9487b85fe 0xb7e17f82de90fb 0x29fa445c2ff1545) (w 0xbfc3bd488f85fe 0x224e17f898a8ef7 0x298244ac2ff133d 0xbfc4aa489785fe))) (q (q (w 0x227e17f8a709137 0x5a46ac2ff1379 0xbfc4ab401785fe 0x5617f801491af) (w 0x2cf2006c2ff0019 0xbfc17148e385fe 0xc3617f830c85c7 0x55a472c2ff1609)) (q (w 0xbfc096415785fe 0x1eae17f87aa825b 0x274a356c2ff0d59 0xbfc61b48f785fe) (w 0x244e17f8948920f 0x1c02208c2ff0821 0xbfc546470185fe 0x1a9617f86a49277)))))) (q (q (q (q (q (w 0x240a170c2ff05c1 0xbfc110490385fe 0x252617f8a648443 0x90211cc2ff0471) (w 0xbfc14f424185fe 0xbfe17f8430853f 0xcaa218c9691255 0x2fa4251494d824a)) (q (w 0x84c106880292a7 0x255e309884092ab 0x256e42386151171 0x257e4238617115d) (w 0x262e42286171159 0xf3a4abc61512ad 0x22aa491c1bf1246 0x20524ccc8b30c26))) (q (q (w 0x22ba4cfc8190c26 0x19724d1c8b90c26 0x184c43549a58a36 0x255c4c549ad90ce) (w 0x229430988a092af 0x26c637788fe9317 0x22c24dec0cd06b9 0x199c45b49c98c26)) (q (w 0x272445d49d38ce6 0x10dc14588a89393 0x27de4e98bfe93bf 0x239250ec5931039) (w 0x13a452b4a5191ee 0x19c4cf4a5781c6 0x2fac50788b694bb 0x298621b88a9117a)))) (q (q (q (w 0x298433186651299 0x228430b883e94cb 0x2fb4333881c94d3 0x29941a6806714e3) (w 0x273a53cc437024a 0x281445b4a7f839a 0x22f43768a0f11d6 0x22a410680e30632)) (q (w 0x10dc2fe88b1103a 0x2a362c387948633 0x10bc2db8a6b05bd 0x146c54485eb084e) (w 0x188432c84070986 0x16042e389450cbe 0x229c52b88b494d7 0x29ac54681251806))) (q (q (w 0x27ba18cca790632 0x188421b88a917d6 0x27be18c858914f2 0x4ac208840d0fe5) (w 0x257c206c5890c42 0x4944f7823d14d6 0xc6618c858914f2 0x10dc40e8a6b1035)) (q (w 0x19c18c834d14f2 0x2ba418cc1250632 0x2ef4310441194ca 0x2fb4538881d17aa) (w 0x494208834d0b36 0x19da208c319086e 0x2adc251865100c2 0x10dc45e40618806))))) (q (q (q (q (w 0x188403083188947 0x22da328c4110b12 0x194433786631072 0x10442c484370c42) (w 0x4940338319097a 0x277c4e946518822 0x104432884370cce 0xc64208858917e2)) (q (w 0x272208c9a30633 0x19640d182c902de 0x2ddc28780531462 0x25343328411133a) (w 0x253425c8a610632 0x2662208c3191346 0x10044c5807117d6 0x19462088319024a))) (q (q (w 0x146441cc5cb0139 0x253644b865d0cb6 0x13e0278053094d 0x10442c68a6314c1) (w 0x2662328c651097a 0x27244c58beb0f2a 0x19442c98319086e 0x2fac27d88b693bf)) (q (w 0x194421b88a90946 0x128c53184108947 0x19442c989df097a 0x128e0338bec8823) (w 0xa6a27dc1250822 0x17844018b0d0102 0x168c40d85ad0b8a 0x13a438081f713fe)))) (q (q (q (w 0x2dfc1248985096a 0x197419988170a2a 0x258c0718621133a 0x204c0958bbd074a) (w 0x17dc2cd881d14e2 0xd3452e84fb0bf6 0x49421b83190822 0x7de092841100ce)) (q (w 0xa6e2e385830bd5 0x17d42f580530e35 0x276418a4319882e 0x10de25b8a868823) (w 0x2f8a25bc5c70e7d 0x171c4b144fb8806 0x119429345838cd6 0x3400b87708b37))) (q (q (w 0x5c3af45e1802a 0x7b2328c00d002a 0x5dc0bd81970162 0x5ee28c84a48163) (w 0x1dda0f6c3af0675 0x15d219dc6a500a2 0x1e32352c57b0bba 0x2a6c37447019362)) (q (w 0x1f9a38dc7e109d2 0x22b239fc7eb0c1a 0x1dde4e4860d0c1e 0x1c6a4d8c12b0ef1) (w 0x7dc3f287eb17da 0x27260ff86e88e37 0x13a44efc20d0dd1 0x205445588a10692))))))) (q (q (q (q (q (q (w 0x287c3078b8113df 0x1bbc4794a578e36 0x13a41a486390f1a 0x21bc40e88b711e7) (w 0x17dc2fe8a571152 0x2c03580f694af 0x92404e8a5d8026 0xcd425282c5034e)) (q (w 0x464253805313c2 0x1cfc3bb84c114c3 0x219a52bc1f714ae 0x129a532c86f0c1e) (w 0x4644f086210ae2 0x183c4f74a718982 0x29e65b5863893df 0x207445b88f31151))) (q (q (w 0x17dc2fe8a7113de 0x2c07b809c91e7 0xb1412481a70026 0x278419a840b081e) (w 0x46431084a700a6 0x299207bc7770982 0x1c6c07b8a7111e6 0x183c3f140f794ae)) (q (w 0x1604310440b8fd6 0x1f8c25c87e90cde 0x7dc3f5873f0c1e 0x183c24788ae881f) (w 0x183445c80f70cde 0x19bc45e80f70cde 0x15c44f9448f81ee 0x15c62c088af13c2)))) (q (q (q (w 0x15c438dca0f1171 0x22f4263860d0c1e 0x131c2478621141e 0x27207bc0f7081e) (w 0x293402984131496 0x8fc2c487f31456 0x1ddc20584c9081f 0x9ac27489c8891f)) (q (w 0x188451580670bca 0x2e4411f87eb0fca 0x7dc39f85890fc2 0x15c60fb848f097a) (w 0x28dc01f83c30bdd 0x10bc2388c010bb6 0x69c28e809d05c6 0xcd4252823b047e))) (q (q (w 0x14c2c98a2b13c2 0x15c42608119094e 0x102a247c1f7091e 0x15c60fb873f0c9a) (w 0xec216c4290859 0x25d40a885d7016e 0x104c03782c9013a 0x76402986a50666)) (q (w 0x162411f810b0fe6 0x175e2638b590eee 0x176e11d886314e9 0x175c08c812b13c2) (w 0x3dc2478571098e 0x1fac30887d281ef 0x18443078840891f 0x13a441f45719466))))) (q (q (q (q (w 0x1844402884313be 0x13a445445d78a6e 0x17dc2f7c6390bcb 0x22dc42480f911da) (w 0x21122ebc5d7103a 0x183651a860d0c22 0x137c33781d9131d 0x26ec37488470fe2)) (q (w 0x1844402883f041a 0x7dc24785f70bfa 0x22f2326c5d70a6e 0x175c32685871652) (w 0x123c2b884c10c1a 0x178c20f45d783ee 0x1884201806f156e 0x28ac2f1c5890982))) (q (q (w 0x7dc24785710982 0x193630685d70b12 0x18843268b5900c1 0x123c26085d70b12) (w 0x3dc306857103ee 0x175e0fb87e881ef 0x272326c1d502a1 0x6c415246e980d6)) (q (w 0x305c2748a78854b 0x17f445a87f3914e 0x1ac32648f38bee 0x91408a809c8c9b) (w 0x4ac44b8333066a 0x34432687ec92eb 0x205c4098a7701d2 0x13244798349102a)))) (q (q (q (w 0x1fb62eb89750bee 0x176078805d02a1 0x29aa3f6c7ed01ed 0x1fb607b87ed0cc6) (w 0x1f5c43686631301 0x161c07b81f70fda 0xc54476847c8fdb 0x1f645f687e51536)) (q (w 0x7dc2fb85fd0fba 0x4645e1862091e7 0x125430c88f30982 0x3dc31f85630fda) (w 0x1f9a30cc587063e 0x2ac2309c7e30c26 0x262c46387ed89d2 0x26641a4820d062a))) (q (q (w 0x17dc2fe899f135a 0x231c3f687e091e7 0x2fb43f28a9b062a 0x1fb60fb85f70bfa) (w 0xed444b8a5d0491 0x13044f0812b066a 0x186447987ed0232 0x3dc546861981ee)) (q (w 0x18842c689a28fdb 0x7dc3f68613098e 0x1fb607b86190cca 0x1292479ca0f0bad) (w 0x12e428789758232 0x18643f688f31317 0x7dc1e4461981ee 0xf2411e840c8793)))))) (q (q (q (q (q (w 0x162451e423d8b12 0x11d211ec23d1322 0xf41fc853b0c9a 0x1bc50b841f0886) (w 0x7dc30985930802 0x223a1e4c23d0cc6 0xf221fcc12b112e 0x8f40fb86130992)) (q (w 0x7dc11e86131322 0xf2433289908793 0x8f60fb823d0c26 0xf2604e8897155d) (w 0xf2403682e904e5 0x23ec3e8812b023e 0x1e34377831503fe 0x17f43f084e90c72))) (q (q (w 0x164c0fb80670bee 0x8f431f81f717a2 0x10342608bc4881b 0x164c5f8440d847a) (w 0x186411e840d0fdb 0x2f42f6423d81ee 0x75438e440d8bd6 0x13ec2eb461985e2)) (q (w 0x185430b87e70fc6 0x21322ebc1f70fa6 0xf0c14d471d8402 0x2c05a80bd1822) (w 0x197c12387ab013a 0x255c4af866316fe 0x91e2eb84c900a2 0x91c4ab8a4512bd)))) (q (q (q (w 0x161c2608620848f 0x17dc2fe87f2909b 0x22d23f9c40317c6 0x21343f988f38cca) (w 0x100c5f185d70a6e 0x1fce07b823d048e 0x13043f98b1312b5 0x3dc11e85d7048e)) (q (w 0x175e33188f2848f 0x1fce3e986170fc5 0x1fcc4c8866312bd 0x1624030484d83ee) (w 0x21342018be3097a 0x21342c484bd0c42 0x45c034809c80c3 0x91a426c14b02a2))) (q (q (w 0x18607b823d00c2 0x23ce3e986150fcd 0x23cc4c8866312b5 0x3dc0fb824700c2) (w 0x44c0a64061847a 0x8f628a865881ef 0x2f82123c4c90815 0x12340ff820d05e6)) (q (w 0x1cbc0a880d10636 0x1e343c3806b0dde 0x22c445084e91526 0x102c0f085fb0bfa) (w 0x1ac0a845fb83ee 0x183c4548a7701a2 0x102c0f085f70bf6 0x183c45545fb83ee))))) (q (q (q (q (w 0x17ec18645fd916e 0x102c2b8861b0256 0x19cc33385fd03ee 0x15c608c8986861b) (w 0x2b7c247c52d091d 0x199c33886730c36 0xc36030830d03ee 0xc3412384c1091d)) (q (w 0x18433386710ce6 0x2ee444f424783ee 0x129c029833507b2 0x1ddc30684c10232) (w 0x7dc33382470e7e 0x1324573424780c2 0xc3657481f70816 0x1fa2205cb6f0ab5))) (q (q (w 0x7dc18687f30b06 0xc362c3898115d2 0xcd44f98bb7113d 0x130408c86210256) (w 0x123e39f87770c1a 0x7dc310858d0fd1 0x7dc1868613097a 0x17542f383e28a5b)) (q (w 0x146c04e842f03c2 0x197408c8115058e 0x4ac19a89630666 0x16344ad4583874a) (w 0xc3424786210b06 0x14b4264852d03ee 0x1df22c1c061048e 0x11bc214800b00d6)))) (q (q (q (w 0x4542ea8249013a 0xccc133812d057a 0x2aec095833512c6 0x7945fa83a51316) (w 0x10242a1412d898e 0x4b44ab850f16ee 0x160c2638bf503ca 0x91c186848f0a5a)) (q (w 0x272030c06103ee 0x9c2096c1e1039e 0x2720fbc23f1206 0x11c454442478a32) (w 0xc3630c877884cf 0x33a123c2470cb9 0x66c0b940cf82ba 0x624064419b8342))) (q (q (w 0x6260ea887c8193 0xa92204c90d0639 0x141c52042a581b2 0x19f434086a315ee) (w 0xc74063830501d6 0x1bbc3c0891d062a 0x188c27486390f1a 0x26ec3048aa4818f)) (q (w 0x2be2247c0e90c46 0x181c208452d85a6 0x160e1a48b710b5a 0x16fa2f3c6231775) (w 0x24743c382651566 0x21fc18a86e5118e 0x70434586870ed6 0x2d341e683d5070e)))))))) (q (q (q (q (q (q (q (w 0x16fe10382d30692 0x1d7a2fdcab31751 0x204a2fec0ef01e2 0x14a2306c815086a) (w 0x82c152460f8362 0xa964e18281079a 0x1ee2072c0e50629 0x184e023804b0936)) (q (w 0x1de400780070ebd 0x186e12088af0c32 0x2e0a39fc503092d 0x804072476b870e) (w 0x6ac0db868681cb 0x80616b8af68357 0x2a023bbc2190ee5 0xf523bec4eb01d2))) (q (q (w 0xb4c1e647f385a6 0x1ba602686e891e7 0x7141be80ab0799 0xc0c4128b190302) (w 0xb5c0e248258c5e 0x70a481c3cd079e 0xafc4c240ad815a 0xafe1ad83330387)) (q (w 0x247446189b311fd 0xb4c1e687090e16 0x230c466894e91ff 0x2d6c3018a76929f) (w 0x2e344e1495781d2 0x123e279848e92b7 0x15342dd86a11695 0x17fc320856892c7)))) (q (q (q (w 0x1a40ea81468c83 0x51c0e4809c930b 0x261e03180f1130a 0x1d3a076c02901d9) (w 0x11c4447498b81de 0x9c4139832f0066 0xce08a806f05c6 0x9a416d82e90139)) (q (w 0x14941e7488f842e 0x1c0c15283ce931f 0xa9618187110dde 0x81c3f981c1018d) (w 0x13a431c878d0e22 0x9414447038c46 0x1e3e3c789c2804b 0x5340a580b310f9))) (q (q (w 0x15fc5b349998232 0x13bc4cd499f8a8e 0xf3c10083d49347 0x35a0d5cb4d0356) (w 0x35e0d580e5060e 0xa92072c61b1051 0x2fec1f841ab86fa 0x6aa100c119094e)) (q (w 0x17ec18a41ab8692 0x16fc38588c311c2 0xa9610386230692 0x1bbc37080250639) (w 0x1e344b840258002 0x70435186d9004a 0x81c16983490fe6 0x1c4437780d6804b))))) (q (q (q (q (w 0xd24513878d01af 0x17ee0c784988b7f 0x229c3f9c435115d 0x26b62648a610b1a) (w 0x1e3430d81ab0251 0x2dc43fc8a931052 0x16fc27485470afe 0x22343dc88750c46)) (q (w 0x2b8230dc435115a 0x1e3e094837d0f1e 0x1fdc41386190ef2 0x188c2df820d16e2) (w 0x22841a485470afe 0x1ed443888a51112 0x26b4515812b0c36 0x298430684c914c2))) (q (q (w 0x13244e286198992 0x4a438180e48c37 0x1fe438881ab169a 0x21d454985bf0f1a) (w 0x10d4274888d0f72 0x39630d83490c46 0xe1c1c287110049 0xa944b888ff0f1a)) (q (w 0xc3441340258692 0x16fc3fb8351004a 0x1e3c44488710f6a 0x8342c38a2b0256) (w 0x39445083490a06 0x186c26486190ac6 0x219a012c61b0c1a 0x132453080e5886a)))) (q (q (q (w 0x392152c02510ca 0x9443282a5143e 0x180c2ff874a804b 0x35e1a480d6854b) (w 0x2a4a2ffc30312b5 0x35e27980d70f1a 0x215c18686198ff6 0x20ac45a84770bfe)) (q (w 0x15fc2c185471156 0x22cc4518a61041a 0x1ef443c88910992 0x205c1a486230f7e) (w 0x71230dc02510d2 0xe1438883d50142 0x252c14b878d070e 0x188c16989710b5a))) (q (q (w 0x1bf438688248143 0x7164e186e5118e 0x284415830d10ae 0x1ef4448812502ca) (w 0x186410683490f7e 0x186c45185871456 0x1ef443c88910992 0x960128869102e)) (q (w 0xa5e08880ef0299 0x27cc4b280f107e1 0x9c230cc1191332 0x3bc30c461b85c6) (w 0x6240a746199332 0xce01984428313 0x25b2352c5b90d49 0xfbc50b474b91c2)))))) (q (q (q (q (q (w 0x10040a6896501e2 0x163c30d478f852e 0x164c0198a2a8c37 0x1864200812b0f1e) (w 0x9403784c9004a 0x109c01f83fa8067 0x2ec28e8273146e 0x21f425280910172)) (q (w 0x2e608c814f0b26 0x285c29d803d0885 0x10044c8851d8b26 0xcc01284c90172) (w 0x25e2019c02500de 0x103c019453b8b1e 0x216a012c4c9004a 0xb8c17b811510fa))) (q (q (w 0xbde0f5814e8067 0x62230cc2130639 0x163445e478f8232 0x14bc231841f11ff) (w 0x10724a5c1510352 0x233424583f311fe 0x22c423b894b0e92 0x20c24a5c8b1095e)) (q (w 0xa0442e82410d1a 0x12343a187330dde 0xd244a580d101e2 0x13a445884af08ee) (w 0x22dc14b878f0802 0x11e4285478f903a 0x1d141818b5b145e 0xb440c9868b072e)))) (q (q (q (w 0xf541e7891f05ae 0xd244a7870b0e92 0x13ae27580e90372 0x13ac2578a611161) (w 0x132418f878f1002 0x21bc45b889d0f92 0x1d1601288a9103a 0x46410080f10299)) (q (w 0x172413a4201852e 0x2af418e4297848a 0x45404e864d01a2 0x28ac14b818909d2) (w 0xd2445b87cb0b0e 0x1d1440e820d10de 0x12bc26480251152 0x22dc26482011162))) (q (q (w 0x6263a280251152 0x22dc25789c51161 0x1e3e27588008403 0x22743e4831f0312) (w 0x80440e88b710de 0x132401288a90e8a 0x1d1631485fe8313 0x20c42c185ad0549)) (q (w 0x8343a2885d061a 0x1f2c47f8a2b0a8e 0xd2426488bb0afe 0x11dc012881d10de) (w 0x298445884af0f1e 0x22a444e87c9063e 0x207426488b710de 0x2fec3a1478f804a))))) (q (q (q (q (w 0xa5c3748115021e 0x20042c380651456 0x22743e4831f09d6 0x62440e88b710de) (w 0x94454878f0402 0xfc60041898992 0x285c51584430066 0x1f2c05c8401143a)) (q (w 0x940c4840f049a 0x960c4806f0992 0x20ca05ccbe70d45 0x15720c4c38306fa) (w 0x41c112420187ee 0x2efa14bc325064e 0x33a207c62309d2 0x2b429344eb8226))) (q (q (w 0x1f7c4ee40ad8a52 0x1241914529808e 0x23a45494047808e 0x117e0d8845e8f1f) (w 0x13aa474c0e9119d 0x2a429744eb81de 0x19242dc857a8153 0xc8c19382230c06)) (q (w 0x236c20184a901f6 0x83c1004323923a 0x110c01f841c8403 0x3a42b083ce841f) (w 0x15861168abe883b 0x31a2bdc47b145d 0x1c44323820d17ae 0x18e43c0878d123a)))) (q (q (q (w 0x188c41d88370f4a 0x94288802509d2 0x1a1c21280c691ff 0x1e343888b4d0dde) (w 0x109631184e90c72 0x9043b3801b17ae 0x2d340948703103e 0x18e43c687110356)) (q (w 0x188c41d88370f4a 0x2104541850709d2 0x23fc27e80250a06 0x20fc3f885110992) (w 0x1edc00a401b804a 0x14a43dc41ab82ba 0x190454286a08a23 0x230c3a986a913fa))) (q (q (w 0x15fc2a386f30dee 0x834180822d151e 0xc8e19187088a53 0x19062c0840316c9) (w 0x122c39f846314dd 0xe0c20746a98a4e 0x93c3cc440f8036 0xc8c1e746f78706)) (q (w 0x22943c68a930a46 0xd0c1c18b49049e 0x29044bf88a109fa 0xe0c264840f0dee) (w 0x1e942df401b8036 0xc8e012883b106e 0x6a0cfc19f02c5 0x238451343238646))))))) (q (q (q (q (q (q (w 0x148e1e7870b081f 0x6e419183830686 0x364567401b8036 0x4340758a808647) (w 0x1a1c35883231016 0x14940f7879f101e 0x1dac16582b30382 0x1b445208649079e)) (q (w 0x1c44377872f16f2 0x1e343c388db123a 0xe0c29b86390f02 0x4942748623100a) (w 0x6e012801b1026 0x1bec4068a8f122d 0x21aa159ca410f32 0xacc27e8a870a52))) (q (q (w 0x9440488350a6e 0xace00d88650992 0x1cec3a6858d0d51 0x25fc3c98797119a) (w 0x219c28184af08ee 0x1324274886d0566 0x27f2159c01b10ca 0x1c0431c4529950a)) (q (w 0x14a435045bf9046 0x83418088c30ea6 0x2b62294c57f0a8e 0x1bcc3ae832917ca) (w 0xc04116857f0a52 0x14a4320886a8a53 0x16fc120886d0992 0xe34425880909d2)))) (q (q (q (w 0x14dc4dd87f50566 0x20d418088650c46 0x2bf2294c01b004a 0x9942b2886b0b02) (w 0x1c1448e88fd0e7e 0x12bc23b80ad0e8e 0x26ec29488670a06 0x218409283010a6e)) (q (w 0xacc1c983950f5a 0x13a43118025106a 0x6e00d886d10ca 0x3062056c1b90a45) (w 0x67c1b042658706 0x41c076419f86b6 0x295440640ed83de 0x301a159c8db123a))) (q (q (w 0x165421f84e50846 0x1e644df8a930c92 0x21e41278b490f1a 0x21a440b88430706) (w 0x6c01288a30c46 0xb6e16d89e48037 0x108e10c82170ecd 0x60c490862b15b5)) (q (w 0x1acc086808b0112 0x22634486830cfa 0x14ba045c0eb16e9 0x2be0e083d3015e) (w 0x224086822f1569 0x60e06c857a8113 0xfdc045890d0925 0x141c307422f81d6))))) (q (q (q (q (w 0xfdc4c1808a87a7 0xcf420e452381d6 0x233c0758088883b 0x2de436880af170a) (w 0x247438886ef0e9a 0x1e043c6878b11b6 0x60c44688751526 0xc0419e84350a22)) (q (w 0x122a044c4e90706 0x14463aa872f174e 0x16f428081c10469 0xff442287830a5e) (w 0x28dc50b8a1508c6 0x14441f983f50b26 0x1e9412682130b5a 0x2474311883b106e))) (q (q (w 0x3da11ac4e907a6 0x14ec21183d381de 0x264403786770a23 0x1e2c3a68235103e) (w 0x13a454987810f0e 0x8d6012801b17ee 0x101412582c506b5 0x17a4094898904e2)) (q (w 0xfcc2438a370ed2 0x264410985ad0abe 0x207a294c59300de 0x21142a385290a22) (w 0x264403786770bc6 0x1e1c3aa8bf7046a 0x94274801b1526 0x291c1b081288a23)))) (q (q (q (w 0x14ec13881ff080a 0x2b2c294881f05d6 0x19dc2f188450a8e 0x54c4c8806f0b26) (w 0x21040dc80e91516 0x1d3428884350fe2 0x1bbc365872f0eaa 0x2a4c3c687870f16)) (q (w 0x54e00d802509d2 0x22454982650f01 0x49419e862309d2 0x2902288c4c902a6) (w 0x1e3448e8711131e 0x13a454985658f02 0x14442bdc383067a 0x2fba0a9c4c902a6))) (q (q (w 0x208c10985ad090a 0x8641e98762890b 0x1214175853b1312 0x19dc2f1886b0a8e) (w 0x1fd44c8806f0b26 0x132418084e90c46 0x54c00d8025106a 0x1bc29d867687a7)) (q (w 0x4c40ff88231322 0xf4c0748abd17de 0x9441a830109d2 0x54c072801b02a6) (w 0x25c435f852881cb 0x178c43585471046 0x7aa1e9c4af10ce 0x24c04c814f01de)))))) (q (q (q (q (q (w 0x25841258113029a 0xbac10c821704e2 0x19dc2f183d30a76 0x219c4c8806f0b26) (w 0x6c26480e5095e 0x3960a987af004a 0x1fc40dc80e91595 0x1bc2648025046a)) (q (w 0xd8a0a9c01b0b26 0x3c4162815102da 0x1d9c125837306da 0x30044c484050846) (w 0xf4408b82cd0c36 0x13f42928a83094a 0x178c2c9806f1482 0x15b2027c4c9009e))) (q (q (w 0x9c429582230c8a 0x118c2f483fd078a 0x121c51b8a17063a 0x84c2d6855f07e6) (w 0x1d6c2c9806f1322 0x1d543c686ef0f02 0x2a4c3c5874d0f0e 0xd8a0b6c54709d2)) (q (w 0x108c1478a83136e 0x6240b6881f0a76 0x21140a9804f06ea 0x264433b85e300de) (w 0x1e343888781123a 0x1e2c3a687870e5e 0x6c26484e91526 0xcf4132404f804a)))) (q (q (q (w 0x13a45498781009e 0x222027c4c90c46 0x13c21a88410af6 0x13e0728025024a) (w 0x2fbc37a80d101ed 0x14ec0ff82170432 0x14ea044c4c1090a 0x4c418d882303fe)) (q (w 0x151c2aa808908fe 0x1bc33b85e310d6 0x9441a83011322 0x2a4c3c686ef0c46) (w 0x10d4433801b09d2 0x188c132404f809e 0x2e72044c865067a 0x2e140e08bdb147e))) (q (q (w 0x1c243c083cd079e 0x21c43da84c10112 0xcf418083831112 0x94027883f10ca) (w 0xc940768b788113 0x1bbc37d88cf062a 0x224450897f0f32 0x494180833d015a)) (q (w 0x20fc1c188710f6a 0x13e0278865004a 0x844044c2030cf9 0x23ec4768970815b) (w 0x1b442b3864881cb 0xe0c46d891d11fa 0x1bec36840ed8602 0x1dfc2a781ef0c16))))) (q (q (q (q (w 0xa406c84e509e2 0xb2c46789bf1526 0x258c07686e50f02 0xcf431183010706) (w 0xb2c26589be81db 0x1b943c089690116 0x11e423d88ab0566 0x1ef443c889108ee)) (q (w 0xcf418086230706 0x54e24a8b5281ef 0x1b4432482230d49 0x5b61c188db123a) (w 0x27340ff82cd1801 0x5b437287090596 0x22cc2c486db02a6 0xcf426480f701da))) (q (q (w 0xe0c3de88791122 0x210c43488a30c46 0x6e00d804f004a 0x1f6c05582a70855) (w 0x13e19e83cd079e 0x296a055c95d0595 0x30c02740f785a2 0x1142027c029101a)) (q (w 0x2f620a9c8fb0b5a 0x18f455985af0b0a 0x93a0c4cb8509d2 0xcf45c28bd70e3a) (w 0x3de16b80f683d7 0x1bc2318a3b02a1 0x132407b881d146e 0x26bc37683f30e9a)))) (q (q (q (w 0x34434482050596 0x28bc2a9872317b2 0x18f430086270b56 0x22143e489690c72) (w 0x13a41178183113a 0x8d619e8b850602 0x1a1c0e0884f07a9 0x814027868106fe)) (q (w 0x1bbc3a682cb119e 0x1e043c6878b11b6 0x22143e48b85046a 0x13a41178183113a) (w 0x18f2027c33d0602 0x238409782cb0ab2 0x2124027870b1186 0x22dc274886f004a))) (q (q (w 0xbda027c01b1152 0x13ac08980930132 0x9c42f187430496 0x30040378219042e) (w 0xb3407b858d103a 0x20c42d58bd9117a 0x217431286270312 0x1f244b686390c7a)) (q (w 0x2e14274889d110a 0x22dc424886f067a 0x28ac42a82e28307 0x207450e8c0100de) (w 0x7fc06880d903d6 0x1e3437782cb119e 0x227444287c90306 0x2124437833d0f96))))))))) (q (q (q (q (q (q (q (q (w 0x12bc45884ad004a 0x6c45488b7009e 0x189431384ca809f 0x18e431e80eb01b2) (w 0x230c470899b0596 0x1f2419e804f0e16 0x94424889d110a 0x22a445b84e910de)) (q (w 0x118c51b401b8036 0x21c44f487d8804b 0x192a027c3eb07ce 0x2f2a0c1c62d0a02) (w 0x8fc13541899186 0xfd424941c18b12 0x85e46082d883d7 0x8be2cc8a190e69))) (q (q (w 0x82e063820b0849 0x2c8a11ac34b17d5 0x230c4cd831709ca 0x1594057820a8497) (w 0x1f743e78bed169a 0x1e34388879b0fb2 0x2904283878b0e9a 0x13a45498781123a)) (q (w 0x1b8c05682d8849f 0xaac06386a30d1e 0x15941e68323015e 0x141c127824d00ce) (w 0x1f643ee8a410c92 0x1e0448e86230f36 0x1e1c397878d0e22 0x13a4549878b0e9a)))) (q (q (q (w 0x2fb45eb820a815b 0x1e6c3ec87dd0f9e 0x13a4549878d0e22 0x17c48480c6815f) (w 0x274171876d013e 0xeac19a8aaf023a 0x1f8c3cd87d90fba 0x4a2063c721086a)) (q (w 0x19c09580c706fa 0xe143e980af0b1e 0x2b41ba8383070e 0x2b600d87e50fd2) (w 0x139438940af846a 0x1a8c21f8595018f 0x27ec4df8a93035a 0x1e1c3248baf169a))) (q (q (w 0x1b94463891d0e1a 0x1aaa105c6230696 0x1e3a127c77905e2 0x1fec575828f89e6) (w 0x82c1068734854f 0xd2c3de88791122 0x16542728b4085ef 0xaac0dd81ad087e)) (q (w 0x2ebc1e689bf1526 0x247438687870c92 0x188c1a586e5118e 0xaac10987348557) (w 0x85412543238696 0x266c32484f10b76 0x188c384870b123a 0x26fc2d1824e8497))))) (q (q (q (q (w 0x85c2de879311c2 0x2ebc1e681bb035a 0xbac0e088b30496 0x7fc42183231056) (w 0x2cfc39a88cf0252 0xa9c17b88170556 0x21e444880e30696 0x188c45a87bf0f7a)) (q (w 0xe1c4b48b408383 0x13944df843f070a 0x93e46387871526 0x25ec0538b270269) (w 0x1bb446c824f0376 0xdd4071834b0e6a 0x1782127c3831086 0xda4550844f0d9a))) (q (q (w 0xaae4cd86b8854f 0x1fec57584f3026a 0xd2c29d8055054e 0xa9e19a80fb01c6) (w 0x205c15382131055 0x4a412781ff041a 0xdd41c1837d1086 0x2b405788b50382)) (q (w 0x21fc0698adc815b 0x1c7c10282150efe 0x165421f871f17a6 0x238432489bf1526) (w 0x1c2c280891d1186 0x1ed4596821d0e12 0x2be311888910e2 0x1a543a384cd0275)))) (q (q (q (w 0x140c24c873d0e0a 0x222c5578c031142 0xc5457b8609013e 0x222443887b517a6) (w 0xdd43f088a3037e 0x222a0e0c383107e 0xda404f80b102b2 0x22243da8827042e)) (q (w 0x87655986d28163 0xda401b80cb01e9 0x138c10e88270162 0x1fdc2d184df09da) (w 0x289c4df8a93059a 0x231c386878710a2 0xeac19a80fb0382 0x21c43da807b1026))) (q (q (w 0xe141c383751112 0xe0c41f837d0252 0x1f844518a73015e 0x113c3668784806f) (w 0x4d2058caa106d2 0x1fdc06d8a270d7a 0x3ec29d80550162 0x84c41340b1866a)) (q (w 0x7fc03d88130162 0x20fc09488a7006e 0x2bc1ba838306fa 0x1f844518a73037e) (w 0x166a01bc01b015a 0x1ee3458ad30e52 0x1d240de80a90dcd 0x38c25a84e90312)))))) (q (q (q (q (q (w 0x12d42518bf28153 0xdc3eb886910ca 0x1a9c40240378036 0x126c35b8138815b) (w 0x2c648a89b2815f 0x247422e8b0f0c91 0x6ec35140f591b6 0x18fc1e080368383)) (q (w 0x151c2bf8af0849f 0xbde1e084a2854f 0xc8e1a48a0f1035 0x24e21b6c4e50c71) (w 0x45437443738b22 0x1314431814b02a2 0xc8e191824e878b 0x131c08c85db066d))) (q (q (w 0xf415c83c487a3 0x83c2218c0104de 0x131c2c9806f142e 0xf609583d10802) (w 0xf1619182f7049e 0x2f1c14f80bd0859 0x5443298271149e 0x7644c0806f04ea)) (q (w 0x131c5ac810b0b12 0xf1413ac12b047e 0xbdc127863f0782 0x1a40a842f78646) (w 0xf460338322878b 0x93c5ac833d108d 0xbde1e8832305ee 0x272191c3fb0831)))) (q (q (q (w 0xf462c882e30c62 0xb8c1e8823b04d5 0x2094094426b8b22 0x231c12086fd0e1a) (w 0x3bc18e80190dca 0x1f143f480d101e2 0x621e9c7ff1132 0x1d1409480650482)) (q (w 0x22ba1f3c54708ee 0x54408883e70232 0x20bc0ec83d30296 0x131c06b85830ffe) (w 0x1f1444c8881182e 0xbdc12785210fd2 0x206c45c86231812 0xa3e0d9828e87cf))) (q (q (w 0x27ec31c84e51471 0x16942d58385070e 0x2764105870d0f0e 0x302460b831d118e) (w 0x220444c87c505ee 0xf9e1f380e30c46 0x206a1f5c6bd026d 0x61c48143e787ce)) (q (w 0x30520c3cb4d079e 0x6aa1f3c81b07ce 0x1cd2202c4f509ee 0x1bbc4fd85991642) (w 0x18e44cd878d0e16 0x5da211c0e30c46 0x5e2212c15d080a 0x17400c4179839a))))) (q (q (q (q (w 0x90c08a8111013a 0x4ac1998335048a 0x1761ba8383108e 0x247438881871481) (w 0x620c3c7810f1a 0x5dc0be815d0106 0x71409483690472 0x305c050882f07a6)) (q (w 0x1ffc44c87c51036 0x1740c3863909be 0x131c06b87ff03b2 0xbdc12785210fd2) (w 0x22643e2881b0c46 0x27ec218405d9102 0x1cd4463870d0f0e 0x22643e2881b182e))) (q (q (w 0x13c427280a19102 0x206c1c283870846 0x35e44088990f8a 0x35c1058c170e69) (w 0x1f1444c888100ba 0x1761f382f71036 0x93a06bc1ad1661 0x17602e8177941e)) (q (w 0x6cc06e83eb1215 0x61e1ab817282fb 0x16620e2c2b30dc9 0x6b40e0420b8602) (w 0x233c2418a928383 0x22bc13286e50f02 0x1f1417b80ed08ee 0x131c31188811132)))) (q (q (q (w 0x5b2076c24f0fd2 0x1bbc396416d84ca 0x1924250879903fe 0xdd4164809d0b72) (w 0x8fc19984130aea 0x211a11cc5890256 0x93c2b180ed007a 0x1dfa01ec05d0fd2)) (q (w 0x25a406c820509ca 0xb2c04589bf1526 0x5b43728781119e 0x22e413a88470602) (w 0xf043f484c7007a 0x17417b824f0c7e 0x188c44088990f8a 0x22bc258817c807b))) (q (q (w 0x222c3bc8aaf0ffe 0x8544178bb3013e 0x166439a83050426 0x22e44088990f8a) (w 0x13943bc809f179d 0x25a43ff882f0b56 0x242c4b889bf1526 0x8ec04588c70f0e)) (q (w 0xcd4199812901f6 0xdd41be8385070e 0x188c44088990f8a 0x168c4c6408b8256) (w 0xb3406b82a10b7a 0xf341e7887706d2 0x8541258681105e 0xc1418381ff0426))))))) (q (q (q (q (q (q (w 0x2cfc2cc87350252 0x188c44088990f8a 0xa3c3ff812b01c6 0x3b617b805d0116) (w 0x25a40e085ab018d 0x16f41e789bf1526 0x231c48e870d0f0e 0xbdc04580ed0dca)) (q (w 0x220444c87c500ba 0x714457408b8c46 0xbdc1c1845b119e 0x22c45c40c781c6) (w 0x130c06388470472 0x93c311803d01c6 0x4ea01ec17700ba 0x6dc1ea405b80b6))) (q (q (w 0x22e183831680bb 0x181424840c781b2 0x4ee03087da81db 0x2d3a0b6c0611019) (w 0x19c45e4417783c2 0x6ae1b481aa82fb 0x1012056cb5f0159 0x1844b541c186d2)) (q (w 0x8e6030876e838b 0x223a121c61708b5 0xd2447942458022 0x93e2bf85608497) (w 0x1092132c007130d 0x1844d0427586d2 0xace030892c851f 0x168217bc2411325)))) (q (q (q (w 0x4ac14f43578692 0xdf61f6854a853f 0x14f21c1c33111c5 0x1842ff438580c2) (w 0xf4e0308bb4870f 0x1ea14bc617052d 0x12bc3be407b9672 0x93e30a824e87cf)) (q (w 0xe121f5c3490a59 0x1843a24385867a 0x876167821c87db 0x27f2202c4c11331) (w 0x1afc31c442391f2 0x10962bf85470aba 0x6a215ca0f114d 0x1982216c4c700c2))) (q (q (w 0x96a218c0f911f2 0xfc1f7443f814a 0x17616b805c87df 0x11462c882e31311) (w 0x17d222dc5ad11dd 0x18401b44638b66 0x3d630880f488ff 0x1f603e818714cd)) (q (w 0x116a042c08502f1 0x16a439141798426 0x116e27181878b5e 0xda242c20d1385) (w 0x2a5201bc0610c7e 0x2c63ef89670162 0x124e51380db1551 0x5a201bc3c1006d))))) (q (q (q (q (w 0x83439640a38146 0x2c628180b082d3 0x2c2250c2410251 0x10aa058c1050966) (w 0xde01b8061007a 0x1a1c3c686ef045d 0x6b40dd82cf043a 0x26e201ecbaf079a)) (q (w 0xc9419382330462 0x3c003876c845f 0x10ae074831c8463 0x1a0443f82030629) (w 0x3ac108831c898b 0x2e3414040eb898a 0x29c10b44cb8606 0x13ae2398872899b))) (q (q (w 0xdb205fc06d017d 0x10ec342436d8c4e 0x18f40978b370c4a 0x23841b688cd0c72) (w 0x27d435d89fa825f 0x1446332899c8a0f 0x24ac27885ab0c79 0x2672292c36d12d2)) (q (w 0x14a64158829180a 0x7d62fc81f50651 0x18f2295c5d70cb5 0x24ba296c4f10b5e) (w 0xb8c05f44db89b6 0x196c2898838817f 0x223229ec6690cba 0x1d622a5c455092e)))) (q (q (q (w 0x15fc4cf820904ba 0x1b9438287748413 0x22bc46784fd04bb 0x144433280e3171e) (w 0x4941d38375108e 0x279a2a7ca0f0782 0x41448742e385c6 0x38c10584b10aa7)) (q (w 0x6140c78b8a8ab3 0xc2c0fa86a08ac3 0x27c29240d581aa 0x172c4558519013a) (w 0x1e1c32e865b159a 0x231c2eb88db0e0a 0x1efc43c87bd0dca 0x8d4180820b1122))) (q (q (w 0x4941e083a70656 0x153c1ba837f0702 0xc2e11a884283eb 0xc2a1d3c4ad0d5d) (w 0x2bca0fac54f03ea 0x5d20eec1dd09ee 0xcd403f80cd15da 0x188419885350a7a)) (q (w 0x1974289899d0b1e 0x494038407f8cd2 0x267432d85c70802 0x13cc3fc41758cd2) (w 0x12b4298853900fe 0x19440ba858f0c42 0x19744ce8bfd024a 0x5d6334865b0b8a)))))) (q (q (q (q (q (w 0x1bbc47088cb0fdd 0x1cf439b807f0b66 0x3ec091864f002a 0xcc429982e3066a) (w 0x2ff4030858f0c42 0x197428984fd133a 0x1c4334865b0b8a 0x12c429c84df09e6)) (q (w 0x196c2e3840102ea 0xdd40928669133a 0x1e5203fc34b03ea 0xcc44e741758b26) (w 0xa8c154897b0352 0x5d426180a1182e 0x14e426f84e509e2 0x13f423b84b10ac2))) (q (q (w 0x1994288865d115e 0x1840fa837500fe 0xd7a03fc0e30696 0x64c2b040a1830a) (w 0x184c35b843c830b 0x265a151c4b1092a 0x152a1afc887019a 0x127c310443d88ae)) (q (w 0x1b7439a45318b1e 0x14ce1a582070bb2 0xbc623582f108c5 0x1cd437588d1133d) (w 0x16341788529040e 0x14542f08531102e 0x171432e894d1166 0xcac29585d70b8e)))) (q (q (q (w 0xd2c1ba8037024a 0x7d411a88ab0f7e 0x6ec5d2446380fe 0xdc1f58533035a) (w 0x267c29443eb81c6 0x205c2f0858d05e2 0x253429888b30a2a 0x175c2e385c50cba)) (q (w 0xdc092832b0a56 0x8d445587bf0696 0x1fec1b48a5288d7 0x33449f888706ba) (w 0x494390899701f6 0x1b7c0138284819b 0x1a7c37686eb11d6 0x81c1f581870e6a))) (q (q (w 0x13cc27280e30a0e 0x146a013c34b0a72 0x1de41b480910d9a 0xaa415780271056) (w 0x141c27983970ff6 0x224418f80370a72 0x6143de88790f7e 0x205c32e806101c6)) (q (w 0xd2c42b865b019a 0x118c24a84770962 0x1fc11a837503ea 0x8a013c2350bae) (w 0x15341878b410376 0x171c32788b301fe 0x175c32e865b09fa 0x13942788943116a))))) (q (q (q (q (w 0x1bb4517870511d6 0x2cfc18184cb0dca 0x614013862906f2 0x8d407188910f7a) (w 0x11dc25880610696 0x8e03f837508c6 0x8d445b8a0f1179 0x8e01b8023004f)) (q (w 0x175203fc4790919 0x28ba0c2c59f0586 0xdb410e41f58606 0x404285421d8a5a) (w 0x1d3419387411262 0x1c2c38788db025e 0x180c2fb86270e12 0x6fc27488e7079e))) (q (q (w 0x2842097c023006e 0x6fc47383cf0c06 0x87410b42c38046 0xf3c1e681ad0376) (w 0xebc19942178046 0x114c22b8922843b 0x4be25a8023025e 0x4ba187c2431089)) (q (w 0x18a4265412f8586 0xfae036841a8587 0x118e18083031065 0x12364238243115d) (w 0x2eba0f5c4e703d5 0x90c45544cb837e 0x139e23889e68487 0x211206ec0dd1491)))) (q (q (q (w 0x22b2097c8b3025e 0x90c421430f861e 0x141e1d781288487 0x1e1c09d8233042d) (w 0x1b9446388db0e1a 0x82c43c88910f7a 0xc2c09782350862 0x17c42f0412f8046)) (q (w 0x20ac2c6847105e2 0x8c1e6803d059a 0x1ef444888790cc6 0x11aa01ec4f109ca) (w 0x230c3a98b3f0a0e 0xe9c29c42178e16 0x1efc4a68217007a 0x198c24a812f046a))) (q (q (w 0x163c5f8403d8a2a 0x234c0b442338cc6 0x38c119881715ea 0xf627d803c8467) (w 0x11e423d86fd0d8d 0xc0c16185ab0dca 0x6cc0d68629167e 0x2ebc09485470466)) (q (w 0x2244459806101c6 0x8d410b83af10f2 0x13ec24a8023025e 0xf6331803d0cba) (w 0x4be25289950955 0x5ba01eca0f0079 0x1964164809d086e 0x12e451881a300a6)))))))) (q (q (q (q (q (q (w 0x143c2888b770cca 0x49401e832b007a 0x27444a8c38807b 0x85e07d8a3082df) (w 0x1004092817500e1 0x16045064071807a 0xd2038c66900e2 0x2c0c2b44035972a)) (q (w 0x8ce382875b0932 0x205c2bf81690dca 0x151c1618129019a 0x13f42dc85c71166) (w 0x38c030865d0cb6 0x198c01182431816 0x8d401e88ab08ee 0x29644a240cd80e2))) (q (q (w 0xdf42c688b301fe 0x151c27284f10e0a 0xb0c0fa86e50a46 0xebc0948b3f0606) (w 0x22443de8477019a 0x1c460582431156 0x38c030803d0046 0x8c2464071846a)) (q (w 0x206a011c071007a 0x33607186e502d2 0x16e445c85470465 0x18432e865b09fa) (w 0x1ff20b4c4b108ee 0x13cc26187c314fe 0xb0c0fa854709be 0x5a41da83af0252)))) (q (q (q (w 0x19940ba8c09019a 0xf445784b108ee 0x2e1a0b4c06101c6 0x12c423b866500c2) (w 0x1c5c1f4849a8467 0x3fe1be871f01fe 0x148c2a484e509e2 0xc0c16181f51622)) (q (w 0x8cc1d781290c52 0x5d40668705087a 0x12c415181690ac6 0xf401188af08ee) (w 0xcac03880e300c2 0x8e1a5812500e2 0x8e0118037004d 0x93a013c58d0be9))) (q (q (w 0x864020403d8b72 0x1454252404180be 0x6ac1d8808480e3 0x2160ae81c116f6) (w 0x21cc2a085130139 0x9f42da844709ee 0xb6c0e682990542 0x1f2066c2190106)) (q (w 0x1f604e81cd05d2 0x201a0adc51702b5 0x23740b64169842a 0x154c46741ab879e) (w 0x1e120e6c8a10383 0x172c2e2893703ba 0x196c5fe8513114e 0x7760118375171e))))) (q (q (q (q (w 0x228428784b7025d 0x7740d580fb020a 0x175c4518023114e 0x776011883f0046) (w 0x13141e682cf01ad 0x8445d940d78e12 0x7cc13b41f59412 0x1e1c19482871566)) (q (w 0x1bac46388db0dbe 0x16b410988fb0dca 0x1a8c18081050db2 0x22243da88a114d2) (w 0xdd41bf83c70a22 0x6ee0dd81ad0046 0x34c06f88c301ad 0xb0414786f311b6))) (q (q (w 0x137c0a940d7820a 0xc0406b88a11666 0x8c44487b510e2 0x7d206bc1bb0352) (w 0x228a0ddca090406 0x209c1a8802301ae 0x35e011883f0046 0x18ec45084df1665)) (q (w 0x231c46d878712ce 0x8c2d688fb0dca 0x209c314830906ee 0x20fc01188a30046) (w 0x6a401180d70252 0x23b40dd40d783ba 0xe041bf82d51532 0x232427689248377)))) (q (q (q (w 0x1a245ee8627030e 0x80c10880d30d02 0x238450488cf1566 0x6fc428870b1186) (w 0x1ed443881bb03bb 0x7d20ddc0231112 0x40410182d5059e 0x21c40b68a0903ba)) (q (w 0x1c2c46180231112 0xf3c38488db008e 0x35c023c1bb037e 0x6ee011882681af) (w 0x35e01180d7104d 0x13120eec023107d 0x7d638f831701a6 0x13b427186030c4a))) (q (q (w 0x24944e880211186 0x13b40fa40218e16 0x2acc31b863d0c06 0x35c0ee41f58c4e) (w 0x37c069808881af 0x60414089c30d46 0xb3c37e87110dde 0x27443c0878d05aa)) (q (w 0x22618186290c6e 0x12cc3c6869500b5 0x16c0fa863680b7 0x80c08186790d2e) (w 0xc5c18a80df01a6 0x14142fd839680b7 0x1e343828711175e 0x180c30486370f02)))))) (q (q (q (q (w 0x40e25981bf00c2 0x14141cb86010bf5 0x1c343c38baf0c6e 0x16c37288c70e0a) (w 0x18416a82cf0206 0x214202dc4b3037e 0x12cc0df805b0042 0x1c7c3138bdc8043)) (q (w 0xebc29888a080b7 0x228c04481290042 0xc7c31f866302ea 0x8c43887b51112) (w 0x8401188a68043 0x8c40985ad01ae 0x3ec14740898376 0x2284287812f171e))) (q (q (w 0xdcc45140d79146 0x281c09b8055095a 0x35c24a81050802 0x23640d980230ac6) (w 0x40e06d88cf0dda 0x35c45184b71141 0x196c2e388a481af 0x40c06b896706ea)) (q (w 0x1b9446d83010046 0x20fc45380db119e 0x35e01185d70fee 0x35c0118047107d) (w 0x228a023c1bb0112 0x11c409408982ea 0x23b414040478046 0x8445340d792da)))) (q (q (w 0x11c40988270b5a 0x134c24c40218046 0x1334511404789aa 0xdec1bc830312fa) (w 0x134406f877e8207 0x18dc0f88597018a 0xd5414089c312da 0x1bf446188e106a6)) (w 0x18a41e787090e16 0xc58606 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2251510887994791519974630409420804),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(13,1144037463540572278),(16,9408614132465665376281),(17,5704785945),(18,107763482173521),(19,1153054011597390000),(23,128450877253388956818538501),(24,972865490711134341),(25,596752387682118043507553796230),(26,77380144830929271166206089),(27,1040449),(30,1612420065150820393),(32,59243748495756043683463301),(35,103367511418528140332589078),(39,186927177990211),(44,1188963496839159812),(45,119697676144779199605473346),(46,11806208971938969395217),(48,119),(51,11342643257),(56,1148538315999994006),(57,8892199941622394495030),(59,25942680003083386629978382538154258800297690316804),(61,3925104035998024075338981739037107888714809350),(62,2509093841803673842805686148230605094289309830),(63,12544200351321898524692),(66,5172571587842248366267507108110470),(67,3813518905222927766863770389971076),(68,140199074725972),(69,169328548937747),(70,13540261456164526620678),(77,8560081978854747472005),(78,95668115996806),(80,84628054283738580041015316),(81,85837127614242209835155473),(84,3579051187056721207313),(85,3837364157482826915876),(86,864791187838910489),(87,19607898005299889564447825843500253192),(88,314472436869225418940884639769),(91,1044950023857815697),(92,2150175606465101724090232255676422),(95,596749969313893412943820849286),(98,1582191376817348194010202846208006),(99,169330495389715),(100,3501383072076922303766703468608220092350824471),(102,2854842513307583000579580941361267492846092421),(103,842259452048605331),(106,2556496667995714520074068419601224868048546672584956100612),(107,50581494759444),(110,1531271707766267929),(114,69822746869805),(117,983017481616946025611732860934),(118,12544231877068844466196),(121,1044930232648343685),(122,8377209640306520406750568399700023),(123,5152044032257279179542126351687710),(124,20669980713),(127,2096542207671042762154054722555790904323497767449862914052),(129,981338967635082154679494920097304971495768070),(133,127005875314844),(134,10256777031044749778962),(135,972864941223780499),(143,140200014897321),(144,819742003801809042),(145,963857191877664914),(148,1523770),(149,1499271),(150,869290396399902854),(151,126458737123478),(152,169328146489364),(157,1396149973103861798),(162,208914457845852),(169,50581293383725),(170,234970917046957106232311787439121556788302328103043078),(171,869290396399935622),(173,1148538865956675741),(179,208914457829453),(180,1787965338432978950),(182,1396149973103861782),(183,77380661380284184190386310),(186,17114603689),(187,7121204404911619604625),(188,69825968488493),(189,1148536666664984726),(190,1085473625686220960),(192,792376530320781444725915140127),(193,14093884494344469831742),(194,131957436235947),(195,15053034105989635784749),(196,126033911292098154231791636),(197,25502163021),(202,103366643687583),(205,8228094621026117386380),(206,65893578467996486855745682),(207,8043627195683057139858),(213,2398355983549155508246),(215,693275741697817797491660365832),(224,26599578017222485155717140),(225,126455314186407),(226,3136194211403266203670),(227,1947304459941199242945950717706246),(230,529864936281479515699723575316),(245,12544222867670566543380),(246,1148520721598955670),(251,574474000815766656490729963654),(252,584378427639960483573290868876),(256,13134550208724221632517),(260,3800281507154599682086),(261,1387155418232840217),(263,1044953874094661768),(267,123709958053911),(269,11544101029),(270,140200283398310),(272,77380661164111953040482438),(274,1582191373794258791636246970105860),(279,3456776136164825906999493341162072378068566020),(280,89070643503128),(284,292766415063269396),(286,1153061708313092311),(288,102815948365981),(290,6383334649110935617672),(291,77380661263192244219936902),(292,1035923583082487970),(293,1441187619047579689),(295,1612349146650828841),(302,11400511223751936237593),(304,8620657979698414938801814790144041),(305,1153061708312830135),(306,6420228132309881241733),(307,9445881516150924640401),(309,8892154895179552374918),(314,68008977214817165452148883),(319,128654404575399),(320,169328750559252),(324,6085460710890110692861538700902412),(325,92915242803225),(327,279253966913716244),(328,1144042962843959422),(331,3456733936997246824981584219912791172441047044),(333,9445881516151260635344),(334,32644576180786993582964768),(335,842273746974982288),(337,35666521794937142445768711),(338,554002134774251556),(339,1603340847884378153),(341,154487558176788),(345,26598655675502555197259796),(351,8486358061202238005416),(352,11437373172956122243097),(357,169329153204260),(365,56826413392396192471875724),(367,1085464828586475654),(368,77378373754336013704208518),(369,77380144848943667796492422),(376,9445818460806594273425),(377,1044941227764777105),(379,628940037776913478527738871934),(383,9445602263283052814470),(390,72844680538318825250300038),(391,69521130654015938212904985),(392,1153061705091571871),(393,945856316234936836294412550262),(396,5192893616968946801228202122682526),(401,7969930300728494063748),(406,11437553315291882373142),(408,12752183431),(412,855784545655709849),(413,869297544702009501),(418,756688304644497463),(423,7121289991997915218074),(427,486445388967403561),(428,594266228782083530729640501284),(431,9408803350728748122264),(438,25502113877),(449,64986884103286065603125408),(450,292768064330842144),(451,4501446951832549523492),(453,93696104717478324525588505),(459,2555776747748960717202868393869318),(462,169328750469140),(467,17181843545),(469,102816619552937),(470,972865490979594373),(477,886437308456641222540566257762),(478,767580859511283963824234233881),(479,1144019321196298385),(481,15906414724),(482,7969754636150751002769),(484,9408807852128748044422),(488,8892114362782906040454),(489,36875853474462537366257684),(492,1157531219388539030),(499,1531277205459083293),(500,21878325319),(501,8560226107788530884753),(502,441397847418929188),(503,887299847174111366),(504,109412279795844),(508,1148518521636069520),(509,13691822212),(511,21878194247),(512,15436792007),(514,118209782161556),(516,187470490927124),(517,549498535147225124),(518,9445818464107210014865),(519,229256698011677),(520,486445938119163940),(521,12282282143),(526,3136239260594954567709),(529,170977749442580),(530,4501469475328848371748),(533,1387155418232684573),(534,139652540924057),(536,56629010030633),(538,69825498636373),(540,12544182333624451440660),(543,732877429989491827102703689745),(545,1044953874094424196),(551,72845344643623477736407197),(552,8892091841485831471238),(557,123314455427800540882944045),(558,11437553315291949621286),(559,123616244075262640916799494),(560,58337681405925716353327257),(561,12483739699),(562,184723389906960),(570,1080987069898653840),(574,14611532741313085161538),(575,139653010686079),(578,169328750559273),(580,486445388363350057),(583,572005536892387357),(585,4685909874674822783001),(587,103367511432038939215175750),(591,9445881502955711479991),(592,95118695833658),(593,12886147129),(596,1040453574210543766),(613,1441205211435089945),(614,193133457167108237248782475270),(620,8154447273364171366557),(621,122606016749714),(622,1013431976647418013),(624,12544222869320035377172),(627,9445818463003671339153),(629,596755107506921725645905035397),(644,14462814860124271362078),(648,140202833797310),(653,1008928926708973726),(654,636366469492720088510224343176),(655,1144036915530088606),(658,940860122408545158158174257158),(662,208912914161709),(664,77380661380299579500978345),(667,105565331456057),(669,1085462629294833800),(682,4501537032623404761138),(683,963870936913961112),(684,3210116305583805300761),(693,463909248217456660),(696,968380035307593881),(697,193132549882357630730099539972),(700,96768366002340),(718,1144045712898310318),(736,1648386740300103726),(737,1085496718383702182),(743,1153061708111528111),(745,169328482033705),(746,1080995317913796782),(747,17249067104),(748,11068532868722635128873),(750,128107467563177),(752,1053965472738410592),(754,139646433239133),(755,4685909895569033396253),(759,1711507504834232417),(766,7895936133009253769302),(774,963862687757639720),(780,169328549142548),(781,8892091843135098912902),(782,10920940896236622626824),(801,1535758262614654996),(803,14093884496544902397999),(806,972863841443676305),(807,103367511432038939215175702),(809,77682044239927205229420713),(815,1153061708514517151),(816,1396172513494884393),(829,32039854998555396720312336),(830,14499438098204019703812),(831,1825580282690812405835944039596036),(835,14610172612439680614406),(837,15089787958356128956422),(838,1387139474575925268),(839,14351918195407746891782),(840,3481897),(841,115457101795695840645857311),(845,3252489),(846,3219725),(849,14462598659850004201478),(853,71333523232275341860118673),(854,9408708775685926494342),(855,17181843672),(858,3350807),(863,3121509),(864,27204003916433218269806615),(865,14955539120814976124221545636138467334),(866,1044931881915941017),(867,28683330126454147512456834814838538996538088325138),(868,3514653),(870,986392784616775837),(871,572007733969436708),(874,257508454977724304683071471636),(875,3547433),(876,3219755),(879,3481901),(880,3547437),(884,95668116070537),(887,3547445),(888,19607897928538539447156311339269521416),(890,1157514174475042880),(893,3547447),(894,3383611),(895,3416379),(898,3383639),(899,756693807639068712),(904,3547457),(905,14499618272979467206722),(909,15436882022),(911,14610298737421724516418),(913,15053020595190753755202),(914,761191906419580953),(919,3449173),(920,3984911099471197782084),(922,1387155418232684569),(924,240188780772717486579109855257),(925,3514711),(929,1144003375592931454),(933,27985150011),(934,3514721),(935,1035916984536039526),(938,3449189),(939,196271013724252),(941,3383655),(943,963859390498111574),(945,864780198695960640),(946,9445602264933528371373),(948,436895897058910228),(950,729666712316706840),(952,1008895386771816544),(953,89070240825428),(954,12617996332616766644249),(955,6383334648561112596564),(957,77077913200373681049804934),(962,128657491853396),(968,8043699253277296517204),(980,9445602263833278390425),(981,77380661380308374654402694),(992,17181843671),(998,9445602263834016800944),(1002,140753663361193),(1014,17181630633),(1017,1080981566836711509),(1032,128108541059174),(1040,108203214755541699262816303),(1054,869299743993495686),(1062,534855083154316699033710788742),(1064,11806353092075854364697),(1066,972864940955304072),(1069,7969817686545936883848),(1071,633902376256351075013665988742),(1085,1085473624947933318),(1086,100616119697552),(1087,1787965339372404740),(1089,8892123365033620152460),(1091,1148520721598988442),(1097,1148524020670529670),(1098,1148522920890466438),(1099,1148522920622030982),(1101,105015240040582),(1103,869299743725060230),(1119,8892371075659052949640),(1121,3416373),(1122,25502253115),(1123,3449141),(1124,2150158270771006118228631549427716),(1126,3416405),(1127,169328549224468),(1128,3481957),(1130,58337570702943275355152518),(1131,869292046472691846),(1132,3514649),(1133,3383607),(1135,4058770141604397555753),(1136,3416445),(1138,77378373745326065938858118),(1140,1387155418232840221),(1141,3514709),(1142,3121461),(1144,4501491993326381367316),(1146,8892375571561427706001),(1147,77378373722802569438535814),(1148,2548021),(1149,169328549183533),(1150,15237560108916392214578),(1152,855787295844065437),(1154,118210252169363),(1155,633902376256382601310300774534),(1160,391859900516605960),(1161,77378373745326065670398086),(1164,13171524772660922433586),(1165,100065961246871),(1166,3383679),(1171,1144036915731415198),(1172,855787295844196525),(1173,2150158270771006118235229424582662),(1177,2576168112700718175857000131002448),(1178,141295700672596),(1179,95668115996756),(1181,869295345074593936),(1182,97318120980524),(1184,1711434935858536477),(1185,12544177830023884120084),(1187,8560081978304991658116),(1188,869292046204256390),(1191,15384998937023700467732),(1192,8560158545546373832840),(1193,65289927250954462520598674),(1194,11544100901),(1195,436896998315458589),(1196,869295345141883030),(1198,1391669466039353380),(1199,131955758121079),(1200,70125667260751747770007684),(1202,100616656674966),(1203,93694961032856553415655449),(1204,3113067),(1206,25502122043),(1207,25502367789),(1209,127008090284182),(1210,999917878961954969),(1211,140200014766230),(1213,2398328957552069705748),(1215,1720444883154165822),(1216,17181769881),(1218,6235706646178032681105),(1220,1044931881915932808),(1221,69519212080070323577323622),(1224,17181253785),(1226,15436816583),(1227,140200283398294),(1228,972895729294188692),(1229,229254348865556),(1231,195719982325801),(1233,1878054374685777940),(1234,77380661303740036713791646),(1235,25502122035),(1236,11437553315291949621270),(1237,436895897662816276),(1239,553999933335076900),(1240,842273747243344016),(1242,11585127269531094761514),(1245,549485887541887005),(1246,7896062250843532099735),(1248,860223266647048233),(1249,169328750559268),(1251,9408924951217557659824),(1253,1008906378532036633),(1257,141300197212256),(1258,89464310932993562019962916),(1259,25502253155),(1260,169881795100708),(1261,17247764544),(1265,1387141124581597225),(1267,9445818463005818880169),(1269,118210252169369),(1270,140203907358895),(1272,765076263939606970228950638612),(1273,972895730301067417),(1275,141295700672576),(1276,127006345191593),(1278,169328482000916),(1279,36876222409345661026320404),(1280,36876222431862007949197337),(1281,1387139475246972948),(1282,1531277205459083289),(1285,12544339963460102823956),(1287,1974497),(1289,140200014782623),(1291,108864805871769),(1293,486445940535091236),(1295,127008022913177),(1296,11437512781245968597014),(1297,26598434292055672545771528),(1298,633898146455031147736273125552),(1299,208915732897821),(1300,238056749957140),(1302,104465886879903),(1303,27808540860944495961063444),(1307,114362364010649),(1313,132507124949158),(1314,140203907670182),(1315,169328750395412),(1317,132502493905041),(1320,77378373745326065938833542),(1327,7969961814378463568008),(1329,140203907678424),(1331,56523776100114064710279313),(1332,117659958960212),(1334,7121294495598011400220),(1338,972870438983245974),(1341,104465886994601),(1342,7969961814378463568020),(1345,999917878961709203),(1346,13134550201577261793301),(1348,9445881516150924902576),(1353,25502408796),(1355,77077913394053208803385520),(1356,517245316191466733386673431436997582520326),(1358,1153061708514549950),(1360,1058450378587480221),(1363,108312365539474),(1366,1153061707172241598),(1367,118210252169375),(1369,25502244909),(1372,130857454854359),(1374,1391662868298637332),(1376,9408924951217222058144),(1378,14563328084),(1379,8855234388183685071007),(1382,56830785000684657929700614416927965209),(1384,693275741697817789794676277265),(1386,314473646274691918979631038534),(1387,93700274384203823356239922),(1393,77380661164105355836391558),(1399,84630378686081857726087176),(1402,195720318345257),(1405,2941237),(1407,841868748213791599531883995161),(1408,1878060424415871012),(1412,414377898922024985),(1413,963859941059395735),(1417,17114734808),(1419,12544213862120780636180),(1420,11806208973589243617321),(1421,1531272257522393108),(1422,11806353092076257083421),(1426,118479416146543790589607942),(1429,131957100593356),(1431,886463599936530901493638414374),(1433,1148541614803312800),(1434,254443782487278882599412736104065745586019662980874256),(1437,140200686051478),(1441,436896998315450393),(1443,93695551328668561455898665),(1448,1153061708514549982),(1450,36876222431862008754413588),(1451,12544222866021097349140),(1454,12544200349122673451028),(1456,8265010643660253265948),(1457,17248559230),(1458,8560329690579020873890),(1460,20737392699),(1462,66499000599488434212601996),(1465,77380144655278988483362973),(1467,140202833797318),(1469,855787295844049043),(1470,131956831232041),(1472,141301606170688),(1474,11806353092075854422047),(1476,65893578467996486855803026),(1479,140754602934335),(1481,3579060210200169750553),(1483,292182262422707962826025648148),(1484,9445602263832808628369),(1485,29319587364912053570895901),(1487,17181843609),(1489,633902075796053851399440351440),(1493,2576170576490284032236265043787782),(1494,9445818464106941358256),(1495,1441187619047473177),(1496,50581494669332),(1502,9445881502955711504567),(1504,10200784917),(1510,436895897058877465),(1515,11806353092075854307345),(1516,3568263527607189239452275158109088103233093638),(1519,25502163035),(1521,140203907670214),(1525,53332018659353),(1530,140753059455129),(1532,96768365985928),(1534,1153061707440677054),(1536,96768365985945),(1539,292768064330924073),(1540,131956831748201),(1543,131953609613337),(1547,16107503653),(1560,6937217986825127667559378966995026),(1561,574473698178451860764287623304),(1562,77380144857964064412139657),(1566,1157557610821238848),(1568,17248821312),(1569,17248010304),(1571,129672789905130238207762452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2274141 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c5c78217051d 0x20fc31f88a3126a 0x14642e589368377 0x229c331865d0cb6) (w 0x2ebc1ba8a99013e 0x22240dd81bf10a2 0x1e1c38688710f6a 0x8c41f88cf118e)) (q (w 0xf5426681348377 0x23643da88890506 0xdfc463870d0dda 0x228408282c10702) (w 0x8c46786e511b6 0xba427580cc826b 0x86404182db126e 0x9045bd8773000e))) (q (q (w 0x6a40d987f706d2 0x2e3c28981350046 0xdd431f88a3126a 0x233c37288db0582) (w 0x228408282390252 0x8c409883f0376 0x12cc0e640cd8042 0x6ec45080cd037e)) (q (w 0x221a066c023107e 0x1754550827d02c6 0x2abc32d811d0a2a 0x265c32e89f90a62) (w 0x229a08ec3af0756 0x3141ba81358a62 0x1ed4444811d0252 0x228c0df802110e2)))) (q (q (q (w 0x476011881302ea 0x4740b1c663114d 0x40c062411d8046 0x265c1b489bc8207) (w 0x22440941b3875e 0x13bc15541bb8046 0x6cc07d87f7026e 0x12cc0818129132e)) (q (w 0x47445081bb037e 0x841418125019a 0x8c43887b51112 0x1f40428776819b) (w 0x14c26e83b10766 0x9045bb850f0a22 0xbc4006408586d2 0x1dcc2e285cb126e))) (q (q (w 0x2dec32d85150a32 0xda41208375171e 0x24dc556815a8207 0xa6402f8791112a) (w 0x20c227826d05b6 0x33c3b980070432 0x6ac1c280fb0446 0x9042c782eb0206)) (q (w 0x112c3c8410386d2 0xba4355804114ce 0x1fdc08188a68083 0x8c09280d11782) (w 0x20c10c80408207 0x1040bd89368083 0x86404182db00e2 0x9041b48b7b0ee6))))) (q (q (q (q (w 0x4840cb817280e3 0x240449b411d9236 0x474038861f01e6 0x1dcc10c808305b6) (w 0x1c61b4824116f6 0x7fc02f858904d9 0x8bc1658773114a 0xba446d88c3019e)) (q (w 0x1c2c07d8223013e 0x6ac1c289370e12 0xdd41d883b30996 0x214451810300e2) (w 0x18443888890482 0x2f043fb830101be 0x8c09280d1107e 0x17c0df88a280bf))) (q (q (w 0x3445e087f7010a 0x1d2a02fc023024a 0xc9c59986f309be 0x6a40df81271146) (w 0x17c0948377018a 0x222401080610602 0x33440988710f6a 0x24da02fc023107e)) (q (w 0xb6c5fe85130082 0x2dec3b982190106 0x2db2038c24106d2 0x66c28d4085955a) (w 0x1dcc0418071010a 0x9041ba8b8f16f6 0x1c432e408386d2 0x41404181aa80e3)))) (q (q (q (w 0x8c0b180231142 0x1c10c807c8107 0x9d41d883b30ee6 0x6fc451893500e2) (w 0x9041b480830352 0x312038c63f0046 0x11c33f407d86ee 0x7c403e81ad0266)) (q (w 0x1cec165835306aa 0x1bcc37c88c30dfe 0x4a431483770582 0x34c18087f700e2) (w 0x29a40828bc101be 0x49441f805f1142 0x21c43da88890042 0x33406880231026))) (q (q (w 0x2dec0208772808f 0xda409586cd0792 0xebc1d581b30482 0x58c01181348083) (w 0x228c0df80c506ea 0x21c43da888902ea 0x228a02fc0231026 0x1c3416c817510a2)) (q (w 0x1b8c1028315118e 0x27c351868f0cfa 0x47c19a811b126e 0x1ed444480210506) (w 0x1c6011881310e2 0x1f6079858f114d 0x1f4188811f126d 0xc0c01080710ee6)))))) (q (q (q (q (q (w 0x8c409805f0aae 0x58c1bd8379024a 0x22202fc0230252 0x17c038c0c5037e) (w 0x4a443887b51112 0x204c01087f70082 0x1c202fc1250046 0x4a443887b51112)) (q (w 0x17c1ba87f70082 0x204c5e080df01a6 0x8c06881250042 0x1702010c0cd008e) (w 0x6a020c459011a 0x5b2023c1e3025a 0xddc5a3405f8322 0x1f611b824480e3))) (q (q (w 0x16da041c3011375 0x1922042c427085e 0x2261c783530562 0xdc45480230fd5) (w 0x3162048b5c811b 0x33644381c303d9 0xd3a067c1b907a9 0x37e1b4815704f2)) (q (w 0x192a079c30311f5 0x40e1c88355031a 0x87a08dc39b1251 0x476137827105d6) (w 0x310a090c4710be5 0x11fa093c9db086a 0x21b462186631882 0x4d60da85e68267)))) (q (q (q (w 0x35209bc6bf133d 0x1bec4668b5701c2 0x6f439e87370d46 0x1ce43ba83950726) (w 0x140c23b80b1020a 0x35627486110c46 0xef2070c47f10dd 0x56e32e8375075e)) (q (w 0x1bbc0ad82811095 0x4cc395873311b6 0x19740d0835c82b7 0xd8a0b1c89502de) (w 0x18820b6c35d051a 0x23ac50241738266 0x21a40bac7350dda 0x12f443287d710ce))) (q (q (w 0x8340b984c90986 0x6362348ba282f7 0x5ee436858d02f5 0x21b42c684bd02e5) (w 0x84c49e827282e7 0x128c0bd419183fe 0x2024436858d1302 0x3ec4cb883482f7)) (q (w 0xa0432787751096 0x56c38286ef09fa 0x38c502872b0e66 0x2194434806101c2) (w 0x283c4c087d700ce 0x5ec2c78621095a 0x3860b9886710da 0x3820adc5c704c5))))) (q (q (q (q (w 0x4644cb40e18266 0xa94303840a8267 0x118c18a41738822 0x30c0f7800482f7) (w 0x26a422e89b50c92 0x160448029071a 0x1ff44bf840f0f25 0x1d5a044c8ad1166)) (q (w 0x21ec1f140c38b5a 0x188419a8141022a 0x2e7a0a0c3310ce2 0x6b6453819b8ce2) (w 0xf941ee81e11079 0x30e061899e8367 0x184181862f11f9 0x15242a380fe8377))) (q (q (w 0x14b41b6871e81ff 0x34c04541bd9566 0x18e422d86368117 0x1324037885481a7) (w 0x70e0338020837f 0x2c4a0e6c4e902a5 0x199c32e41dd8992 0x4444c283f883db)) (q (w 0x12f457f87e683df 0xb941ee41f18992 0x80e5cf87e683eb 0x22ec01181dd0fcd) (w 0x21aa108c8a5006e 0x262a0a0c2110282 0x227c197817704ca 0x25444c482710282)))) (q (q (q (w 0x21ac17a87c300de 0x51a0a0c8110422 0x2743a781150076 0x51e3e1812d1276) (w 0xe61498039043d 0xf6c01c8883028d 0x9cc4c48951025a 0x21ac17a806f0b22)) (q (w 0x2220a3c7c30422 0x292c197814f097e 0xe8445d804700d2 0x51c1ba83a5113e) (w 0x148403087c30282 0x5f2044c21110d6 0x164417980bf0072 0x1b41d1845108e2))) (q (q (w 0x84443587c3113e 0x17cc2ce84e68073 0xcbc01c83d9017f 0x227c1d08a4b08e2) (w 0x84443582f50f86 0x164405f40398b22 0x19c405fc4710126 0x506108886b05ea)) (q (w 0x20b4181806701c9 0x1f0c17f88f710b2 0x51e108886b0112 0x14840a38a2d03d1) (w 0x22431f81410072 0x21ac33883e28283 0x84461e41478422 0xe40a3814102ef))))))) (q (q (q (q (q (q (w 0x84443582f50c7e 0x21429889a48073 0x9ac0f484e7052a 0xe943358a130f86) (w 0x22ec17a8ac1138e 0x84443580890072 0x22ec33589070a42 0x21ac17a87c30072)) (q (w 0x224c12340398422 0x2cc619861a8113 0x22920a0c0930122 0x19c25e88ad0ab2) (w 0x21140d489910fce 0xc3c45241478c42 0xdd431087e7097a 0xe4408814707c6))) (q (q (w 0x5dc108886b05ea 0x186a01cc1771322 0x27416282c9186a 0x5f41ee81410332) (w 0x50617a858f0c42 0x23ac31081f11149 0x36c18e86ed0b1a 0xe440c820d0a42)) (q (w 0xd3410141478406 0xe440c814702ef 0x15f44c041478ffa 0x66617c883c82fb) (w 0xd9c17c81db07c9 0x20f40ab83de83e3 0x51c1b387c303e2 0xd9c0fa821110d6)))) (q (q (q (w 0x1f0c0a381f1107a 0xf920a3c21110d6 0x7d20ccc3df0332 0x6640ed8157107a) (w 0x5dc40c419986ce 0x2da418a41778072 0x206410684e902ee 0x51c42c83030072)) (q (w 0x8444358671114a 0xbb441e40399172 0x297a0a3c3e507be 0x2e44b64177897e) (w 0xb6a05cc37b06f2 0x1a41fc41f18432 0x80e274896c83eb 0x29f2108cabd119d))) (q (q (w 0x276418d42178982 0x4440ce42199436 0x5dc4ac812c833b 0x22ca117c06f0232) (w 0x1e9a01cc0390e36 0x139403f412b8256 0x1342c6841e80ff 0x163c08e423380a6)) (q (w 0x1440268011000e 0x13240118230823b 0x1d8c23482330ee6 0x8ce0088007001e) (w 0xb3417782090f45 0x11a411885f5068e 0x198c008858d173e 0x14c5f18039045a))))) (q (q (q (q (w 0x8cc08e87a10256 0x10a42c6818c8413 0x1f2c01b86f50ac6 0x3c00880070412) (w 0x1f0c2c08576831b 0x1460298051031a 0x1f1a0c6cb930ee1 0x132420c405180a2)) (q (w 0x111c2258053009a 0x1e82104c79d00a2 0x164c3b987bb1726 0x82420c841b097a) (w 0x44003800f0ee2 0x112c0958053009a 0x1062104c051088e 0x112c029804d0986))) (q (q (w 0x1461048051088e 0xe2104c5810071 0x158c2004231917e 0x8d62e380388467) (w 0xe211cc5770071 0x158c2ea42438aea 0x91e2b18248848b 0xe2124c5870071)) (q (w 0x8fc01c42658b16 0x9b62e68038847f 0xe2137c5d10071 0x172401c42758ade) (w 0x9f6201803884ef 0xe2146c9730071 0x2a2401c428f948a 0xa5656b80388527)))) (q (q (q (w 0xe214cca970071 0x197c01c42a196ca 0xaae2e18038854b 0xe2158cab90071) (w 0x158c4ca42c38f56 0x42e0858038859f 0xe216ac6530071 0xc4c01c42d9943e)) (q (w 0xb96521803885b7 0x2df2178c5631811 0x12a401c430b8ac6 0x7de0fb8038861f) (w 0xe2188cbe30071 0x99c01c429b8536 0xafe2b182be84cf 0x4ba07ac0f50071))) (q (q (w 0x158c066412f8ac6 0xe60ad8038819b 0x2fa0adc5630309 0x158c0a040bf8ac6) (w 0x3c50780188283 0x11d20c2c011000e 0x13431084190b1a 0x614028808f00a6)) (q (w 0x1c1c0c2818c8627 0x25c04a89370256 0x44003800f011e 0xfec25e8312831b) (w 0x6343af800700a2 0x6360038011001e 0x1c26483fb0625 0x1c0c6876d00a2)))))) (q (q (q (q (q (w 0xc8a0c6c011001e 0x1db433184c908ea 0x3c01b80230e86 0x14c0268011000e) (w 0x25449b818500a2 0xc8a189c08f012e 0x11d4029804d000e 0x1360288185011e)) (q (w 0x1d7c3b6834701a9 0x1d0c02684bd0992 0xc4c3b186670ce2 0x4ac3d887b30086) (w 0x1c00781850ee2 0x25c04a89370022 0x3c383818d011e 0x1f1a003c0070022))) (q (q (w 0x27fa003c007023a 0x311a007c6030c12 0x3c18d86ed118e 0x129a008c4f301d2) (w 0x11c41f5404392a6 0x8c3b9404d8b22 0x1fc4039884680a3 0x310c3e64053906a)) (q (w 0x23e003809c80e7 0x217a04ac0071079 0x1c43d4097800e 0x35600382de813b) (w 0x224a08ec0070ef5 0x1c44a412b800e 0x6360038896830b 0x227a16fc0071135)))) (q (q (q (w 0x1c46a4313800e 0xcae00389608647 0x2392197c00711ad 0x1c0ab4331800e) (w 0xb0e00382c282af 0x241a1a3c0070d59 0x1c489434b800e 0xd460038ae2869f)) (q (w 0x882170c00705c1 0x1c4a44221800e 0xbfe00382fe86c7 0x21320fbc00703ed) (w 0x1c0964373800e 0xc36003830c825b 0xca1bcc0070c35 0x1c1354033800e))) (q (q (w 0xdee00383d084d7 0x5ba171c00705c5 0x1c0d9416f800e 0xdf600383ee8367) (w 0x58a06fc00701bd 0x1c0234163800e 0x2260038088808f 0x6620a0c0070281)) (q (w 0x1c5284199800e 0x51e0038146870b 0xf6a003c007045d 0x65604a808f032a) (w 0x4c13d8241033d 0x6cc0e7832e833f 0x15c34541b3828e 0x1a4438c88210c3a))))) (q (q (q (q (w 0x1b9437583ff0eb6 0x15ac36a81050202 0x18407181c51406 0x8b42a3833f0602) (w 0x23f45d5804080af 0x2a1405385950876 0x275430e8af50aba 0x1f14440869111a2)) (q (w 0xc2c2a38c171132 0xc040308329031e 0x93c15a822d067e 0x206c46d86610eb6) (w 0xaa405385728083 0x19840c789d50c3a 0xcfc18080610652 0x10437540a7845a))) (q (q (w 0x10640d80f90dca 0x1a444688201014d 0x280c37286eb11b6 0x305c44c87c50082) (w 0x206c1858547067e 0x22643e2830b00ae 0x276a020cc171036 0x205a080c02317d6)) (q (w 0x1f9439a834d00ce 0x272c1808acc831f 0x22ac23b8c311086 0x18431084ad097a) (w 0x8c43489d3116e 0xf5c19c8362845f 0xad6095865c8553 0x16403a869d0d31)))) (q (q (q (w 0xc2e1fb80a680eb 0x8c419b805515dd 0x6341dc4231847e 0x10340d381850576) (w 0xce632d86590bda 0x70a1c7c2350cb1 0xdc45b81c3849a 0xdc45b4391824a)) (q (w 0x2e7c1c9c9db0bae 0x285a1d0c8b5072b 0x8d432d43a38466 0xb0414a88aa8757) (w 0x178214ac3010fca 0x8f42e785cb175a 0xe4c4c8423d8b96 0x112422284208583))) (q (q (w 0xe9e1c983a6876b 0x3fa1dcc3930d5d 0x250c21c81bb07ee 0x23ac42b822f00fe) (w 0x1bb40cc88db0e0a 0x11dc43487fb0dca 0x38c0118011031e 0x16b425e88a31156)) (q (w 0x18444888790f7a 0xee42c683930426 0x20ac45a87e5074e 0x1bc0fb407f8742) (w 0x3441ce40ff84ca 0x7de04e82c2831f 0x1b120f0c1e10789 0x1bc29d422f8b22)))))))) (q (q (q (q (q (q (q (w 0x1f940ee801a84cb 0xb0e03083c10722 0x24a21c8c111132d 0x6fc326808f030a) (w 0x22d20dfc3690992 0x247400242c38586 0x1b3c3c088db0dfa 0x18a4030896d01ae)) (q (w 0xb142bc40058606 0xe4c17383e502ae 0xb0c434807f06d6 0x22d40a082e4858b) (w 0x88c1f281570592 0x270c37288db064a 0xdd403082c503fe 0xd3c421830905ce))) (q (q (w 0x21a403f836b0726 0xdac1c982e10586 0x50603f82c310d2 0x5740b581f10ee1) (w 0x9041b5815701be 0xe4c1f240df80fe 0xdac0a0885701be 0x1fc161886905ce)) (q (w 0x50604188a281bf 0x5020aec39307b9 0xf741cf88b70c46 0xd9417388430726) (w 0x1fec161886900fe 0xe640ae414181be 0x21a403f836505ce 0x228a0a0c1410586)))) (q (q (q (w 0x215c31483031376 0x37e06f87fb0282 0x3002044c9ed0111 0x19c06f414183fe) (w 0xe941f140df8582 0x66c45a415d8cce 0xd341a487e510d2 0x4040b5c0df102e)) (q (w 0x23ac06e88aa8203 0xc7431086ed097a 0x5ac06f8817041a 0x1f9408088a301d2) (w 0x10a080c8a3072a 0x4e13e82a10026 0x2cba021c58d0201 0x55a080c2270e2a))) (q (q (w 0x4145b988ab047a 0x11741948375116e 0xa0437288db0cc2 0xe4c03f82ef02d6) (w 0x37c40b822d00c2 0x66442b41f18602 0x38c2c6884303e2 0x2d843fd8393070a)) (q (w 0x228c3f2802310d2 0x7c603f82830086 0x38c1ba84230529 0xe4c19883e11086) (w 0xbbc0b580df102e 0x1f94011886916c2 0x1fc14180431146 0xac445540df83e2))))) (q (q (q (q (w 0x55c42182770ab2 0x82406f83850352 0x21a45b081f10726 0x1fc14187e50046) (w 0x10c3fd88a302d6 0xc2c0554043872a 0x236c10685470afe 0x3e437586910dca)) (q (w 0x10e02188b480ff 0x1a4a055c3650365 0xe3407a40a18142 0x8342bf817281bf) (w 0x227401b886081eb 0x22620b5c6650ce6 0x188c49941b3941e 0x12f43108667113a))) (q (q (w 0x13a40718b97111a 0x11542298061096a 0x7c6444845708b2 0x7c4113c58d1131) (w 0x6ce3ee81b30086 0x6cc43080231111 0x89c53141b38fba 0x7c644c81b30992)) (q (w 0x226211ec6671301 0x7c400d89810ce2 0x89c0d980610a42 0x3e457d824e8037) (w 0x10c0b58bf483e3 0x6e0d982270036 0x26020b5c4c30085 0x4a0d9c6670492)))) (q (q (q (w 0x8e2009c249097a 0x27b40ab422784fa 0x77c021411d823a 0xa0625c804283bf) (w 0x10a14ac66d0085 0x131c02142a18ce6 0xb0633780428563 0x10a161c6750085)) (q (w 0x119c02141d983b2 0xb2627b8042858b 0x10a170c50f0085 0x144c02142e58a1a) (w 0xc9623680428617 0x10a1c9c46f0085 0x12ec021439588e6 0x7960f280428743))) (q (q (w 0x10a1d3c4f50085 0x74402141d383a6 0x79e0f3804283a3 0x10a0f1c1e30085) (w 0x14fc02143b98a8a 0xf162a08042877b 0x146a021c5430085 0x148427c43c78a42)) (q (w 0x7a629081e88793 0x82a023c093008d 0xd24242420b8682 0x70e09281c2879f) (w 0x23a21e8c3410ab1 0x185c05843d7867a 0x6ae19e81aa8163 0x40a0e0c3410381)))))) (q (q (q (q (q (w 0x15fc02b41038c5e 0xe4c0f3804280af 0x1f44011882287b3 0xfbe1c9841887d7) (w 0xc4a1ffc099158d 0x6c1cb440183ce 0x100e00d8686872f 0x1c8a204c01b0d45)) (q (w 0x6c389440b8036 0x104600d8b34881f 0x2c9220cc01b1255 0x6c0e344218036) (w 0x1de00d8076838f 0x322211c01b0d8d 0x6c54c40c98036 0x10f600d8bd8886f))) (q (q (w 0x552112c01b0449 0x6c23e41558036 0x111e00d845e888b 0x149214bc01b052d) (w 0x6c46444498036 0x61e00d8186889f 0x6f2228c01b0cf5 0x6c05c41bd8036)) (q (w 0x34e00d80d28173 0x29a02bc01b00ad 0x6c03f40a78036 0x6e00d805a80ff) (w 0x24441c480a5038d 0xe2c4f8896707a2 0xc0c18b86e511b6 0xc4c4f5405b80c2)))) (q (q (q (w 0x4640f2814f00d6 0xf740f38094814b 0x1b3a0e3c365028e 0x46c0ca438989de) (w 0x164c17982e706ca 0x35c409882710a6 0x124c0ff820d0426 0x46e2778bc10fc2)) (q (w 0x23443c389d70abd 0x65616586eb118e 0xbce2d985b10f09 0xe9e0ef83a70789) (w 0xf46033834d1025 0x11560d684538fc2 0x214a22bc62911e1 0x1f8406d8457038e))) (q (q (w 0x115417782c30562 0xf1426f80430b46 0x11341e242c38586 0x4ac3c285df03ce) (w 0x19ac0f68b510cb2 0x17cc32b83e2878b 0x27404781e7072a 0x19ac04283c50616)) (q (w 0x9a226c9ed0506 0x2740478027872a 0x9a1cac66b0616 0xe540f6812b05f2) (w 0xb0c3fb40278cd6 0x177c04281e7074e 0x7b432c83c50256 0xb0e4f680270cd6))))) (q (q (q (q (w 0xbcc413858d0899 0x27b401382c305ca 0x231c3c3896e804f 0x66c3f0834d13c6) (w 0x214c1b588270c52 0x13b40aa42c3823a 0x3f4156815589c6 0xc9c09d83530c76)) (q (w 0x236c37e87870716 0x19c4e186e5118e 0x20fc1ba81ad0fc2 0xd2c2d6821307c6) (w 0x27b41a88157013e 0xc0c161881305ea 0xdac42988270c52 0x1ed44388165023a))) (q (q (w 0x47603080270ce2 0x3f415684ef02a9 0xc9c09d83530c76 0x236c37e87870716) (w 0x5ec31486e5118e 0xe94429883f08c6 0x1ed44388375073e 0x245c4415580c2)) (q (w 0xde44a3808504fe 0x2cc2e2837105c6 0xf8c32d811d0176 0x16b4109815507ba) (w 0x27c2c680270506 0x27b433883510122 0x27e092806705ea 0x214c17185a308ad)))) (q (q (q (w 0xf741f183650176 0x47604882f50ce2 0x103414c8657025d 0xacc2d188a101f6) (w 0x214c41f84570382 0x4741ba839f074a 0x1fdc27780db036a 0x19c04f8827012e)) (q (w 0x27b41a88027024a 0x19c431084ad05ea 0x6b43f040278b1a 0x163411e4027804e) (w 0x27e5858246812f 0xcd45de8333034a 0x196c2dc81f1107e 0x188432e89ed0756))) (q (q (w 0x9c409858d0ce2 0x16340904097812e 0x4ac17c8671023b 0x7c411a4121812e) (w 0xe9441f81210b72 0x9e0138813012e 0x20fc04bc36b0709 0x5e40588121904e)) (q (w 0x12f408d88a10fee 0x19c42c6862102d6 0x151c3f080271152 0x4be3f0834d0afe) (w 0x46c11d81570fed 0x20fc189833307c6 0x19c17a80271152 0x19c42c7862102d6))))))) (q (q (q (q (q (q (w 0x5ac25e88a10162 0x163c0338621017e 0x19c4097881305ea 0x2c63f080271152) (w 0x9cc14081ff0925 0x288c0e080551142 0x214c1b387f71782 0x12b43f08301071a)) (q (w 0x2cc0c8849280ab 0x55c04787f703ce 0xcd40cb83330476 0x18840d48055107e) (w 0xbd42c783dd07c6 0x9c45486710782 0x22a202ac3750fc2 0x8343f080270926))) (q (q (w 0x2ce05880551026 0x16340b583250631 0x209c17783e303a6 0x15744cf85a307e6) (w 0xc7437588d115ea 0xdd43388bc10166 0x154409857f041a 0x1222059c5470162)) (q (w 0xc0c04b88270b5a 0x2cc3fb819910a6 0x2c402a88130ce2 0x4143e088a08167) (w 0x1a3437288db0652 0x46e116830100c2 0x46c41382ef0ec9 0x214c0cc87f71782)))) (q (q (q (w 0x204c059883f071a 0x9c454867100aa 0xf4405883750fc2 0x2b1202ac19b0fc2) (w 0x13243f081350a06 0x39409040b1895a 0x2ce181862301be 0xc5404581690889)) (q (w 0x114c05986e50f02 0x188c3da88710fc2 0x1fdc0cc88530606 0x15410486210162) (w 0x6b433880271152 0x154104862102d6 0x79c04740278ce2 0xbac4f3405583a6))) (q (q (w 0x2c60b586208117 0x61c0b340b38b26 0x1c447c89c281bf 0x3c4077874280e3) (w 0x31e06380ea8237 0xae016802b0639 0x5dc08c804710f9 0x11e15080b2805b)) (q (w 0x18f2075c3251449 0x18451041218b5a 0x4d61098172825f 0x282a0aac34d17d5) (w 0x38c50086030c86 0x8020b3c4b509d2 0x39e07383f701da 0x4d2076c2a1038d))))) (q (q (q (q (w 0xac431041358b5a 0x3ec097416993ee 0x89c187812f8446 0x5e61c9808e82e7) (w 0x31e47080c70379 0x5ee0f181d1011d 0x61e154806f04d1 0x1bc600885b06c5)) (q (w 0x13240c3823b025a 0xac40a7412d9322 0x8cc107418780de 0x1bc00385930992) (w 0x2002003c12d01fe 0x26a07fc7f9086a 0xdc458409b80c6 0x7ba096c00710ce))) (q (q (w 0x2dc51b41918bfa 0x4b41fc83a3047e 0x6460c8812c816f 0x2de05b85dd142d) (w 0x4b40fa853b115d 0x6b605b837d1052 0x7e20dec00907f5 0x10a4225808106de)) (q (w 0xfe408f82e9037a 0x20a40d683910322 0x20605b812d000e 0x240408283043d) (w 0x47e13588ae8103 0x4b408889770102 0x2041be811e8103 0x4b41fc8091016e)))) (q (q (q (w 0x104c1bc88ae8103 0x4b4040823703ea 0x129432a89908103 0x241403784bf005a) (w 0x2de04080610232 0xec4f582df1801 0x1d8c0318177080a 0x4644b28007016e)) (q (w 0x27ac04040638102 0x1a40f1814e816f 0x1a443e818680d3 0x1a604081190742) (w 0x47e040811914e9 0x26640a1803b17f1 0x2dc08f82df0102 0xfcc4d588a88077))) (q (q (w 0x300451b865503fe 0x1a403180371322 0x2ec06880b705be 0x2a0c08f899910fa) (w 0xec08c896507e2 0x130404089f30102 0xfc1bd403b8102 0x103c284403f809a)) (q (w 0x1a621c8b1700c7 0x4a2040c42f0489 0xdc41140b7948e 0x2ee33186711062) (w 0x1f4426486af105d 0x4b61d281ec823f 0x47c05dc0bb105d 0x4941f58826823f)))))) (q (q (q (q (q (w 0xa840584143823e 0x50e417858d0286 0x188425e81751051 0x20bc0a189550b1a) (w 0x47c1a6824d104e 0x5d4392880282eb 0x50c08f8125104e 0x1ba40bb40bb8176)) (q (w 0x50e0ef83e4823f 0xa600f802904bd 0x5e20bac381064d 0x1541de83b90616) (w 0xac40f2815082ef 0x61e01388a682f3 0x8d42f6809d0671 0x11e42274191854a))) (q (q (w 0xd1c11041ad88f6 0xa840a141bd8cce 0x68c15d808e8287 0x68e1ef83e5077e) (w 0xad20e0c6710d5d 0xaec32d41c787b2 0x920e8c5cb0be6 0x12bc245852f07e6)) (q (w 0xd9405d402588ee 0x27b415281f683a7 0x2041e341e38cc6 0x79e0d28b3a8103) (w 0x26d20f6c4e90c69 0xc4a0f7c309071a 0xcd459d802d00d6 0x32c553402d8232)))) (q (q (q (w 0x1ba40a783ef02f2 0x1ae15881e5011e 0x53c02184150c41 0x843e741198562) (w 0xf8c53d815683eb 0xa34097823882af 0x4be25e827d0492 0x13243f180231141)) (q (w 0x74220807483ef 0x2e203ac285050e 0x1b7c3c382891566 0x7418e86eb118e) (w 0x1140018001003e 0x189c06f843c8003 0x402c400381a6 0x81c1e684090db2))) (q (q (w 0x6c402284030d36 0x2f5c169885107aa 0x1b7c03a40018692 0x21c4227401d840e) (w 0x269c27184ed09d2 0xc5400f8307060a 0x1e243758ab30d1a 0x33c10382af003a)) (q (w 0xd244288bd7079a 0x6000804505a6 0x174c12d8049072d 0x1bbc4f182070002) (w 0x6c45eb83cd0dae 0x6169871107aa 0x229a001cab30005 0x1c343c38bd70892))))) (q (q (q (q (w 0xb2c60388c70702 0x94412a82290092 0x310c2eb888104a6 0x12c4057401d8c7e) (w 0x197200fc10501c6 0xed41dc40459382 0xc2c59586e9058a 0x125c257817b05ca)) (q (w 0x1b94382804509fa 0x6cc26480e10596 0x257c00e801f0fd2 0xff4136826f115e) (w 0x8e41218227114e 0x15f4111831f051e 0x95c129825104aa 0xb940e3401d845a))) (q (q (w 0x2da44e1401f852a 0x26a427680c8808b 0x188c1c6896d118a 0x1b9437e88db0602) (w 0xe2203ac8c70f0e 0x138c03a40af8602 0x2b52002c9c3000a 0x16e43f1850308ee)) (q (w 0x9c1fe827d02d6 0x19c44c082390486 0x1fac25686230afa 0x8b42be86711302) (w 0x2b5203ac01d0446 0x11dc3118503095e 0x19c403a86208173 0x189421e40758afa)))) (q (q (q (w 0xf2431c84330c4e 0x46c17b84d909be 0x4a400180bb0482 0xddc0d484471002) (w 0xf341ea80cf06ea 0xe01b88850582 0x1245eb8b850891 0xfdc24840c98452)) (q (w 0x20040db80e9052e 0x5fc19082c90796 0x147c26f849d0522 0x10c1dc84fd09ae) (w 0x11dc064832502f6 0x22a41fe82271162 0xc12182770472 0x1c14475870d0f0e))) (q (q (w 0x1b9437688c711b6 0x10b403083010596 0x38401b88850fd6 0x88c02482ab00ea) (w 0x94412a857d0452 0xe116801d04a6 0x1d6001801d1179 0xff42dc80b9115d)) (q (w 0x276c11c8243044e 0xdc3f488a71302 0x15f4116822300ea 0xdc07040038006) (w 0x2340704075917a 0x760018125003a 0x220407280af0009 0x1882002c3011886))))))))) (q (q (q (q (q (q (q (q (w 0x61a057c16b0afa 0x169c03c40b981c6 0x1a741fb855f005e 0x104420482250a92) (w 0x6bc56881b501fa 0x4f409c81eb009e 0x1240c384b509c2 0xc09282570452)) (q (w 0x1bb447588d9003a 0x94450186eb11a2 0x2e4057802f84aa 0xa024c01d0006) (w 0xa84017801d0172 0x702001c01d0092 0xc4c1ee401d82d6 0xb1c0fd8246805f))) (q (q (w 0x12610e826306be 0x1b5c4fe8029014d 0x8343b086ef0df6 0x542014c22d049e) (w 0x102a027c14f0196 0x64c02f40798d6a 0x29e13c80ba80bf 0x26604c81cf06e5)) (q (w 0x6b2057c041108d 0x250447e85a50b56 0x85403086290606 0x1cbc3c3872b040a) (w 0x3b451380728173 0x1e1c05c812906ca 0x1ce10980bb0e5e 0x1b243c380a3086d)))) (q (q (q (w 0x107437688c71736 0x211c18083d7067a 0x175c1f381b90076 0x13cc07488810f8a) (w 0x264412680230fd2 0x1472051c0230fd2 0x8cc4c884c900de 0x211c01d810b092a)) (q (w 0x28c39986ef07ae 0x21b401187e902ca 0xf9c01688ae8147 0xae403540b980c2) (w 0x4b40ae83330616 0x29411981e5074a 0x1ae15886210492 0x2ec18183230251))) (q (q (w 0x22f431180c307a6 0x22bc2a3847700d6 0x18840f280a50492 0x2644020406b8562) (w 0xa8415886210492 0x13cc03540c9908e 0xa8406480071036 0x42035c0e902ca)) (q (w 0x2ec25780118b5a 0x4a42b880ab115e 0x2e439986ef148e 0x206c106806b01d2) (w 0x15c405b40b9800e 0x10d43c688af0dde 0x83405c8b63144e 0x1c40d806b01d2))))) (q (q (q (q (w 0x289c5b140b790da 0x164c02081b28173 0x32645e84c90c42 0x32e3978787144d) (w 0x164c067c0410491 0xf9c45784c10c42 0x32603580c90196 0x7fc098893d1801)) (q (w 0x1bbc19f831b1036 0x2e4311878d0106 0x211c18080c916c6 0x21b4074806b016e) (w 0x2d8c033848e80d7 0x8c43682a1096a 0x44c0a540b78fd2 0x2e60eb80ef0982))) (q (q (w 0x10d4457828b0fd2 0x32615081bd117a 0x3945f5893d0285 0xd3c17f84630782) (w 0xd3c60781bd117a 0x21c1b140cb8192 0x1ea40eb80ef05ce 0x3245cc80cb0fd2)) (q (w 0x36436140878012 0xc6c49e81408193 0xcb40f980c90ed2 0x7bc08181830d82) (w 0x1bf448e86ef06aa 0x10d43c0878d11b6 0x22043e2838d0406 0x188c18087e900c2)))) (q (q (q (w 0x26c30f81e08193 0x118400c809501e2 0xf0405d893d0482 0x2541ed40cb85fe) (w 0x34404c81e106c6 0x1e3426086ef0262 0x32c21a8639115e 0xf0427480c90252)) (q (w 0x211c18081d702ca 0x61c04387e9000e 0x21e0de88bd0c46 0x1fa404382a11321) (w 0x2564c887e8810f 0x2545b180c90541 0x1c42381650782 0x21c1b381290fd2))) (q (q (w 0x303c1084087830e 0x38c274833b108e 0x35a04ac187096a 0x4a40c380e309d2) (w 0x11c0928067012a 0x24f403940478ffe 0x19c2a386190e6a 0x1bbc10588470216)) (q (w 0xf0444087c50e66 0x5940c380e3024a 0x1fb44574073808e 0x11c05b807301ba) (w 0x1ffa023c187024a 0x1fa41e0808700d6 0x2ea023c187008e 0x4fc094807d1762)))))) (q (q (q (q (q (w 0x8dc4b28413043a 0x128405d407381a2 0x2ca03ec1cd0406 0x1e1c03e80878bae) (w 0xcf41808317118e 0x3bc078801901a2 0x1fa445380a30ffe 0x11c43680750386)) (q (w 0x1cc274808680fb 0x3c400c807d108e 0x21b40e187e901de 0x11c03a80a30ffe) (w 0x21c03a4073914e 0x6fc05d407d808e 0xc041bb81530252 0x3ec42381ab067a))) (q (q (w 0x5440a683f90352 0x13a4264806f0c9a 0x28c3ff807300fa 0x1d40e187e9114e) (w 0x922023c04710da 0x206c2d68635026e 0x1ce31184e9008e 0x2ea03ac3690175)) (q (w 0xbb405d407d86d6 0x25617580ba810f 0x2ea04cc5b30175 0xa0c1b840a38b62) (w 0x326141821a816f 0xbea065c28305f9 0xb9c05d40d38506 0x37e13d80ba81b3)))) (q (q (q (w 0x2ea072c2dd0175 0xc8c05d40d581aa 0x3f619780ba81db 0x2ea081c3830175) (w 0x90405d410b8662 0x46e18680ba8227 0x2ea042c2830109 0x5b405d412d828e)) (q (w 0x4de0cf80ba8263 0xffa055c0ab0175 0x26c405d41398506 0x25e04b80ba827b) (w 0x2ea045c08b0175 0x26c05d413f84ca 0x2b605687d28137 0x2ee07e81a70231))) (q (q (w 0x2b2028c0510ed9 0x142056c3c1068a 0x17ca00ac015001a 0x16342388267007a) (w 0x8c3e9403d8cc6 0x52028c835107e 0x11c40d4015802e 0x46600988ae802f)) (q (w 0x4c13084710111 0x23ac5028841097a 0x1cd437686eb0b1a 0x20141068125069a) (w 0x5040cd87d28283 0x50642480e1030e 0x139c026803f0785 0xb3c1a8803f8122))))) (q (q (q (q (w 0xbd43ea81e313da 0x13607088490282 0xb3c509803f03d1 0x78c56089ed0696) (w 0x5063ea82f5000e 0x55c1f1819703d1 0x2fc0038313066a 0x38c4a786b90462)) (q (w 0x9c27481410fd6 0xbd43ea8067095a 0x1e070804d000e 0x38c27480c51161) (w 0x1fac01384bd069a 0x20741068b9f0382 0xccc4f6809e817f 0x197424f81e303ce))) (q (q (w 0xe945cf81c1066a 0x13400380bf013f 0x12f40e0400781c2 0x12c1068056809b) (w 0x472025c0e30ad6 0x196c1d4812b013a 0x1e6c01440578cc6 0x3aa014c57f0096)) (q (w 0x198c0b58177003e 0xf4003401f8b1a 0x168c57a87510eb6 0x18fc1a884710bea) (w 0x163402b82350782 0x2fe4f6801f0cc6 0x1f3c40a8b431009 0xd44119803f013e)))) (q (q (q (w 0x66c00f8027009a 0x15c11a89ed0cc6 0x2d0c3e7401f817e 0x18fc003403f902a) (w 0xcfc014409f8cc6 0x66c013809f007e 0x4ac044865d0616 0x7c17c809d05ea)) (q (w 0x198c02b85b9046a 0x1634058401f8782 0x16b407a40278cc6 0x1b40fa402983ea) (w 0xfe04880930dd2 0x1d6c024803d00a1 0x2bd41ab87510252 0x38433184a3007e))) (q (q (w 0x132405a806d003e 0xa4c2fa85a3097a 0x2c4c331858d016a 0x13a423b8730807b) (w 0x91c19b403f8fc2 0x144004800b0246 0x16e420d81f107f6 0xb8c2f582cf03ea)) (q (w 0x198c21380850322 0x12f404880930b1a 0x7c25180e1007a 0xe3a004cb130992) (w 0x38433181c30052 0xe2005c01f0946 0x106c09480510466 0xfcc2a883ed0602))))))) (q (q (q (q (q (q (w 0x1f8401f8477039a 0xf1c2d681350016 0x198c25182130012 0x7dc25680910b1a) (w 0x2c4c264803d097a 0x2600f80e1004e 0x3d41f98021007d 0x128c16785a30836)) (q (w 0x2406a82930bea 0x2442c680270cc6 0x38425e81f7095a 0x2c4c264801f007a) (w 0x2e06d89a28013 0x4f4014c4850251 0x1c2c461800b0fee 0x136a005c02310a2))) (q (q (w 0x4c432e807502c2 0xe606a818502c6 0x11dc028800b0fc1 0x4a40fb83ed00e2) (w 0xe425e8547041a 0x2e7c31084a303ea 0xa6c2fa808b059a 0x9c00f80e10cc6)) (q (w 0x1f82005c0090b1a 0x151c01088fd08ee 0x23c3c082a506ae 0x18a40e881f7118a) (w 0x2e7c31084a3097a 0x163400f80e10cc6 0x2c2d180610012 0x105a01cc1290606)))) (q (q (q (w 0x3411984c90786 0x197428b8519002a 0xe40c2816f0756 0x198c00580a30132) (w 0x242c6801f01c2 0x107c01a84168017 0x7c4c884c901a6 0x8cc2c681d10016)) (q (w 0xeac0b7865d0a32 0x363318009030a 0x265c02883010399 0x34c03381c30fc2) (w 0x16340e8800b004e 0x3400f80e1034a 0x240c2816f0cba 0xcd402840358cc6))) (q (q (w 0x70c3f081cd0602 0x9c00f80e100ce 0x14446f81f48073 0x168c01c80cd015a) (w 0x68400680350bea 0x196c32e85b9034a 0x198c0c2816f0756 0x242c6801f01c2)) (q (w 0x1bbc07940098016 0x128c2d688c50f1a 0x7c00580090252 0x23a004c663173e) (w 0x197400a85cb0a2e 0x1552005ca9d0cb6 0x843f084e908ee 0x9c18885470862))))) (q (q (q (q (w 0x128c030862901c2 0x14418181dd003e 0x101c0058375031a 0x198c58984bd03ee) (w 0x774004846908e2 0x2a006c01f01c2 0x3843318129030a 0x242348471003e)) (q (w 0xf3a004c00d03ba 0x2e2a3820d12ba 0x2c6431c84cf0831 0x1c343c3818117ae) (w 0x1b9446385a50dfa 0xf3c1ab843b070e 0x2c181820d0692 0x15fc3e488850c52))) (q (q (w 0x19c407080370a8e 0x17ba006c009173e 0x5618a88c70f0e 0x3a400fc0771639) (w 0x97c400822b0372 0x22a41fb80590236 0x6c34d80150c66 0x1a44386878717ae)) (q (w 0x1bb437588c70d92 0x22143e48125062a 0x16942bf8135041a 0x310c1a480f50b56) (w 0x13fc29340158012 0x1c9c24388b108ca 0x21fc22788a91332 0x2f5c18e802b01a2)))) (q (q (q (w 0x1e2c38886ef0e9a 0x22143e486390f1a 0x16ac2d2842d041a 0x19c4621834901ea) (w 0xc1c18286030012 0x5600480150bca 0x544d785e50849 0x15fc0048c430692)) (q (w 0x340948b9f041a 0x382006c0091092 0x6e01b80158336 0xcc117400d801a) (w 0x1254119806f041e 0x20742c7803b085a 0x66c07080371092 0x1882006c00d0012))) (q (q (w 0x23b41e74021885a 0xabc2ec40278406 0x1c2c37080010496 0x16b44d38b010f1a) (w 0x9c094811b02a6 0xd2410689571002 0xae2748009006e 0x8fc16a88f5053d)) (q (w 0xdc454802b103a 0x24104802101c2 0x8416c88b08043 0x66c07080371092) (w 0x2e7a006c009001a 0x10f2006c00d0582 0x1f245c2818b01ee 0x864b48343110a)))))) (q (q (q (q (q (w 0x12742048321087d 0xf341ea83e906fe 0x103c07b80630e2a 0xae1a188850f92) (w 0xce2d583f50329 0xaa01ac10902e9 0x25a41b680330042 0x1bac3488705041a)) (q (w 0x11dc46387870e1a 0x3e437288db006a 0x861a180610602 0xfd427881450abd) (w 0x84458402b8b56 0x236c454807f025e 0x1f2409280f90dca 0x38401b83430012))) (q (q (w 0x38401b881d0336 0x8600680090336 0x25a41b680790219 0x1e1c0128329170a) (w 0x236c475874d0e1a 0x1b9437688c70352 0xc5401980c1009e 0x26240ff82230656)) (q (w 0x494037813f04e2 0x26c274888500c2 0x188416081cd012a 0x163c45483c1085a) (w 0x24006833d0602 0x3600d80150042 0x5600680090119 0x6e00a801d01c1)))) (q (q (q (w 0x13400684350fc5 0x5407081870036 0x35c033860c803b 0x38c274800d1612) (w 0x960cc80fe8043 0x123c033834d0c19 0x740108129004a 0x134338800d0012)) (q (w 0x7040c3801b095a 0x1a00ec01501c2 0x743f588b11686 0x24026801b030e) (w 0x540708671001a 0x38c1a0805a800f 0x118c53680528013 0x82a006c3c10602))) (q (q (w 0x924058401584ba 0x7600387fe8037 0x72010c08707b5 0x3a410c402583be) (w 0x1c45e403389e6 0xee00380168073 0x229a01ec07d0039 0x249c021403f800e)) (q (w 0x1c3f940438772 0x1360ec801c8093 0x13e1ef81a30175 0x14626080490561) (w 0x75c04883930085 0x1ac00e804900a2 0xfc01b800710da 0x33c42340438072))))) (q (q (q (q (w 0x21b402383e30626 0xa9a02bc037000e 0xc0c12485471232 0xaec1ef83670252) (w 0x11c00b85ad0196 0x22bc23b862300c2 0x144310804300ae 0x21b4035801d03ae)) (q (w 0xe401f8037000e 0x1f404b804e80b3 0x10c02b80590156 0x14431081d70092) (w 0x21b401f806b003a 0x10e01c8037000e 0x68c0d38041061d 0x25c07e83df108e))) (q (q (w 0x75c02380ab00fa 0x21b4035801d00a2 0xe401f8007006e 0xeb400c40498086) (w 0x32c15c82b703fa 0x11c02b80490192 0x2e4028862103ae 0x10c01f806b003a)) (q (w 0xe401b800710da 0x34426f82188093 0x16b403981510772 0x75c04380b5017a) (w 0x7402886210afa 0xdc003886d00d6 0x1cc05283be809f 0xf941f1807d06ce)))) (q (q (q (w 0x18840218049009e 0x75c0238c1700a2 0xdc436806b003a 0x10e003803f0072) (w 0x9f41d686e90885 0x49c0618b810992 0x188c0eb801700e6 0x1ac00e89db09d2)) (q (w 0x24c003803710da 0x44c1df40498122 0xb41d686e90656 0x24404981d700c2) (w 0x7405c80430092 0x1c436803f00d6 0x49c5c08039006e 0xe401b8043007e))) (q (q (w 0x92408f80ae80a3 0x132402881271702 0x1ac00e81d7008e 0x24c01b800710da) (w 0xe401f80430122 0x75c024807d0042 0x21b401f806b003a 0x10c01c8037000e)) (q (w 0x44c514878c8043 0xc406886f51526 0x1c43681d70296 0x45c3f94031806e) (w 0x276c274810f0062 0x1c01b806b003a 0xcfc00240318992 0xe6c1898129108e)))))))) (q (q (q (q (q (q (w 0xc404780fd07b6 0x75c3e2801700fa 0x1c436806b003a 0xb6a002c03713b6) (w 0x1e045c084c9123a 0x1cc0f681270186 0x13a401080050b5a 0x184311804313b6)) (q (w 0xfc00b8047182e 0x1601c8007006e 0x62008c2130021 0x3c5174021800e) (w 0x3e07184b108ee 0x1fa2018c8c3018d 0x169c2ad4043800e 0x13cc4cd40498a92))) (q (q (w 0x964378405181d2 0x38c08284b1038a 0xe1808003069a 0x106202bc6230105) (w 0x1a3202cc43d05a2 0xb8401c405b81b6 0x1b603a801c80cf 0x1660c58bdf00b1)) (q (w 0xe2037c0071101 0x8c01f407185ca 0x25a45c2805880e7 0x1d600387c480b3) (w 0x305a03bc007008d 0x4cc0024079808e 0x160d9800480fb 0x16a03fc1d30259)))) (q (q (q (w 0x11c020405b869a 0xd630b80348083 0x2a001c6170005 0x8c004400b8afe) (w 0x11e1ac80168013 0x1a2000c3490001 0xebc01c40699636 0x2161d280388107)) (q (w 0xe2043c39f0071 0xea401c4089876e 0x2361d980388117 0xe2048c3b10071) (w 0xc2c01c40938bae 0x25e32d8038812b 0x7201cc65d0071 0x57c00e409982b2))) (q (q (w 0x276077801c8137 0x7204fc3670039 0x75400e40a383ae 0x2ae0ed801c814b) (w 0x72056c1710039 0x72c00e40af81e2 0x760e4801c8163 0xe205bc165016d)) (q (w 0x2bc0a840898112 0x20c15f406580ca 0x26c1b040b980da 0x26e03680df026e) (w 0xe205dc083012d 0x29c1ad40bf810a 0x2144e983e2814f 0x31604280968183))))) (q (q (q (q (w 0x266036809906b9 0x262048c091014d 0x20c19a408d811a 0xf7c07280548133) (w 0x3f4017405587ba 0xbe08580b10156 0x29e085840100a9 0x5ca038c071017d)) (q (w 0x3f2055c28100ce 0x21c01c83e1012a 0x1fe012807e8073 0xf941ef808b01f9) (w 0x22e5b1803d0146 0x242017c03d005d 0x29400e808f00da 0x21c04f83de803b))) (q (q (w 0x5e2043c02513a6 0x2f405a83b9015a 0x4e41ef82bd011e 0x28c0608085018a) (w 0x29604980b2811f 0x2b64e98067017d 0x2fc08a82c70101 0xb419a8333018a)) (q (w 0x2145b18007000a 0x2bc04e8020805b 0x26c04886e90292 0xac4026806d011a) (w 0xddc21188c48043 0x41c01081290c52 0x18c1f4849d01f6 0x103c23b80350e2a)))) (q (q (q (w 0xac1b68969115e 0x1c144688787025e 0x1bac46388db0dfa 0x5c03c80f90dca) (w 0xc0403088810082 0x12040224021908e 0x5c03c800b07da 0x92405c81290a8e)) (q (w 0x1c01f80210c42 0x2e07082b10126 0x2c049817d0269 0x8603980428017) (w 0x3841a4800b01c2 0xdfc14b400b8076 0xc0401a805d0892 0x1b9446d807500de))) (q (q (w 0xfdc46387870e1a 0x10ac37688eb0922 0x3a42798477041a 0x2ec04183ba8057) (w 0x9242a383ed0252 0xac42386210afa 0x10ac23b86e50eb6 0x184003820d115e)) (q (w 0x10aa015c03f0562 0xac0054035841a 0x924055402b81c2 0x25d4423404d8082) (w 0xd437288db009a 0xfc1d08067000e 0xd24049800b0056 0xfc011804301c2)))))) (q (q (q (q (q (w 0x222005c03b01c2 0x2940054023812a 0xae4e980388017 0xe6021808b0015) (w 0x22026c02f0fa5 0x17603080e30546 0x229c02580090231 0xac094801700ea)) (q (w 0x9401e8125063e 0x2601c80070016 0x274c003802f108d 0x204a004c00b0012) (w 0x3e41ce863b0906 0x1d5447e86ef0f0e 0x156c31487510eb2 0x21c2a382f10252))) (q (q (w 0x84c030800b000a 0x10c2d680070602 0x17c034402b8012 0x11dc25880150092) (w 0x122400988af0006 0x4940038213063e 0x23ac37288db0b5a 0x23ec37588d10dda)) (q (w 0x5c07183010682 0xac01f8009000e 0x211c158808e8007 0x1c00589d30086) (w 0x6a001c0030012 0x1cd437588d1133e 0x274c00ac34d0426 0xfc00180090016)))) (q (q (q (w 0x10a001c007002e 0x1ac4534009800a 0x2c1e080430037 0x374457402b800e) (w 0x49445380410026 0x3e437688eb0056 0xae01d831f000e 0x794060802301f9)) (q (w 0x8e4e987e1107e 0x8c01cc06b0085 0x22ba011c0070782 0x229c05684f316ba) (w 0xc7437688eb108e 0x834011834d01b6 0x2c015803b000e 0x122400440238006))) (q (q (w 0xc042d6800b067e 0xcc2be81688057 0xf0401588130f9e 0xae2d682130016) (w 0x1c279800f0231 0x16b4244803f024a 0xc040158341002e 0x672015c007063e)) (q (w 0x1c405b827502b6 0xf7c1998097066a 0x20fc0f28169010a 0x1c4e983c10fc2) (w 0x1c00583c10072 0xce00180230056 0x2b4279800f115d 0x1c1a68847114e))))) (q (w 0x12c440a400f8b5a 0x204c4028011015a 0x2c0158033001e 0xe05280230006) (w 0x1c343c38bd700b1 0x22043e280f9118e 0xc29b80e1108e 0x2e0038017000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,130870868989675084039168041),(1,1032288),(2,12953264230),(3,241),(4,12952846360),(5,105565331456126),(6,106115086311452),(9,968373986718318694),(10,9445165358035782410265),(12,131952268165252),(13,131951663513629),(14,6899807447228474556444),(15,1961806815199798364684586363790788227502076652510408392708),(16,1245249),(18,106113677393948),(19,436895897461678121),(20,169337273385001),(22,7121267455304791933025),(23,1153027619760209948),(24,15384967399729734721542),(26,1387155418232725533),(27,1040449),(28,1080910644108304408),(29,40),(30,106115556016156),(31,84),(32,131948308242487),(33,1245208),(34,50581494759460),(35,72542264255625430997270564),(38,77378373583125552195403800),(39,77377783291868826466689060),(40,229253879103517),(41,846776789799190556),(42,9445602264933594824748),(43,572003885678780445),(45,1387133426993438745),(46,26297272788853883205287961),(48,119),(50,972865490710994972),(55,67),(58,7),(59,169),(61,3925104035998024075338981739037107888714809350),(62,118210050842777),(63,9445602263278152941596),(69,869278849178107932),(76,102816619348094),(77,102815276302364),(79,106115557187612),(80,519997982211214556927826553360643860406292),(81,106113677860892),(83,9445602263833747652652),(84,3579051187056721207313),(97,549495785562415145),(108,106114751733804),(110,1531271707766267929),(112,1572928),(115,881516070503195144437327175685),(118,7121285486198257819692),(128,7951590965366732203787685978251299),(129,64986884103286065603018796),(144,25502122029),(148,1523770),(154,6979780653),(157,1396149973103861798),(170,53332018536473),(179,3984933615818120658969),(181,1777760),(188,869278850655256672),(196,126033911292098154231791636),(199,169334790381613),(221,1860056471669719099),(233,106115557187628),(242,106113677860960),(267,968374535937269908),(292,1908838),(334,32644576180786993582964768),(336,17248559200),(344,14563876960),(393,106115691372688),(476,9445723876418527690848),(519,1769972933713297474),(528,14462819345579271913478),(538,69825498636373),(551,262470491963644302907209203716),(552,3911115112128210026512),(555,486439341250773012),(803,14093884496544902397999),(868,3514653),(871,572007733969436708),(880,3547437),(887,3547445),(941,3383655),(1123,3449141),(1128,3481957),(1141,3514709),(1184,1711434935858536477),(1195,436896998315458589),(1206,25502122043),(1213,2398328957552069705748),(1231,195719982325801),(1237,436895897662816276),(1315,169328750395412),(1450,36876222431862008754413588),(1510,436895897058877465),(1525,53332018659353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2274141 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x255c032809b0031 0x132404c88af0222 0x7a007c00700fa 0xfdc16882d70d92) (w 0x25ec376870b07ea 0x3a401a80511356 0x4a400780208023 0x3e10684e9008a)) (q (w 0x41e682af050d 0xc43c6870b0dc2 0x3c16985ad0242 0x834274806f00ea) (w 0x2c070803f0006 0xec07083490076 0x2e00388468003 0x3e16985ad0539))) (q (q (w 0x1d409480110039 0x13a4010820d004e 0xc01f81a9001e 0x3841a480e10002) (w 0x10442340018076 0x603b8000801f 0xb4007c00f007d 0x40018061000e)) (q (w 0x1fa41a681348023 0x4401d857f000e 0x4400280008023 0x5e5f588a68023) (w 0x440038043069a 0x6a008c0030076 0x22c0004019800e 0xf0400c40118022)))) (q (q (q (w 0x602180110002 0xec1a68007002d 0xc4a000c0010006 0x28c1ef83e5009e) (w 0x30c00240038002 0x3840aa84e90086 0x460008623006e 0x1054094818f02f1)) (q (w 0xc31083b9013e 0x137c37780430562 0x3c0618759002a 0x1c3118213133e) (w 0xec00882a1004a 0xe000803701c2 0xa8400180150011 0x401b80e10022))) (q (q (w 0xfa001c03f0076 0x16c46387871282 0x188c01d80190086 0x401b80030b5a) (w 0x1e4c050807a8007 0x2a40c486b90e92 0x2625a84e90c46 0x11ec227840f0201)) (q (w 0x39c2a381bb08f2 0x5ac310857d0492 0x1d6c47588d101ba 0x1bb437585a50b56) (w 0x1d402182a10dca 0x3a4014845700de 0x4a401d84f300c2 0x3e000803701c2))))) (q (q (q (q (w 0x2008c2a1014d 0x44423401580ae 0x3c0e98015000e 0x401b80e10006) (w 0x4606c83e4801f 0x104009805d115d 0x1c09480430016 0x941508011005e)) (q (w 0xdc070800f007a 0x3c03f80030002 0xdc07082a10006 0x11c002400f8002) (w 0xf9402a82cd06ea 0x83401c803d005e 0xa8400381e5024a 0x401b80e1001e))) (q (q (w 0x14a002c03b0006 0xcfc01c803d005e 0xa840928007000a 0xc000803701c2) (w 0xe4026400f8076 0x1c002833f069a 0x401b80e10542 0xfc01d800f0006)) (q (w 0x16ac1fa8b54800b 0x3e00280010c46 0x4a4076800d0d9d 0x83400284e9008a) (w 0x384051803b0006 0x22ba006c001006e 0x1bbc52380d1042e 0x4a44b684350f1a)))) (q (q (q (w 0x1c00284e901da 0x38401d8003041a 0xcfc0058001006e 0x38401d80a3001a) (w 0xe40218001006e 0x360038001006e 0x4621082290275 0x4400583990205)) (q (w 0x103c228852f0352 0x191c2818501115e 0x1bcc3a487930012 0x1d400785a503a6) (w 0x59c094818900de 0x12d4071834d0152 0x184106800d179a 0x13a401d800701c2))) (q (w 0xdc00280030c46 0x3f0002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h30 h50 h56 h62 h64 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2274141 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z866 26),(R Z1788 u36 36),(R u57 Z2924 57)⟩,⟨⟨Z289,(R Z4095 u56 56),Z289,Z289⟩,(R Z1075 u69 69),Z2122,Z3322⟩,⟨Z499,(R u57 (R u26 Z1239 26) 57),Z2385,Z3593⟩,⟨(R u7 Z707 7),Z1559,(R u124 Z2678 124),Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1870 100),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u7 Z336 7),(R Z4132 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1128,Z2205,Z3382⟩,⟨Z540,Z1358,Z2435,Z3666⟩,⟨(R u71 Z746 71),Z1584,(R (R Z2748 u113 113) u125 125),Z3900⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,Z956,(R u37 Z1915 37),Z3225⟩,⟨Z387,(R u71 Z1169 71),(R u124 Z2259 124),Z3443⟩,⟨Z579,(R u26 Z1397 26),Z2485,Z3754⟩,⟨Z778,Z1606,(R Z2830 u56 56),Z3929⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4068,(R u100 Z180 100),(R u100 Z180 100)⟩,Z996,(R u101 (R u71 Z2000 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z455,Z1213,Z2330,Z3534⟩,⟨Z637,(R (R Z1498 u89 89) u125 125),(R (R u50 Z2567 50) u58 58),Z3792⟩,⟨Z801,Z1656,Z2892,(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z877 50),(R u100 Z1850 100),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z304 7),(R Z4114 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1102 u30 30),Z2135,Z3327⟩,⟨Z512,(R u57 Z1248 57),Z2406,Z3614⟩,⟨(R u7 Z716 7),Z1564,(R u124 Z2682 124),Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u101 Z1892 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u7 Z341 7),(R Z4139 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),(R Z2221 u123 123),Z3388⟩,⟨Z548,Z1365,(R Z2458 u64 64),Z3696⟩,⟨Z758,Z1589,(R u62 Z2762 62),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R u101 Z1936 101),(R Z3233 u64 64)⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),(R u124 (R u100 Z2269 100) 124),Z3456⟩,⟨Z594,(R u26 Z1405 26),(R u57 (R u50 Z2493 50) 57),Z3759⟩,⟨Z785,Z1623,Z2839,Z3937⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R Z1017 u92 92),(R u100 Z2049 100),Z3298⟩,⟨(R u26 Z459 26),Z1220,(R u62 Z2341 62),Z3566⟩,⟨(R Z678 u30 30),Z1534,Z2616,Z3824⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),Z2905,(R Z3956 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z881 26),(R u100 Z1855 100),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z320 71),Z4118,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,(R Z2142 u58 58),Z3335⟩,⟨Z522,(R u26 Z1291 26),Z2415,Z3619⟩,⟨(R u7 Z723 7),Z1569,(R u100 Z2692 100),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u101 (R Z1904 u69 69) 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1145 7),Z2227,Z3425⟩,⟨Z558,(R (R Z1388 u89 89) u92 92),Z2462,Z3713⟩,⟨Z768,Z1594,Z2783,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z974,Z1957,Z3245⟩,⟨Z440,Z1187,(R u37 Z2285 37),Z3508⟩,⟨(R Z598 u92 92),Z1447,(R u50 Z2544 50),Z3775⟩,⟨Z791,(R (R Z1630 u30 30) u64 64),Z2850,Z3941⟩⟩,⟨⟨⟨Z188,(R Z4085 u106 106),Z188,Z188⟩,(R Z1021 u92 92),(R u100 Z2056 100),(R u124 Z3308 124)⟩,⟨Z477,Z1224,(R u62 Z2346 62),Z3572⟩,⟨Z697,(R (R Z1551 u90 90) u126 126),Z2630,Z3835⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),Z2909,Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u100 Z1866 100),(R Z3024 u60 60)⟩,⟨⟨(R u71 Z330 71),(R Z4124 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1123,Z2193,Z3352⟩,⟨Z529,(R (R u26 Z1312 26) u58 58),Z2427,Z3651⟩,⟨(R u71 Z739 71),Z1580,(R u37 Z2716 37),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,(R u37 Z1910 37),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4158 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R u124 Z2255 124),Z3433⟩,⟨Z570,(R (R Z1392 u92 92) u123 123),Z2479,Z3719⟩,⟨Z774,Z1600,Z2806,Z3923⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4060,(R Z163 u36 36),(R Z163 u36 36)⟩,Z986,(R u37 (R u7 Z1974 7) 37),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u26 Z450 26),(R Z1205 u56 56),(R u101 Z2311 101),Z3519⟩,⟨Z628,(R Z1494 u89 89),(R u50 Z2560 50),Z3783⟩,⟨Z797,Z1642,Z2857,Z3946⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4089,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1051,(R u57 Z2070 57),Z3317⟩,⟨(R (R Z492 u90 90) u106 106),Z1228,(R (R Z2376 u106 106) u126 126),Z3578⟩,⟨Z702,Z1555,(R Z2645 u123 123),Z3854⟩,⟨(R u65 Z843 65),(R u100 Z1751 100),(R u57 Z2920 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3980,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z869 26),(R u100 Z1799 100),(R u57 Z2925 57)⟩,⟨⟨Z290,(R Z4096 u56 56),Z290,Z290⟩,Z1076,Z2124,Z3323⟩,⟨Z500,(R u57 (R u26 Z1242 26) 57),Z2388,Z3596⟩,⟨(R u7 Z710 7),Z1560,(R u100 Z2679 100),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u7 Z337 7),(R Z4133 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z541,Z1362,Z2439,Z3670⟩,⟨(R u71 Z748 71),Z1585,Z2753,Z3902⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z958,(R u101 Z1932 101),Z3230⟩,⟨(R u1 Z389 1),(R u71 Z1171 71),(R u124 (R u100 Z2266 100) 124),Z3445⟩,⟨Z583,Z1399,Z2486,Z3756⟩,⟨Z779,Z1611,Z2833,Z3930⟩⟩,⟨⟨⟨Z181,Z4069,Z181,Z181⟩,Z999,Z2011,(R u124 Z3295 124)⟩,⟨(R u26 Z456 26),Z1215,(R u62 Z2332 62),Z3545⟩,⟨(R Z647 u69 69),(R (R Z1499 u89 89) u125 125),Z2594,Z3801⟩,⟨Z802,(R Z1657 u92 92),Z2893,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z878 26),(R u100 Z1852 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z314 7),(R Z4115 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1103,(R Z2138 u58 58),Z3328⟩,⟨Z514,(R u57 Z1250 57),Z2408,Z3615⟩,⟨(R u7 Z719 7),Z1565,(R u100 Z2683 100),Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 Z1895 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨Z549,Z1366,(R Z2459 u64 64),Z3707⟩,⟨Z761,Z1590,(R u62 (R u50 Z2770 50) 62),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u101 Z1937 101),(R Z3234 u64 64)⟩,⟨(R u65 Z415 65),Z1177,Z2276,Z3458⟩,⟨(R Z595 u92 92),(R u26 Z1406 26),(R u57 (R u50 Z2497 50) 57),Z3760⟩,⟨Z787,(R Z1627 u30 30),Z2841,Z3938⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4074,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1018 u92 92),Z2053,Z3299⟩,⟨(R u26 Z460 26),Z1221,Z2342,Z3568⟩,⟨Z680,Z1540,Z2618,Z3825⟩,⟨Z808,(R u37 (R u1 Z1677 1) 37),Z2906,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3990 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z1862 100),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z321 71),Z4119,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1119,(R Z2143 u58 58),Z3337⟩,⟨Z523,(R u26 Z1302 26),Z2418,Z3620⟩,⟨(R u7 Z725 7),Z1571,(R u124 (R u100 Z2693 100) 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,Z1905,(R u62 Z3166 62)⟩,⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),Z2230,Z3427⟩,⟨Z559,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2466,Z3715⟩,⟨Z770,Z1595,Z2795,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4056 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z977,(R u37 (R u7 Z1962 7) 37),Z3246⟩,⟨(R u26 Z443 26),Z1193,(R u37 Z2291 37),Z3509⟩,⟨Z599,(R Z1469 u30 30),(R u50 Z2553 50),Z3776⟩,⟨Z794,(R Z1631 u64 64),Z2853,Z3943⟩⟩,⟨⟨⟨Z247,(R Z4086 u106 106),Z247,Z247⟩,(R Z1022 u92 92),Z2057,(R u124 Z3309 124)⟩,⟨(R (R Z489 u90 90) u106 106),Z1225,(R u62 Z2348 62),Z3574⟩,⟨Z699,(R (R Z1552 u90 90) u126 126),(R (R Z2641 u113 113) u123 123),Z3837⟩,⟨(R u1 Z823 1),Z1712,Z2910,Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3995 u56 56),Z35,Z35⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1867 100),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨(R u71 Z331 71),(R Z4125 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,Z2194,Z3353⟩,⟨Z531,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2430,Z3661⟩,⟨(R u71 Z740 71),Z1581,Z2722,Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u37 Z1911 37),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),Z2256,Z3434⟩,⟨Z571,(R (R Z1393 u89 89) u123 123),Z2481,Z3722⟩,⟨Z775,Z1603,Z2817,Z3924⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4061 u56 56),(R Z164 u36 36),(R Z164 u36 36)⟩,Z991,(R u101 (R u71 Z1988 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u26 Z452 26),Z1209,(R u101 Z2317 101),Z3524⟩,⟨Z629,(R (R Z1495 u89 89) u125 125),(R (R u50 Z2563 50) u58 58),Z3784⟩,⟨Z798,(R Z1653 u92 92),Z2858,Z3947⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,Z1054,(R u57 Z2074 57),Z3318⟩,⟨Z493,Z1229,(R (R Z2380 u106 106) u126 126),Z3579⟩,⟨Z703,Z1556,(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨(R u65 Z849 65),(R (R Z1763 u106 106) u114 114),(R u57 Z2921 57),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u26 Z873 26) 50),Z1817,(R u57 Z2926 57)⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,(R Z1097 u30 30),Z2126,Z3324⟩,⟨Z503,(R u57 (R u26 Z1244 26) 57),Z2389,Z3610⟩,⟨(R u7 Z713 7),Z1562,Z2680,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4007,(R u1 Z40 1),(R u1 Z40 1)⟩,Z919,(R u101 Z1889 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u7 Z339 7),(R Z4135 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨Z546,Z1363,Z2442,Z3689⟩,⟨(R u71 Z749 71),Z1586,(R u62 (R u50 Z2758 50) 62),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u101 Z1933 101),Z3231⟩,⟨(R u1 Z392 1),(R u71 Z1172 71),(R u100 Z2267 100),Z3446⟩,⟨Z590,Z1400,Z2487,Z3757⟩,⟨Z780,Z1612,Z2834,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4070 u106 106),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1002,(R (R Z2034 u36 36) u56 56),(R u124 Z3296 124)⟩,⟨(R u26 Z457 26),Z1217,(R u62 Z2335 62),Z3563⟩,⟨Z652,Z1528,Z2606,Z3820⟩,⟨Z803,(R Z1658 u92 92),Z2894,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z879 26) 50),(R u100 Z1853 100),(R u57 Z3010 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4116,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1104,(R Z2140 u58 58),Z3333⟩,⟨Z515,(R u57 Z1251 57),Z2411,Z3616⟩,⟨(R u7 Z720 7),Z1566,(R u124 (R u100 Z2690 100) 124),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u101 Z1896 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1141 7),Z2223,Z3412⟩,⟨Z551,Z1367,(R Z2460 u64 64),Z3708⟩,⟨Z764,Z1591,(R u62 (R u50 Z2771 50) 62),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u101 Z1939 101),(R Z3235 u64 64)⟩,⟨(R u65 Z424 65),Z1182,(R u37 Z2278 37),Z3469⟩,⟨(R Z596 u92 92),(R u26 Z1408 26),(R u57 Z2499 57),Z3762⟩,⟨Z788,(R (R Z1628 u30 30) u64 64),Z2843,Z3939⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4075 u56 56),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1019,(R u100 Z2054 100),Z3300⟩,⟨Z462,Z1222,(R u62 Z2343 62),Z3569⟩,⟨Z681,(R (R Z1548 u90 90) u126 126),Z2620,Z3830⟩,⟨Z809,(R u37 (R u1 Z1678 1) 37),Z2907,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 (R u26 Z884 26) 50),(R u100 Z1863 100),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1120,Z2170,Z3339⟩,⟨Z525,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2420,Z3644⟩,⟨(R u71 Z733 71),Z1572,(R u37 Z2703 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z938,(R u37 Z1906 37),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4149 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),Z2236,Z3430⟩,⟨Z567,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2468,Z3716⟩,⟨Z771,Z1597,(R (R Z2800 u114 114) u126 126),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z979,(R u37 (R u7 Z1971 7) 37),Z3247⟩,⟨Z444,Z1196,(R u37 Z2294 37),Z3512⟩,⟨(R Z621 u5 5),(R Z1470 u30 30),(R u50 Z2554 50),Z3778⟩,⟨Z795,(R (R Z1632 u30 30) u64 64),Z2855,Z3944⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4087,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),Z2061,Z3310⟩,⟨(R (R Z490 u90 90) u106 106),Z1226,Z2359,Z3575⟩,⟨Z700,Z1553,(R (R Z2642 u113 113) u123 123),Z3841⟩,⟨(R u1 Z827 1),(R u50 Z1729 50),Z2911,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z914 u90 90) u114 114),(R u100 Z1868 100),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4130,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,Z2196,Z3373⟩,⟨Z535,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2432,Z3663⟩,⟨(R u71 Z742 71),Z1582,(R u101 Z2729 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u37 Z1912 37),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4164 u56 56),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R u124 (R u100 Z2257 100) 124),Z3437⟩,⟨Z572,(R u26 Z1395 26),Z2482,Z3724⟩,⟨Z776,Z1604,Z2824,Z3925⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,Z992,(R u101 (R u71 Z1997 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z453,Z1210,(R (R Z2325 u105 105) u125 125),Z3530⟩,⟨Z631,(R (R Z1496 u89 89) u125 125),(R (R u50 Z2565 50) u58 58),Z3786⟩,⟨Z799,(R Z1654 u92 92),Z2887,Z3949⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,Z1058,Z2119,Z3319⟩,⟨Z496,Z1231,Z2382,Z3589⟩,⟨Z704,Z1557,Z2647,Z3866⟩,⟨(R (R Z859 u89 89) u113 113),Z1765,(R u57 Z2922 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z875 26),(R u100 Z1849 100),(R u57 Z2927 57)⟩,⟨⟨(R Z296 u69 69),Z4102,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1098 u30 30),Z2132,Z3325⟩,⟨Z509,(R u57 (R u26 Z1245 26) 57),Z2392,Z3613⟩,⟨(R u7 Z714 7),Z1563,(R u124 (R u100 Z2681 100) 124),Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4008 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,Z921,(R u101 Z1891 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4136 u56 56) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨Z547,Z1364,(R Z2456 u64 64),Z3691⟩,⟨(R u71 Z751 71),Z1588,(R u50 Z2760 50),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R u101 Z1934 101),(R Z3232 u64 64)⟩,⟨(R u1 Z395 1),(R u71 Z1174 71),(R u124 Z2268 124),Z3449⟩,⟨(R Z593 u92 92),Z1402,(R u57 (R u50 Z2490 50) 57),Z3758⟩,⟨Z782,Z1614,Z2837,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4071,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1003,(R u100 Z2048 100),(R u124 Z3297 124)⟩,⟨Z458,Z1219,Z2340,Z3564⟩,⟨(R Z675 u30 30),Z1529,Z2607,Z3823⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2903,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z880 50),(R u100 Z1854 100),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z319 71),Z4117,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1107,(R Z2141 u58 58),Z3334⟩,⟨Z520,(R u57 Z1253 57),Z2414,Z3618⟩,⟨(R u7 Z722 7),Z1568,(R u124 Z2691 124),Z3880⟩⟩,⟨⟨⟨Z61,(R Z4013 u56 56),Z61,Z61⟩,Z928,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z344 7),(R Z4143 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),Z2224,Z3424⟩,⟨Z552,Z1384,(R Z2461 u64 64),Z3710⟩,⟨Z765,Z1592,(R u62 Z2773 62),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R u101 Z1940 101),(R Z3236 u64 64)⟩,⟨(R (R Z436 u89 89) u105 105),Z1184,(R u37 Z2281 37),Z3501⟩,⟨(R Z597 u92 92),Z1411,(R u57 Z2503 57),Z3763⟩,⟨Z790,(R (R Z1629 u30 30) u64 64),Z2847,Z3940⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4078,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1020 u92 92),(R u100 Z2055 100),(R u124 Z3307 124)⟩,⟨Z467,Z1223,(R u62 Z2345 62),Z3570⟩,⟨Z682,(R (R Z1549 u90 90) u126 126),Z2627,Z3833⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2908,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,(R u100 Z1865 100),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1121,Z2191,Z3351⟩,⟨Z526,(R (R (R u26 Z1311 26) u30 30) u58 58),Z2424,Z3645⟩,⟨(R u71 Z736 71),Z1579,(R u37 Z2710 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R u37 Z1907 37),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4152,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R u100 Z2254 100),Z3432⟩,⟨Z569,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2469,Z3718⟩,⟨Z772,Z1598,(R (R Z2804 u114 114) u126 126),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,Z980,(R u37 (R u7 Z1973 7) 37),Z3257⟩,⟨(R u26 Z446 26),Z1199,(R u101 Z2304 101),Z3515⟩,⟨Z626,Z1487,(R u50 Z2557 50),Z3780⟩,⟨Z796,Z1641,Z2856,Z3945⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4088,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1049 u5 5),(R u57 Z2067 57),(R Z3314 u126 126)⟩,⟨(R (R Z491 u90 90) u106 106),Z1227,Z2370,Z3577⟩,⟨Z701,Z1554,(R (R Z2644 u113 113) u123 123),Z3853⟩,⟨(R u65 Z840 65),(R u50 Z1732 50),(R u57 Z2919 57),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1869 100),(R u124 Z3095 124)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,Z1127,Z2203,Z3380⟩,⟨Z538,Z1341,Z2434,Z3665⟩,⟨(R u71 Z745 71),Z1583,(R u101 Z2742 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4041 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u37 Z1913 37),Z3211⟩,⟨Z386,(R u71 Z1167 71),(R u100 Z2258 100),Z3439⟩,⟨Z574,(R u26 Z1396 26),Z2484,Z3752⟩,⟨Z777,Z1605,(R Z2829 u56 56),Z3926⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,Z994,(R u101 (R u71 Z1999 71) 101),(R Z3262 u123 123)⟩,⟨(R u26 Z454 26),Z1212,Z2329,Z3531⟩,⟨Z635,(R Z1497 u125 125),(R (R u50 Z2566 50) u58 58),Z3789⟩,⟨Z800,(R Z1655 u92 92),Z2888,Z3950⟩⟩,⟨⟨⟨Z288,Z4094,Z288,Z288⟩,(R Z1072 u69 69),Z2121,Z3321⟩,⟨Z497,Z1233,Z2383,Z3591⟩,⟨Z705,Z1558,(R u50 Z2651 50),Z3868⟩,⟨Z864,(R Z1787 u36 36),(R u57 Z2923 57),(R Z3976 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
