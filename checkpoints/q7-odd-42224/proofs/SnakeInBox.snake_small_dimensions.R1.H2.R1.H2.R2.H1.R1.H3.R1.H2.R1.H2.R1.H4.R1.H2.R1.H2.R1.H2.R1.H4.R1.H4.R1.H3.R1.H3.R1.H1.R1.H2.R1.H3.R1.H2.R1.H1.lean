import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2479279 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 92919941079177) (lf 62128917192721) (lf 13429734148749317144652)) (node (lf 3288604689) (lf 16174686383) (lf 53332287348761) (lf 974947)) (node (lf 88520954929289) (lf 2072763) (lf 53332690001951) (lf 2072701)) (node (lf 53328528744465) (lf 117111478853765) (lf 9003074085041038983332) (lf 3326223))) (node (node (node (lf 4630814725) (lf 117660227125306) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 5839167571) (lf 16980484301)) (node (lf 3422740499) (lf 3691405347) (lf 123709622509769) (lf 2023651)) (node (lf 102815008776339) (lf 69823216705567) (lf 1843297) (lf 572024230805094462)) (node (lf 11476967587) (lf 1646665) (lf 1908841) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 1941669) (lf 121510330785941) (lf 140203907735727)) (node (lf 30238650343447) (lf 531458844581478422) (lf 16846151899) (lf 974903)) (node (lf 4228128799) (lf 140200551866527) (lf 9445746397716005191840) (lf 141304359002305)) (node (lf 1368103) (lf 8560262142083443753096) (lf 7584161833) (lf 3342673))) (node (node (node (lf 1207006482650996740) (lf 139653412798566) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226791) (lf 4353827965996922093590) (lf 508966138500743216)) (node (lf 118209782145171) (lf 106115288719513) (lf 6241820749) (lf 8389615707)) (node (lf 14966841503) (lf 12953526433) (lf 1876069) (lf 3260675)) (node (lf 127005875314855) (lf 14832771277) (lf 1080992019110232232) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 1966192) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 123709085556937) (lf 139104127639781)) (node (lf 11879456909) (lf 12953460905) (lf 53332287332425) (lf 1007699)) (node (lf 119307280490633) (lf 35738356244527) (lf 12913153249393756520478) (lf 68727664902236)) (node (lf 123705863954585) (lf 954875284611965060) (lf 4353927054535982596134) (lf 3326235))) (node (node (node (lf 10000375941) (lf 139650460008506) (lf 10000375941) (lf 10000375941)) (lf 11745452195) (lf 5839151123) (lf 69826572574823)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 123709622493337) (lf 2056403)) (node (lf 119859250970779) (lf 96114251522628260181950494) (lf 436900846807679008) (lf 141304358887615)) (node (lf 1351717) (lf 3837319128084159971396) (lf 57731273498665) (lf 3227973))) (node (node (node (lf 9740205152083120300036) (lf 131955623329876) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3288719399) (lf 121510330671253) (lf 1080995317913796782)) (node (lf 47832446984211) (lf 100617327796375) (lf 1810525) (lf 7986798679)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 1859683) (lf 141304224686305)) (node (lf 56628003282983) (lf 1925325) (lf 128108608659657) (lf 3318163))) (node (node (lf 253969) (lf 1450033) (lf 8191327264458147414166) (lf 132507192074449)) (node (lf 963870386419859607) (lf 105565532897432) (lf 139103322218715) (lf 8523833403)) (node (lf 4362346527) (lf 1613893) (lf 468429893160960036) (lf 3350935)) (node (lf 819750800968704162) (lf 13758931085) (lf 16040960235) (lf 1376296)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 123709085524113) (lf 132507057823949)) (node (lf 11879587985) (lf 16174817457) (lf 5973385241) (lf 679987)) (node (lf 7969822186296669536392) (lf 35738356211743) (lf 140202833862875) (lf 17249050869)) (node (lf 123708011454617) (lf 56630687899719) (lf 131407277777063) (lf 3309861))) (node (node (node (lf 13221666949) (lf 131954281152576) (lf 13221666949) (lf 13221666949)) (lf 129204361715875) (lf 14430134419) (lf 69826438291503)) (node (lf 5704458261) (lf 12550824083) (lf 1008925627905540248) (lf 1728691)) (node (lf 6241345557) (lf 106115691372703) (lf 141302345490641) (lf 9445881521099734106334)) (node (lf 1315106069256880132) (lf 3837319128084159954952) (lf 7047274569) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 9002984002601856041108) (lf 1974385)) (node (lf 10256777044239291965458) (lf 135801968320663) (lf 6241869909) (lf 17114783959)) (node (lf 3468267126628559306774) (lf 4362584112) (lf 7181492323) (lf 1157564759124345056)) (node (lf 10846928735012546469922) (lf 5436448837) (lf 128108608430249) (lf 3285391))) (node (node (lf 1433759) (lf 35737416572945) (lf 9076798001593970114710) (lf 141303419314385)) (node (lf 13745439023113) (lf 549473243359494186) (lf 139103322218701) (lf 16980599019)) (node (lf 53330676293663) (lf 55530236715013) (lf 134706081112293) (lf 3178765)) (node (lf 1384489) (lf 1712209) (lf 9224444023324234498218) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 1008921229187940496) (lf 16175177933)) (node (lf 1204243) (lf 132503030800529) (lf 5973286937) (lf 2007267)) (node (lf 3959676955) (lf 34638576148527) (lf 140202833862815) (lf 2089087)) (node (lf 2617548835) (lf 127008023060679) (lf 8781695141208057757862) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 1400997) (lf 414379549934632980) (lf 132507192090855)) (node (lf 116558232961156) (lf 279253416822489110) (lf 6376087579) (lf 16443547861)) (node (lf 50579682525196) (lf 105015911309487) (lf 141302345441489) (lf 9445881518900173848766)) (node (lf 11342749829) (lf 7969930299079227113608) (lf 62129454227497) (lf 3260747))) (node (node (node (lf 110512261177481) (lf 131956697071716) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 47834326425623) (lf 62129722499121)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 68725987057741) (lf 16577650871)) (node (lf 10671579287) (lf 4362469408) (lf 15369789603) (lf 3187075)) (node (lf 100616656707747) (lf 6241755205) (lf 132506789159081) (lf 3187075))) (node (node (lf 3288473613) (lf 11216124826914795094032) (lf 5973401685) (lf 9445818464107209818288)) (node (lf 396334361072533512) (lf 12819325099) (lf 1826911) (lf 17114816731)) (node (lf 4362346513) (lf 11953940561512800755716) (lf 9003074085041039229092) (lf 3211535)) (node (lf 468396903785332744) (lf 53331750395921) (lf 68726792478821) (lf 1523770))))) (node (node (node (node (node (lf 286725) (lf 1835104) (lf 286725) (lf 286725)) (lf 128104447402149) (lf 12396644407632368042000) (lf 132507057873125)) (node (lf 5436088337) (lf 106114751783081) (lf 5973401673) (lf 974931)) (node (lf 101715631349911) (lf 2072769) (lf 69825498701855) (lf 68727664902236)) (node (lf 53330676293657) (lf 125907571875973) (lf 1892455) (lf 3211543))) (node (node (node (lf 10000343173) (lf 125356808634426) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 6107603027) (lf 1957999)) (node (lf 10134659219) (lf 3691405331) (lf 123709622509721) (lf 2023635)) (node (lf 120407194820755) (lf 69823216672815) (lf 436900847076180048) (lf 572024230804963390)) (node (lf 12013838499) (lf 40136939708425) (lf 62129454243941) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 139651399532616) (lf 40134926082057) (lf 40134926082057)) (lf 1941645) (lf 117112149942421) (lf 140203773485287)) (node (lf 47830836387863) (lf 4353710854812276670486) (lf 14698569883) (lf 8523800679)) (node (lf 6375612447) (lf 140200551833775) (lf 9445746397716005126304) (lf 141304358904033)) (node (lf 30239321546787) (lf 876635) (lf 62129453998121) (lf 3211615))) (node (node (node (lf 9731940485) (lf 138554572243056) (lf 9731940485) (lf 9731940485)) (lf 16040452263) (lf 4353854988144777674774) (lf 132507192107217)) (node (lf 118209782210711) (lf 101717107875993) (lf 8389369941) (lf 8389615675)) (node (lf 8191210140627843104918) (lf 12953460897) (lf 59930162274341) (lf 3285391)) (node (lf 100617059360931) (lf 15906513101) (lf 1925227) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 2064508) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 132506252353741) (lf 15906726117)) (node (lf 10805715081) (lf 11879653521) (lf 6510288981) (lf 1007667)) (node (lf 6789122479188201341064) (lf 35738356244511) (lf 12913288357932669026334) (lf 8389492828)) (node (lf 123708011454623) (lf 1026932878649892996) (lf 4353900032388126785574) (lf 3178789))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 12550758563) (lf 14430150867) (lf 62129856897071)) (node (lf 1220629) (lf 12282388643) (lf 119311307448473) (lf 2056371)) (node (lf 119859250946194) (lf 106115691405495) (lf 436899747296051232) (lf 141304358756543)) (node (lf 55528088969251) (lf 3246987285079943315464) (lf 7584161895) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 9003002018649834406084) (lf 1144046262788374702)) (node (lf 47832447049751) (lf 105015642742935) (lf 68725987057755) (lf 7986798647)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 6913040483) (lf 141304224686273)) (node (lf 56628540153895) (lf 1925339) (lf 128108608659625) (lf 3342687))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 9076798002144061571222) (lf 132507192074417)) (node (lf 963870386419851410) (lf 101717040758936) (lf 139103053766869) (lf 8255266875)) (node (lf 6509830175) (lf 46734412161093) (lf 486445941139210276) (lf 3178761)) (node (lf 1035923583082487970) (lf 15906611405) (lf 15906726115) (lf 102265856147496)))) (node (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (lf 128105521160357) (lf 132505178546321) (lf 16175177957)) (node (lf 14027071633) (lf 16174686353) (lf 6510288969) (lf 549504032302579762)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 123710025195679) (lf 17249050861)) (node (lf 123708011454609) (lf 179226167279687) (lf 128108608413863) (lf 3326245))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 14698569875) (lf 13503521126143666995246)) (node (lf 117108257235091) (lf 1499191) (lf 1794139) (lf 9224480056518695862450)) (node (lf 6241394709) (lf 140200686117047) (lf 123710025113761) (lf 9445881521099734106302)) (node (lf 11342749859) (lf 114912455614661) (lf 7047274537) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 138552827412566) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 9003002017000365523092) (lf 62129856946257)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 8389369947) (lf 17114783927)) (node (lf 10805829783) (lf 4362584096) (lf 6913024035) (lf 1157564759124213952)) (node (lf 10847144907794660253730) (lf 6241787981) (lf 132506789388489) (lf 3309935))) (node (node (lf 11678236816) (lf 62126769446953) (lf 1777753) (lf 9445818464107210014928)) (node (lf 396334361072549908) (lf 549473243359494170) (lf 139103053717709) (lf 16980599003)) (node (lf 2214797329) (lf 55531042086981) (lf 130307766132933) (lf 3195149)) (node (lf 26940786663461) (lf 53331750395977) (lf 1941613) (lf 126455112319016)))) (node (node (node (node (lf 1409392645) (lf 138550679928886) (lf 1409392645) (lf 1409392645)) (lf 8560118009301034123428) (lf 1080978823225868432) (lf 139104127590605)) (node (lf 1543675923) (lf 132504104607889) (lf 123709622509781) (lf 2007251)) (node (lf 3959644179) (lf 34638576148511) (lf 1008928926708973726) (lf 69827243663455)) (node (lf 6644080675) (lf 14362935495) (lf 9076843046387410583718) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 1400973) (lf 396363501956268052) (lf 140203907735787)) (node (lf 1237015) (lf 531458844581576742) (lf 4501428942933745877018) (lf 1040503)) (node (lf 1302559) (lf 105015911309471) (lf 123709622460577) (lf 9408965512754617893054)) (node (lf 15369314469) (lf 8560226109437932765320) (lf 7047258185) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 52232641372183) (lf 508967238281003088)) (node (lf 118208171548823) (lf 9076653869361651826838) (lf 6510321741) (lf 2056315)) (node (lf 12819095707) (lf 12953575601) (lf 15772475619) (lf 3195139)) (node (lf 127004935774371) (lf 7315497029) (lf 1080992019110461640) (lf 3219847))) (node (node (lf 2214731785) (lf 11216124835161333678096) (lf 48934106603545) (lf 9445818464106941382832)) (node (lf 88520954929301) (lf 9224227823600260169882) (lf 53332690034775) (lf 17114816699)) (node (lf 6509830161) (lf 11953940565911115702276) (lf 8707908163813707907236) (lf 3244303)) (node (lf 468400752277372936) (lf 62128917192777) (lf 68727060930661) (lf 1572928))))) (node (node (node (node (node (lf 286739) (lf 1867876) (lf 286739) (lf 286739)) (lf 101716705222823) (lf 12396716465226405969936) (lf 139104396091627)) (node (lf 5436219409) (lf 132503030849705) (lf 48934106505241) (lf 974899)) (node (lf 119307817394327) (lf 1564735) (lf 69825364451415) (lf 8389607532)) (node (lf 53330676293649) (lf 125908377247941) (lf 61029808136231) (lf 3227927))) (node (node (node (lf 11074084997) (lf 131953878499386) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 5704933395) (lf 62129856929895)) (node (lf 14161191059) (lf 3959840803) (lf 119311441666201) (lf 2023603)) (node (lf 120409073868947) (lf 69823216672799) (lf 436900847076180000) (lf 572024230268092478)) (node (lf 11476983971) (lf 44535120453641) (lf 7047274597) (lf 3350935))) (node (node (node (lf 9740061028098951421956) (lf 117661971955796) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1062946280492531852) (lf 121510599237829) (lf 140203773452463)) (node (lf 47832447000599) (lf 105015642841255) (lf 16846119067) (lf 8523800663)) (node (lf 2080595991) (lf 140200551833759) (lf 9445746397715736690848) (lf 141304358904001)) (node (lf 56627600613411) (lf 181426532859980) (lf 7047028777) (lf 3244383))) (node (node (node (lf 13758505101) (lf 139654083887216) (lf 13758505101) (lf 13758505101)) (lf 16040583343) (lf 122610110881991) (lf 132507192107185)) (node (lf 819742003801809042) (lf 106115288604825) (lf 8389369933) (lf 8523833451)) (node (lf 1318945) (lf 17248559281) (lf 486445941139456068) (lf 3293443)) (node (lf 127005875298467) (lf 14832738501) (lf 7449976939) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 2080894) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 132505178579089) (lf 16980484331)) (node (lf 11879456905) (lf 16174686377) (lf 53332287332377) (lf 811091)) (node (lf 7969714099905612644488) (lf 69823350956091) (lf 12913288357382577635358) (lf 17249050875)) (node (lf 106113677861009) (lf 1026937276964839556) (lf 4353927054535982366758) (lf 3195173))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 15771984035) (lf 14698586323) (lf 69826572574767)) (node (lf 1677893651) (lf 12282388627) (lf 123709622395033) (lf 1859795)) (node (lf 2214813717) (lf 140200686117051) (lf 123710025212113) (lf 140204310388927)) (node (lf 55528088969221) (lf 3837319124235667931144) (lf 62129454243913) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 8117540287063797563540) (lf 1144046262788341934)) (node (lf 10256632915856673923090) (lf 135802505322663) (lf 6510321755) (lf 7986667575)) (node (lf 6375596055) (lf 1581121) (lf 7181475939) (lf 141304224555201)) (node (lf 56628540137507) (lf 15705260236) (lf 132506789404873) (lf 3309933))) (node (node (lf 1302673) (lf 62125695688745) (lf 9076770979996205891734) (lf 132507191877809)) (node (lf 1253401) (lf 105565532782744) (lf 123709890928845) (lf 8255135803)) (node (lf 35736342749209) (lf 55530505183301) (lf 130307766132963) (lf 3227913)) (node (lf 1035927981531660455) (lf 14832738445) (lf 16040943843) (lf 105564391079976)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 132506252353681) (lf 139104396091597)) (node (lf 14027202705) (lf 106114751733905) (lf 53332287234073) (lf 2023669)) (node (lf 7969822190145161560200) (lf 69823350956079) (lf 140202833862871) (lf 17249050845)) (node (lf 864779649745617040) (lf 179227241021511) (lf 9076870068535266394310) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 139650862661696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 1744981) (lf 13503584177088541573166)) (node (lf 117108257235077) (lf 30239992635415) (lf 6376104027) (lf 16980549861)) (node (lf 50579682574356) (lf 140200686117039) (lf 123709890961617) (lf 9445881521099733975230)) (node (lf 125905424130211) (lf 128107668971721) (lf 57731273269289) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 9003002018649834291348) (lf 62129856946225)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 68725987057749) (lf 16577781975)) (node (lf 12819112095) (lf 35738289045536) (lf 15504023779) (lf 1157563658807279808)) (node (lf 10847144912193109418018) (lf 7315529805) (lf 132506789388457) (lf 3342703))) (node (node (lf 1187857) (lf 62125695639569) (lf 53332287348821) (lf 9445818464107210014896)) (node (lf 396330512580509704) (lf 549473243359428634) (lf 1135030266232520908) (lf 16980598971)) (node (lf 4362346521) (lf 55531042021381) (lf 130307766132901) (lf 3326221)) (node (lf 26940786647049) (lf 62127843418185) (lf 62129722712165) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 1080987069898653840) (lf 16980484325)) (node (lf 1812111379) (lf 1466419) (lf 119311441764553) (lf 2007219)) (node (lf 6107389979) (lf 69823216705591) (lf 1144037465621479582) (lf 69826438225983)) (node (lf 2886000675) (lf 15436677319) (lf 9076870068535266164902) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 126457259802696) (lf 22541666230281) (lf 22541666230281)) (lf 1450149) (lf 414379549934518292) (lf 140203907735783)) (node (lf 30238247673875) (lf 531458844581576726) (lf 14967087323) (lf 974951)) (node (lf 2214846491) (lf 140200551866551) (lf 9445746397716005191888) (lf 141304359002353)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 7047258153) (lf 3342667))) (node (node (node (lf 900803498022609028) (lf 139653278580836) (lf 900803498022609028) (lf 900803498022609028)) (lf 11745452199) (lf 4353854988144777773126) (lf 508967238281003056)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 8389402717) (lf 8523849851)) (node (lf 12819095703) (lf 17248559295) (lf 15504007331) (lf 3227907)) (node (lf 100617059377319) (lf 7315628109) (lf 1080992019110461608) (lf 1245208))) (node (node (lf 3288473609) (lf 11879702697) (lf 53332287348809) (lf 9445818463007429755056)) (node (lf 84122774184073) (lf 1581243) (lf 69825498701915) (lf 16846250171)) (node (lf 6510092321) (lf 117111747322053) (lf 9003056068993060733092) (lf 3260687)) (node (lf 468400752277356552) (lf 53331750363153) (lf 68727060930637) (lf 1638472))))) (node (node (node (node (node (lf 141839281831940) (lf 1884262) (lf 141839281831940) (lf 141839281831940)) (lf 97318121824393) (lf 12396716473473078755344) (lf 16175177963)) (node (lf 10805715085) (lf 132504104607919) (lf 5973401625) (lf 1007715)) (node (lf 119307280507017) (lf 35738356244535) (lf 69825364418591) (lf 8389607516)) (node (lf 106113677910169) (lf 125908377182341) (lf 4353927054535982596166) (lf 3277079))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (lf 1342130966160039970) (lf 6107619411) (lf 69826572574827)) (node (lf 10403111059) (lf 3959840787) (lf 123709622493385) (lf 2056419)) (node (lf 102265185853586) (lf 96114251527134608856825886) (lf 436900847076114464) (lf 572022031244836926)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 57731273498697) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 125358553464916) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3288719403) (lf 119311307415701) (lf 1144046262788374758)) (node (lf 30238650327059) (lf 105015642841239) (lf 9224371956933029675162) (lf 8523800631)) (node (lf 4228112411) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 141304358772929)) (node (lf 30239724216359) (lf 1794253) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 112159850864772) (lf 139654889193596) (lf 112159850864772) (lf 112159850864772)) (lf 8781505959783715651750) (lf 9076798002144061571270) (lf 141303419363561)) (node (lf 963857191877664914) (lf 105565532897448) (lf 123709890978005) (lf 8523833435)) (node (lf 2214846489) (lf 9445602264933327044768) (lf 486445941139456036) (lf 3326211)) (node (lf 127005875364007) (lf 15906480325) (lf 7449960547) (lf 138548666662936)))) (node (node (node (node (lf 10872832132) (lf 102266795671606) (lf 10872832132) (lf 10872832132)) (lf 128104447402121) (lf 132506252353737) (lf 139104396091621)) (node (lf 14026940553) (lf 12953460881) (lf 5973385289) (lf 811059)) (node (lf 7969822190145161576596) (lf 35738356211759) (lf 123710025195735) (lf 16980599021)) (node (lf 123705863905425) (lf 1630279) (lf 131407277777095) (lf 3227941))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 15772115115) (lf 14295916691) (lf 69826438324327)) (node (lf 1677893637) (lf 12550824099) (lf 1008925627905638600) (lf 1859763)) (node (lf 6241394715) (lf 106115691372719) (lf 123710025179345) (lf 140203773386943)) (node (lf 1315073083908046852) (lf 3837319128084159971336) (lf 62129454243881) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 7449468971) (lf 9003002018649834406036) (lf 1144045712696983726)) (node (lf 10256777031044749778962) (lf 135802505322647) (lf 68725718605909) (lf 17114783975)) (node (lf 6375858207) (lf 35738356162593) (lf 6778806307) (lf 141303419248833)) (node (lf 56628540203047) (lf 1679437) (lf 132506789404841) (lf 3211631))) (node (node (lf 1433745) (lf 62126769446959) (lf 9076798002144061472918) (lf 141303419347177)) (node (lf 18143619768341) (lf 279255615845777434) (lf 139103322218709) (lf 17114833147)) (node (lf 53328528793625) (lf 55531042054213) (lf 130307497681093) (lf 3326217)) (node (lf 1035927981531652258) (lf 8707854109071898083468) (lf 16846282987) (lf 109962437656616)))) (node (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 1080987069898653896) (lf 16980517101)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 6510288921) (lf 2056437)) (node (lf 1269787) (lf 69823350956063) (lf 123710025162911) (lf 9445872513900345131228)) (node (lf 1335331) (lf 179227241136199) (lf 9076870068535266394278) (lf 3227943))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 1450155) (lf 414379549934633028) (lf 13503584176538450182190)) (node (lf 83572884127876) (lf 34638307581975) (lf 6241869851) (lf 16980549845)) (node (lf 50579682574348) (lf 140200686117023) (lf 123709890961569) (lf 9445881521099197104318)) (node (lf 15369281699) (lf 8560262142083443769540) (lf 7584161893) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 126459138850916) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 1761367) (lf 62129856716849)) (node (lf 118207768879251) (lf 9076653869361651925142) (lf 6510321749) (lf 16577781943)) (node (lf 14966595743) (lf 35738289045536) (lf 15772459235) (lf 3162371)) (node (lf 96218610196643) (lf 5436448781) (lf 128108474212521) (lf 3252619))) (node (node (lf 1140957193) (lf 62126769446929) (lf 48934106603593) (lf 8892402629997261095088)) (node (lf 396334361072549896) (lf 549471593488007194) (lf 1135028616763703500) (lf 17114816747)) (node (lf 6509830169) (lf 11953868503918762827780) (lf 9003074085041039229124) (lf 3162383)) (node (lf 468400752277372964) (lf 62128917192781) (lf 68727060930667) (lf 1490998)))) (node (node (node (node (lf 4630683653) (lf 116560715481146) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 1728595) (lf 15906676941)) (node (lf 1812127763) (lf 3959873587) (lf 119311441764505) (lf 2056439)) (node (lf 10404369013426501148690) (lf 69823216705583) (lf 1144036915530088606) (lf 572024230805094494)) (node (lf 11208532131) (lf 15436792007) (lf 9076870067985174806694) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 131954818023496) (lf 40133852274697) (lf 40133852274697)) (lf 1351821) (lf 121510330785989) (lf 132507192058031)) (node (lf 47830433718291) (lf 531454995955236886) (lf 14832853147) (lf 974935)) (node (lf 2214846487) (lf 140200551866543) (lf 8302034753247350751392) (lf 141304359002337)) (node (lf 15369281669) (lf 8560262142083443769480) (lf 7584161865) (lf 3178833))) (node (node (node (lf 900812294115631236) (lf 131956831289446) (lf 900812294115631236) (lf 900812294115631236)) (lf 12819226795) (lf 4353854988144777773078) (lf 508967238012370992)) (node (lf 100615985488019) (lf 106115288719529) (lf 68725718556749) (lf 8389615723)) (node (lf 14966579351) (lf 141300197744817) (lf 15772442787) (lf 3252619)) (node (lf 127005338443943) (lf 14027432133) (lf 1049465172316979368) (lf 100065759117336))) (node (node (lf 5435957257) (lf 12953460911) (lf 6510288983) (lf 1007735)) (node (lf 119307280507029) (lf 16980123835) (lf 69825498701911) (lf 16846119099)) (node (lf 35736342700049) (lf 125908377215173) (lf 9003074083391570215076) (lf 3293455)) (node (lf 97318121824421) (lf 62127843385361) (lf 68726792429645) (lf 1736788))))))
set_option maxRecDepth 524288 in
private def p2479279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26464c88706942b138c4e24a138daa0e642ca4a11818a117a3bec77d00d5283e35086950afd1d6e3ad8006941b013410c4a0b8c521c82504c1cb03f1281e3118588940b13e439d4a0386de15aa466c0911199280626a870693ff15640d349fd89c6236a4fdc293050201ca4fcc22d034d27de26a88da93eb13e439147b5878a18cc3da87db0f9d27ce36c80e305ad27c606e846893df132446d49ed8dba1c0a4f5c3e107d619e24f4c6130af51e8e2838505116111be30981bb0af511a623486a308dd1e363ed878c864f0c9c3d1806a8efb1f443be49e788b6162a4f2c6bf0d8220524f1c6190cf127862108479086d277e2fd870a93bb13244e249db85ae0b5406c88f093b3077416a40b9805e02e241ec5ab0b7e20f2430c6bb10c1275e1f283e1076d275631188a493a70cc4197807291230da41db47f3912217142d887f2912322443f748c5852a23122f7c6d30e6e1cd435585ef05aa078432449d186860d1403949cf81ba044a39cc055012d1cde39c869f0e6d273638385818d1210da2bdc5810d3215ea4e5c42108c127261fd8660938f014c49a49c58dba1c1a4e1c0bb08d5270635a81bd0af126fe11581a6937b1a5434c81df0c7e165a4ddc059044126e621384fb08b926de36e87228eaf1f643ab80068f531f5c3d449b5818a03d24d9c1e11363016c110476d8fae1db24d7c4d50e1526b634f86950c2a1c5a464c2df11910fb61f6806693571b8c4d4c4dd0e0d1ef63de83c4934f17a433d49a58d46112a4d1c0c501ed082e16b820b05b9268627584c691970ff41d7426185b20b5c13088ca933f0c1c1a9499d815603e24cdc5d510b911563588450889b113434d845493331a7c16a4997884211dc4cac36f0875264e26a843893231a2421c498f818202f43af498d86de25924c5c3fb076126263488438930f031436682bc930b0e442c54983851e09fc0394981892a25b24aec49512b91de63bc806a92ff152c2c3497d839625f206bc0d7015125f614f83070d820aea4bdc29f060e0aea4bcc1e105a925de0be835892eb135c21c4973884210e24b8c5c70af125be058895c92db0fec295496b81c20b623dbc7b7078925a60ba835292cf108421b49658a9615924b1c0dd08d925861b7843c92bf037416b495d82ee256e02180f890c31af443049598b9615e24abc6ef101920d618188348203040410c49558bb219f24a9c1d905a91ee61c2857e8ec70f143b187b892a307042c54319838e0c6415d494f8d521a5c1be849d0895253612e81a50469252e021849901e921f635a86a70aae21f438b4949870615f24a3c92d037a087c2bc857d07ce009c1c449458b860fec1d7494381ba0b624a0c5550daa0e642e4859a910f1b2c443493f8b96086a49ec6c50dba23fa49dc5670d0e1c12498c4eb126124e60c6829505ca0d9a194c06b06521e8e3be87d10f4524de2fd8704926b06f410f4933870a112a498c42d08a524be2aa837f0b9215f2496c6b9037a0e1c2be492b8c0a19ca494c6390ab61652493c0d900e524960b2835292470c4c1a8492189921c1a142c28500e5237e30185570aed1ece05a845080a301441c083bc85371bbc46f428785360a1c03947598eb21ecc1e2491f8a96159a48ec39f0ba20e6a48dc6dd0e09179e2f285e70ac92466210845e8e4f0eb403f83a88e4b1c9c33f8724922f1ba417849158d0a1a2c391491384c6096c11049118d8e0c7415e490f8d161c1a486c37f0aed242e1cc847092131ed41e24907853e0c1c17949058da60b5a1a0c33f068201ca481c73f0a2a1b4439a4901863a20d247fc4ff0e4523f619e82d691f7077419c82d291f31ab422744b7897212dc29348f7881e12b42a348f5866a0cdc03948f38442067c11148f183ba01ca477c28d0376088a476c1b5043d23ae2aa857691d318742bc48e7851a185c33e48e587ce0f9438b48e383c2087a470c6ef0e2d237e31e87328f5f1f443d748dd87321b5423648db8dc61c1a46cc6b906fe15f246bc1d905560b6246ac1d90431234e2a585a50ad123260ee88c9065e234635282da919f076415582d2919b0964465c15500e5232619782d2918f0a0c0ee8220918b0a0c03948c3885a113a45dc6b90d5a156445d8450918311e4210843a917f1b4423548bd895602cc088479d8fb61e7245dc0b3001d22e621780a8916f0a5c33a48b5852e19ea459c31d0e4522c603583c50ef21f6c3da48af885611b2456c4d702fa1492455c5550b96165a454c159014e0392453c17506b1229627c871e914710ac23548a182b6131a44fc1cb0b1122762438838913710ac23348998be61c1244bc0b3085e113a44ac4e30e0d224e1798707025e0d4a448c5b3107919ae134866b0cca07dc0d48578911f01ac02487770fb21daa446c6cb0b121a3c15f47818f621da603587690f01222e26e8524911306940f7488783960aea439c6cb10e5221630985789107060c1a94881860e21fe0be8352886710cc359475f800e01ac3ad87db0ef11d76003875f0eb921f627484f1079921ee036806f068d21e600383c50eba1f5c3db48778dc61c1213cc06b04f21ddc3ec87a090eb173c0f0822090e7072c2c4868f057521c60e7862b0b1121be22f8691057921b61fb84db0a5521ae26684fb0a4921a623f84970fc9217e1bf844a90af217c42b85ab10b1217e2db85a510bd) (ReplayFast.packedGroup 6 0x274c03980d905b52d8606a88bc96bf037436c849f115d2cee2698b3a95bf1b5c56f4b5d8bf6246a471c2e311c52d6e05a800e96b30b8c06c811296af04540a9811096ab0934124858885371cf4367829a91cf1d244734b538b8e2d462aa8b4f8d6a15da5a6c6390ab6284a599cb330e092b6e1cc8ada921b1ae44864b4b80fe01ec2944b498f1611725a3c39108b92d163e1850a8ebf071c0e1875e96831b2c062848507222d025a1c68f0b152d0615f86918d22118259fc39113950ade15b80f6967b132c59dc6e10e0d2ce6383870507ba132c3db4b3786a20d64576830f030a22c259ac271030a0d6227dc50109f622c2599c6870ac92cc618a831711612cbe2fb8b2e944f09bc51388b1165f1b7c3824b2d8c5a189c4584b2b804600bc10f4b29804e00cc10f4b2782ee222a394c72904ca0d22592c1c10b192c8602083ff16412c8e2d6862b0cbd2c862d68391075d1cae06e896308d21ac439582d6963f168c361862912fd28662d18a18963b1a1c3814b1b87f614a2236c0ab08a10396236846702be028c0724b1994161a1c2c34b1787221632580cb010aed2c3e3728b0e962b108422e4b13862a09bc1ab4b118856112a587c6e711612c3601b83ae961702ec2344b098d1a161a583c0b508a2009c0884b0587021eca1fbc40107ed12060628481130e1a4422f4b038cfa19cc12d864e960300cc1c44aff82fa149a57ec3910b0d170e1fd85c30cbd2bee0ab851e95f309cc51d4af78aaa166a57ac0bb09f2287a579c6b1089d2bc64ab8a9695df12ac2284aed86222bae0b8835295d31d6c3d58392850b0a641424ae782a60392572c44b15c7113c018838a95c31a2c3904adf85c2274c16a82d703ce249a56ec427085221e256dc6d901ba22ba119c233034d2b661558ad7855a003a56ac2a105461d6a206c0c505810a4e149840d13c52b4e35c837f0afa2b4634c86ad08a12b3e0e581fa959b0c4c363872295971b1427f871e9593098c0f44ac7899e1c1a4b9c47b12e52b1614f831d110d2b0e311871e958302c455fc4e313212af60588438827b0c2c09e83529577094c12681f6957306c40fc413d827a0bca55bc24d0f692ad62a6856486330a7c18c4a99853e030454c478b8d1a162a3abc7570f152ace31d86f70e61153e3db854f0eb90ade15b81fa956309ac18a8350955f13544e247cd863a1c82300c601078a1f32556c08101f105fe0bf8358955705bc06080f69553010c1d64aa7893220da482c33312092a9602183ae954717f43814a818a9e2a02485c30506a51e8636a890a84f71e8413d4aa1857628cc15e478b8f1606c254fc5590afd2a7601c81ad03f905b60b68352953707f40cc81fa83ab07540fd4a9986360af254bc6b50c1e1c5a547ca91151d2a5601e817301f12a4e31083cc9523186c1e64a8f90b218541e64a6f8c2e29ba546c6bf12312a2e37886f307992a2618187fa950f060c1ac4a858d821fda541c30310392a060d5856694ff052c0794a73807a29ca53ec17b0a5529ee1868a7984e60d4253bc27312ed005e0fb801703f529d602181f894e705fc07c4a7182ea299a537c61d10b11f5e3d483788f4f09b4128825503ee158c32e47678f7a1d643b387a7054a1f5c1bc4a6d807200840fe4a6b88720f6421d44bb884604742688a5d097529a652e850894cf09cc1ac4a6582da0c2c1a94a6384d60c241a84a61901a1d043fd4a5f8f8614220a1c6e90286294c0794a5d884612d421c4a538dd2053452941438282050c3914a5b8dd20c7c3168720948b0c345224a598382285a52bc6290d861c7a52ac5f50a9a159a529c3210e4529461868968949f0c5418b8764949b10143ac87be94971ba418688fe949302ec07a49758bd21922246c48d016225d2523c6e911fd29163748a0a94870dbc2b44a41871e0ea247fc6c511fd282e3618a0a872b1d943bf8394947f152c2c54a3d807a060407c4a3b8086170c0fe47898f121f2a1fbc3f7116128e627c8a37871e11a24a2c6ad08cd12560218495128928ce0e38a32946b1f1c2844a338386263a518c781072d28be2be857907ce0e22516c6c7057528ae26e817d026928a634b86a9089d289e13785f71161289620a87430cf923e634c88f8944702cc06a87c9021623ec02a8072913b1bfc26347e58fca22743f047e5890612643f24a21892e124c3f04a1f88d211ac36a839c93431ae42ab86b290bf1ae442f40d78166035a484c3eb07ce114a3edc04d012d1f662a686928faf153c34947d18d7215fa3e4c2b1085e034c09080a88f771c2c38284d309ca1b7c3db459d8d3a1ac422945998b321a842ce4125824a003a3d6c49312d91e9637989a08ecf1e943b3479b8f4a1e6a3c9c7a50f251e263d287888eeb1e943ba476f8f4a1dba1e2c7c9078901ae3e4806a800f1f2400347618fa21d823cbc7d70f2d1e3e3eb878e8f0b1f5c3c2477f8fae1eb23bdc7db12111d6e3ed875a8ee71f6c3b947778fb21dda1e2c7bb078901ae3bf806a8eef1ddc03547658ef601aa003c765000d1d863b080068ecf1d9c00349db85c6276a4b7c48912dd287623c897290e31b2c43849a1885a2682028c4ab00a1247e2d2891e91f70aa447d4911853e2442477c5d511dd231e16f88c6937b173c4de492f8d7224ba498c6b71261222612e888894370ccc3a28366943318a450bc54b0b11)) (q (ReplayFast.packedGroup 6 0x31fe1bf85d3076d31f623f880081171b6406e8111021e022c1304bb38d722eca63dc7f918f30c0440547cf8f9e18d204dc4290136118263bc1990b1531d60d9821918e709f4145807297472e8c4044c7183ba086260ec45d0d121a343918c1d0b1531be47882d288e3107c34489f508e11c6e343871b0b1131b6027800e98d71e1c0664a4f9562293a634ca4b0ff1319e30e8a9e98bb317443f4a8d89fe2a32632ca0d001d0ff663087fa82f705ec1fe4c6198c2200a527cc6306b20d4c1388a4e98c705a40bc876498c331845d4880c98c3203462fc17d06a60c0462ec30d0ff10f961f28c5c8a3b14742384b738dae2dca62eca910c1e0e24019897097bb166c2cc855b17b931062ae8c4097bf2f7c4064c5b860a21fa583c0dd093e2c1c00749478d3a1abc0f0894715b1316606e849f16de2b6262bc0310af931561b4867718a70fc41d447b38d721eca628c041075d2cae17181e116562b6416c4c4f85c6078416947b3870e1eca16dc1e105b531360f082db0441312e1c381bf0fa1061e0c6818700e523a635a81bb11d13126187826f06a1280633f8a00988f0a1443a4c358c8a30d2622c0950ce9310e30e857e988307942cd4c3f93a2276a476c1d911d930f6182862309f21cda025c04b022930ee02b8072987309cc2e14b2b809e0b8c0f082d305b22e4c59588cd0215251e2e58946986f013c5b78111119a00bc10c4ab78bca2ada553c491154d30d62cf891d0b2d30ce2e7863d0b31251625085d1073225142cd4a39817628e25c9c1e117262b624d0c6f7134130c62e58555125a2b643594c2f985e21642dd883e985f16fc2db883a985b30a42be4a49949211c2615c30310cd30a61c283cc984f1564359461f870a187c2bd48fd855223f2612c0a3016d308e32080729843052c07b4c1f8aaa06ec2be4c1d8382306e18282d283d3067c0f44c1989e60f3221fc6ad087e15fa60bc52b096a1432442c1bb0aaa2212607c42b181d30562aa86131219304e0dc821d004e008c2264ba58b962e92608c44b0062113a5d2c55516d2251c5d2408f811e02541104bc18ab61bf45e04c0f893a217a537ca6f0c26218a606c67f126d302e1bf844c981314941e9852886d70dac21b4c07818a271a602c30706a105fe13b817e980701fc32f4a7d880229f25e3c5fd178d30062fe870a97ff17f4272870a97fb05ec2944bfb82ee14925fcc68914ad06960d281e897ef02ec2314bf58d5211c25f9c0d505b12fc6343858892bf1b644af4bef810a22c25f6c1850ed12fae26a8be986de27325f3c1cb0571116634984590b152f9624f889a97c706a448f4be18db2226a1a5c719069502f615180bd057d28b614f8a2c8583095c0f642b985821a1415c4bdf8d8a2002340c68f0d020aea5eec25b0c9526fe0ed89be97b720245ecc2730fd11ee60db861f0f712f5e305861f07992f564048a0b100d15ae2fd856a919701044654a2d863a28b227ec6e709fa1c7c329852297a7107c21c4b858d562e121f1c67b07c619d25e8c72304aa1c7a5e7c03d01ed2f3603587d28c07180c2bc4bcb8efa1e1c068481790ba0c4c40b4bc98bfe2f1e26c870a978b245444349bf855e15740d989be9787186430383cc978308bc30386390be12efe35c8ad10aed2ef62db865e9743255c584c6b709d61c5a513c2e500aa042a119c55f04651e9e13b8a268b7316e43d3486f8d9a21ba240c6cd09011036366840c89771bb425d4a2385c6288a4e3c6c91611251e4e3894680bb0b7c02e4ac78dc22b1a506c28b1419231e35288c6931b169c4c640538bae014a5c6c5d717192e163a28b84972f1b4c5cb49638db2258a4b8c55512e108ce1578232951b11e454640d78862035a4b5c6d912d52d4e36c8ba0969b17345a64a918c1e2d4a304c60915211f2605987c897771a7c350825f04ca17c2521c54b0b4e290a5dcc6950d4228ba5dbcb5701d52ed6045805e97670dfc2284bb187e214aa5a0c1cb16812ebe3e5850a97471ff45d18800975b16b41c88b09961211825d5c6a10d2a15e257bc1e10dae2bda506c1b91419271e2eb89c697532dac4054ba78606202a57bc5cb15ed231e35882c908e1017646381dd05060174012821a80bb01bc02e88c693e7274c4f98072974b023402e821e974716b43148b66947f169c51f4ba18862038423843fd87fa14a24c2c5a70a9626125cfc36d06e221e25cec2d902ba0b52384c4e30e112e6e228844f07ca0e2a5ccc17709ba14aa5cbc1dd06860b525cac6c90d0e162a5c9c21b004a0882026c28b009a2e460dc822292a70aac4a94b778d5a114a3c5c78b08c1014e02983830775029e0538b768e5307842cb82d505b205743944b8f8d860c543188720971b014c5c5c1bd04452e2636e8a0a880b1efc2024b8787ce0e325c2c3350c821cca2d1c5fb0a96168c2b34b838cae162250cc6c314312df615689d316fa01ca5c0c5e90c9d2dfe2a585a30b112df606f82d696f7016c1114b7980b2088a5bbc15901cd2dd628886f90e692dce15581e505b12dc602f811296df043c01181128b27164c1ce4b6d804e0e324b9c4e312e5023610d808d043d2dae36e89a892d70ab44b54b69837a23460da800e85a723441694b6787221b1427f85870d0e1c7a4c9c9930d1228025b2c6df0bf21c125b1c43b0d1a15922a7c54d0a9d0b6e17282950506) (q (ReplayFast.packedGroup 6 0x7d400383c28877201c1cc88008787322c35d835106a605e40b48c9b04f1031e0fa87f6800f318435d85bd0a420d5c3fb88e7000e1c84392868b0d0e1b9c15e82bb0ad205340e3877d0f8e264c284400787861aec2de835719161a2c34386e5057a0aec2b481c7038618cc3ea87d30ed2031c00343c38d76148439185bd06ae322c558835302d21df403587790f8e1f4c31983c30a9a14242b4843a91cf1aec150443b95aa264a0fac8050fba33346788c6119e607d43f4843b0ffa103c2ec88e688770d441a9836f091e1fa417186bb191605940bc8169132e200425180dd04f2043c12680ab08761c820fac8f70e92148435d87fd06a2281c135836f091e0d5c2de8c8b06a6293c0b4877f132e0e5c1d483ad080e07d41ea8a02932f0dbc4cb813313c1281e0f885830bbe281a47bc40f095a1d241a8835304d2059447b854509d213e43928623193e19e2503c2690a9616f44c68a430be607cc503867499e7322c4044cf1861a1fe41808ccd0ffd33be26f8600890313fc2404ced889633ae1be83cc880b30242028528938713e44e14ce9807e0eba55bc91b138a0f7425a8ab68f7f12cc61444078eee1efc2034ce78c2215da672c6ff0d6532ae37f8c2899271794488c5510b0d1a4606286908f6b1ba43da89108d231a444c34ae18bfe2cc2301c4b5084e117215cc0c515c2324c15c43e78aae180a12ec25d07160f9c1224ad386fe175c46c8cab15a5338e3a48a9699870e1c6614ce184e2334a661c0b5089932a62aa85c712e215dc5648c6b8066003a3b0c76118d5327635486fd0dfe30a42254c99807632a2025c0b500952e6e02d804f173532562ff85648fcf214c06e87e699170a9c5e5ccd912d12de636b81e105b9027e0a2809f17952b863638ae1130d0a9e35d82a696c730ec1dc49458d6a2012153c2a719ae33641a98c490ff225141538cd918c61e5c52289b3853e1ba45bc8a2c928b336453c42a7854e1fda455c62d038e32620a4c149028a245415e483d8b963382341c5a10b5616dc67142a78fba322c1718651199a335c66c8c61069a0d4413482a70b4226cc0dd8ccb04461a0c02d883c854f194463087f90dd21c843918bd50c46195427c86d703c222ac40282a7091e0dbc5b142a78ffa0a9c4a28800991733645eccbd906a12c2e3658b0a8d071b5c3414c4d8dae3132501c5bb14052fae35c8bea96571b5c59545a98d9616a261fc6d3187d319e0db8c668f731ae43dc49938d9a3252394c48b13250a8e36282a288fb1b2423e46838b961ca2238c68308e1313616f8c4c98631b0c6454b198d862c625f5c6d718612c1e2158b069657172c5954bad89122faa395c6c917591c6e36c872a8cff19fc38d45a98b52327216dc6d705b5251636a8944990b1b246614b0589562c12620c059190930be364898495b7127456d443f8d3610fa442c5c71109307e2e58c1e982b171c60a4a27831a289a3dcc5590f7110c636c843091fb1b4c47e4ac98dae3102537c56114dd09761f48ac8834b09740d249b385c6168442b89b3185d338e402880719c315544744cdf80aa086266ec5c103f5336e32e865f07aa100a66cc30d0ff2335e1808ccc99ab09dc669c17906b1334656a82bc999f05d405880f2999b28544054cb789be32da4a1c6d91285332e30e887d11d12fb630583cc83ab2a6c0ea4b7985e206740e94767808607ea313c5d9050a2de403942a78dd2108423c87210e462d8c313850506e60dd43b382a702360bca5b1c56516c61a3c3468bed05e5332602a8114998f1ad43a485d50c1e21f42bb44e189c20dcc21b4cc5894627c2661c42108ee2d1a1b5c4210f4611dc1b54cc197ee16c41c8871d0b1925e636b897898c31c646304cbf805a0e2265ec6130cf910c621880e108d532ee02185c503f932e62fc8702996f17fc3814bb1976219e221dc68908750eae1d583b10b620e5a65ac3010ff122464488436996709442c447298aaa251c394476f8ede1f02658c1c1006e0872657c7a906ed0f9654b83e5152132b62ab8578995702d445d4ca980821d7a58cc6291631329e0d981db043927064e0838895c72b8c5884ca587ae01824bfc5a512fd2d26042852a95eb06ec5d542a1862616cc15182a088fb11f42da839116911ed657a872287f30fdc31987b50faa0fe43b44ca389d630a2650c9dd089d322e3148c8a884b108421280ce81b7036c2344433856210ca64fc60515252c2e0e585b30b1a22341c78b0a993b072c50b4c9b8492093464ccae10575270e35289c28ad306b42b449c3853a1ac44e182bc992f005c0234c9184a60aea5f6c131086d0d5e138817906ad2f160b88bec959300b41c549e78b3616540cf8ac88547072c2d98bc517ce1a044f342a18626072c4438bc517ce21cc15082a3029a18c406787830f0e32443ad4c9585760af4064875e9927188c0e085988ad30dd42b4480f86260c344074c918efa09c400b4c8f973600cc2284c8d94862172633c6b518cd322e2c4868714ad321e1fd8c8697f32fe422f48bd917a2d6a471c5cb16d2238a1dec05b06fe175c1de4c898bb22022642c5d91909307602d82e30bae23b41df83bd0706003c56c80d50226024c1304bf78b620e445fb8c1c990f135c2914c8588260efa60cc4eb1831089611281a69907052c22f455d8aba201a62ecc5d06022ea2640c4930ff9) (ReplayFast.packedGroup 6 0x2b6c4034b7396e6201a16dc2db100d251e4a3880697272e4c4034885910a201a623cc47100d21862c18860989b313c40348eb91d6201a5f5cbeb100d307e60f880695932b244034c15989a201a595cb2b100d0b062c182c097ab30544034ba5974a201a5e0cbc1100d1e863d08806969b160c5ea49bf937e201a581c5831605284e509880695bf2d34403497192e2201a14dc29b100d2a465488806937b2b7c4034941937a201a3f9c5830fe524be4978806927f24fc40348dd9282201a444c8dd100d079e0f3880683bf077c40341db83b6201a0f2c1e5100d0e661cc88068c7f18fc40345918b22201a322c645100d190e32188068c7318e440341e183c2201a2c7c58f100d1b3e36788068dab1b5440345cf8b9e201a2e5c5cb100d17462e888068bbf160c2ef46d78dae201a2e4c5c9100d17362e6880690eb160c44441ed8b0607b20f5c58303d519262c1864883df160c0f7459f8b3e201a2ccc599100d165e2cb88068b37166c40345958b2a201a323c5830c8d215e2c188568c7b18f4403464d8b0619322adc55b100d15562aa8806873f160c1cf464f8b06193a2eec5830bb9176e2c185da873b160c1ce45e190ea201a2e3c5c7100d133e2c185e088fb124423e4423899e108a65cc13301ed28260218a08995b247c0108564939f016c06e89cf1192061a224c30714f111162228449022901ee03d83ae8cc306fc2bf4401880209d43304cab9462125264dc5fb192b13743854c43892625b60be896c970b06ec62148d5836a2352082c187020a23221dec4ab07792cb602d82e504452c565968b150cb9273e25289ce9703104c03785d90cf62e0430d4a1b85be0a5c3a28a1b0da624e40c38b85187d2e2e0278b8a928b07644a24c938e7a2382455c6e109961c0a191c323115522ce37488b2915322a42344bcf82e62f3a641c4e31439308605d894a818f006406348f7885a110c47b4a87950e21fa54fc2e30556076466f8c3e91271b8c183829f112526e65eb8a9e91ef1ae435688f688fb1af42d88391184100ee2e286bf03960e4423e8a4f13721634280868f0aa6154434082bf04aa032401d4b7197ae1f4226fc47909bd25662aa8958917b016c24f82e30db2037446b88bd02210fa601683e90719232e2e78b9312f10fce13682750ef900ee46588b10ef20fcc3ad803b075d2b765b78b70885310a42138add173e3252067c2bf0576052c0674c7598922ffc3d3831116a11e9e5978b3b17fe22c43d38cd2934b1a544d24ae781f6028c57348d195a6175c49688d098c31afc4004c3d8bd20f325fcc6c517f130d631581c90b1930ce13a81fa98470c743da47cd8dd21f3212fc73304be17c2549c60d15251196232839a8ecf16d43b34c21818a142c4e38c3d08c5300637e8caa97df09d413688b0979b1b7c65c4bcb861a2ada5dbc6fd0d652ade36e86bb136e1c841a8891b0caa2ada5bbc4ff08c52dd6382870707ba324c3004225853e0aec17881c104492446312891096a32cec1a8835302d21e9a59ccb770fa1093e18f82f1049e1c821cac45f08ba032c1ca4b158e3e1c941258b0e847708ec17d4b0183b231d2570c5d519792a1e0c1849709ba2a1c1258b3b0e161c1c593852b07aa1b7c0a78bee95ab1b746708b3b15c21c12560cbb702212a3e0ef8c34827b1b8c178813d06a2091c13c4a7f833e068c16a43fd831e061c1fe4a4f8d7e0e442d8858a948705046104a2587b2159231acbcd0c6905b6188816c940f0a7c18389869407184433e49c18c1632b24cbc6ab0e7525b626e896c932717640dd837f13d125ce6148ce692ab07846194945836a086a481c7b70dc22ce247bcbd70afd23964a2880a90fb02c44b94691878224741dc461b8826255200cc175003115363048a8f0c0a2162285c6cd0d2112360aa834680b301641dd447b958e1a1c2a585510e0e33bc38243c3829a142a00cc35300322f2c406420d91ca186c5a8420585da0b5a04fc6231409006604f8421003212344014019813e0f0c35f88f70fee1b4c5e5895708f61084182834d01da1cfc5ba87350e6613e422f80bb003220242a6863b10fa0f3434e861505ae0b74176820d040a289200cc6bf084211ec0588c8302ea05fc26f88a7049603e446083a30032299c447487d8e7e18ec43e83cc91ef027c062847b199d027e248809f100121f630a84f111c1027e5e583c312ae21f41838309060a240c401809f060a2f2c4ab890310061b44404873d11cf1cd43eac4f91159108e2118438813f02c40c1897701e609dc04f87d487870f0c405487d878631ea3eac4d7026918ce0a08a7e8ad327f43fc454d8e861cd43998519184507d614281f489bf1afc58a43c389222b021b5c5ff0e150a8626f8c00849b0c0452887f883eb016404b412f87d232fa063cc8b018e2022096c12f025a10e2063ccd90d76031c0fa8007199a183c630874919ae1f743fe87f90dd21c843918ab119c20d4431184f904d219d433c85c708160e744038a8b054218bc67187f7099233141b58800847b2c042bc40c7991620240fa8ccd0d76322c0038c61018e08f43f5830d0dd21c841a88353049a02040b48278847b1d242ea8cca818f1bd467184f10fd2183c3a4887d018d07d66668c8b000e318440486b50c1e1d2420785d310fa19f411e8578818f331c2ea89c0800f1ffc40280c719e2)))) (q (q (ReplayFast.packedGroup 6 0xaec129868908ba16141fc8bfc946b1d3c0c88366946709c456747638ec628d245bc7630f8d1d7e3a788b68713102c1c44173838605cc51980ad01ee059c3af49d9807a30ca4c6c05b108523662eb88d88ca71b644e989d913e514ee3a7853a8bcf0e442a5836f190a272c6178587131a1c9c1d4814d04a6179c32986348783176420783c09a7b0ff4039443d89c610f269dc2530c691f3e3bd87ce9a731adc277871691c72cac06a88e29a6f16c457e43df8aee0f7c3394d358dba1c1c4d484c9082a27d42a14d338a2233ba698c18b0a2e1512697c4f10e2d34b624184ff164934ae1c7859e9a53299c53c814106121e9a693c63f0c7a0d22575c30b15d5349628a84669a4703144464d2193f619e268fc18b032601ca68ec0a3152d346e20783be9a3310542a24d1780de106229dc4150a76332a628c39118a104f66028353010204f2680c5d91a01345636885150e690e661ee839891bb2d9456a44a589d211a627883cc8733179430041e7895a037446e839908d2079c2524add80da2b7202bc0dd05c206440898ca900ae274c4af4c358e9e064c0c58c34985b1ae41f38c2c983710b4273885e95bf10ac36a83991836173456f47af8f5e1f1a677c6cf19dd341636a842b1a09344e1bb8d0b8f521eda652c4ed169f139c1e64013802632923b0c6230b291c3e20585468e1b2bdc0f0896b073515d627c8b530fed028e18180a2828b05143b040a38ff6028c4ab8213818e1ffa051c6f30de21a9c35a8c290426028c3f48a8b0e1e15d44ab86f50db61c3435d83030ff61fe41868a7906a61c841a888090c4609a433c817d08151c3e37886f318521a9c38740a38de21bcc61486a701461c3e3878b4e81471bc43798c290d4e1ad405182138e1e15fa051c5d50b9606f40da82030426028c2798a8a81471bc43798c2912ae1bd434f86a90d561ad422987f91012003c31480a305b21f343fb42b58d1e0ad42c5466588220ee2262c6651a15130e26184c50d65344628687c50f861dfc3bd83931221343e25189f09a1b10440c985449a17146439b44a5894a145c0398c3b08220efa56fc40f094e143c1cc8adf19d60eda684c191021d2b8e2158ae29a0f102c276853c921b17242aa890c9a0b0e6460d4d038a82024c29e4ab38da214545594d01881e19f267fc6bb0e3d33ee28a8730998314f42a38157032630d603982870c7e19ea60cc4ad0322151a5fbc6c31981159e2fd85668f6b1b1c3da49b3863a26ca592c6c317ed1b363618b24872b1b341ca424f8dd2093a60ac6e3126d2dde3648cfa941316d450443238d8e0c8a4b9c3c712e50526363814882030b9408045e185ca1782569c4ab15a52d1e3648b468b5f16bc61a46c58d8a2dda0fac06d03e926c62ec89b0939f0b9460a47cd8d8e1f32459c6c71165200e17089ce8ea3129c60c43fd80de0ff2237c5d508dd148629087508ea714843a944af8a4212ba27ac52109e912c629084b08eab14843aa44198a42106220ec5210839105e29084168a37148428d45458a8a200a29fc53f1005150e2a188028a831504401453d8a7a200a2a3c5471005063e0c788028327064c40141898312200a0c5c18b1005143e287880289d313a440144e789ce200a29bc537100506460c888028937126c40144a38946200a250c4a1100512b625688028a5f14bc40145358a6a200a29dc53b1005105620a88028a6714cc40145398a72200a208c4111005103e20788028a5b14b440145178a2e200a298c5311005146628c88028a27144c40145118a22200a28ac5151005102e205880289db13b440144f189e2200a204c40910051d0e3a188028e9f1d3c40144a98952200a277c4ef10051d263a488028e7f1cfc40147478e8e200a3a6c74d1005129e2538802925718e44954bbd84e62ef260cc6a90de21bcc60c459b8daa0e642cd49598d7206ec4ac4aa58b8a2a9267ec0c508c526c614b89b0954b12645524cfb89062d1a112c31d044933e61bf84ab117533361c7859a8203061c0ee81011191178666685e099931b541cc80e4995f0b8c06a88fc96f717645bd494d929a09125f9c2ad17e5159e2db87050d0e15942b3870b17fe1eec01084e3195d25262eb8948982b0634664425784ae07a25cac5d100b630524aac2e312aa311c02d839a8b5b16b41c88b9495a70dfc35c8ad3077a06d40de839f001e10ac67bc0b308a133d62ac800e93630b944d84cf38aaa1aca56ec0d915b933c6307897099df18f43984ced8b9e1662444c49d1111306635b8c1919d9339e14b867899c701540894cdf8e2a0d9a468c4ab11a133660c3811282e703e407a8173131d15762ae86d705561aca66bc8bd073a2d7a669c30b199f05a41a94ccd919601544e94ccb93a60d9a50dc33314350d7e172835f118a2e0606c82d2964b18a42d58391164a2e02663c2e312f1331636b82dc997f10ac36a86b299532b6406e82e116dd306e24e84668a3b1b644b180dd0946147202cc5d9082601625c0c3910b6218a439580bb18362c62547c5cf0dae07842cd45838b062e02403ca8f100d25664ac88069197232c40349758b0625d24aac955100d08361068806925324a440342b98572201a5bccb79100d329e654880692f325e44034af795ee201a41ec83d100d313e653880687cb0f944034bdd97ba201a471c8e3100d279e4f3880695b7) (ReplayFast.packedGroup 6 0xe842d88483078602ec482811316de0154107800f13a6276c059884d1772179c42e43c389060e442d881078d7a1e2a014c18d0d7a03fc1af81dd088a07041718029020e02ec06c80fd118a088c2d083c30722120c3c543c386be077408380ff088a03540ec800f016a03fc1af81dd088a041c07e82e301b2231411185a1030e01cc16880d5031a00a422b839f0e3207640e083c3106e003c60e8b7b046b00c411a43c381761af405580ed08f224645468a1d09f21d34264853f0822320c29c410781fe0d7c0ee818705c6044c02d87fd06be07740c382e301fe044c02a89d300b600a438c818d088a076410a8483078634b43a781070d9a245442440298e3200a407f835f03ba11140c381d9038208540c682e30a42044c5ac80d501ba0b444628073073e20e40078b2d1882307401885a1046b0ee411a84108a430b8c02d80550ca620e2014c719031a03fc1af81dd088a061c0ec81c1042a0b8c1d0802902262dbc02a820f13a6194c4ed800f0d421a540598a2f108a2854429874b054100a60c685b107421af407f835f03ba1114055818703b2070417180ed01aa036406e80fd118a01cc0078223016a00c401488450fb6123c33885db10a22afc31485390b121c4438985490afd11160c382e3139e249c087435f842a0b8c1af8219009e01544e989db0d420b4c06a80d900e6003c11481a6882f105c420874b0e9a20fc23f84ff17f1105e24183c31a5a1d3c2f043c39a5a1d321b2cc5717710b2648a84ae85432144150885481ff063410a82e306ca0d744af80ff00b612ac2568b2d16f6175c10c85a1038208d43a082c905b321244238c9b10950b2626b8809100a277c4054235869a1484530823510a20a8650c884e846b13fc618880881ff0854171835d12be0d9423980ff086a12bc3a38109946a1d340838843142a2102083c2e312be063435e85e1142a2b1c42a8865190a0e441508b2f0ef6272c3e183c281ff0b8c1b2818d020a03fc08480d501b2041c10c822303ba07642ed80730ce21ce4031800e821303fc10a82e306ba257c1b2818d021208d42578a350e9a0b6211ac2e306ba233c48a84a906ba0b8c16981c1042a0b5c3518695120a233c464895f06ca063408284730216289c01b804f001e08d466f874b08a6215c1b482c907db20fc41d8a1910850b261d883ad07f62ea211ac0730f920b24229838b04ba0f2411a42c980e60b241f683c9129904261ae821505c60b5c3518695119e232407f895f06ca063438982d9146a19bc2578223009e0154084807312120e2c229800f059302a409184f481ff0d741b28215031a0b8c07f822300aa041c4ed8bab0e26184c16c40ff842a0b8c1ae895f020a06342ea841701fe0b5c16982d9141e083c3a6810b088e12ba07fc4170baa0854171835d12be0d940828473031a035406c810701fe086446a81c103ba0b442228837109212bc42287470b5a0b24426444589521ae42b684450afe146c66f86a70aae1484324873a8a3712f428d456d9672003a29cc0bb0d7a1f9c4208391149e1a3423044178baa0854171835d12be0d940c685f30e2615c42b682d901b2041c07f8219038207741688975082e12a429085390d521bdc37c8909079914e6359873b085a146a20bc84b106e212442285ad0e090b664af8473120a0b4c29081c10952213442588371092211436e82c997ee282a10ac18d05c61abc34e86a50d560ab415482ab042a0a2410c82230202077416482c506ce044c08582d9082e175c2ea857f0be625d4389853917261c143718b5b103d14e638984730a72128c3a380ab157e1786431886710821b3442945398e2602ac23985210e7613e43948863190e210220bc18d05c617841548417015614e43948b950e96202a5cac3030a4114e615482ab082e0ab429c830317272d6c42545e1946a12b42ed4539801e02d45b5884c882f06343a287470e82176c25582db103e26ac42542db81561ca440542d980622b6210ac2ad055631b20c6c2e303c20b6c0c68219009e015456c89bc831b0b6c171818d00aa08545c989bc831b06cc0f082e3031a1b5c16c82c781aa34fa0c6cd41031a0b8c15682ab058e037429c42c785560ab46a0818d05c6105c16385399a4a042a20bc2ad055631ac6a0818d05b617845ca82e3189a24e411f8739082e349408a441781fe14e4257841707c216726a0c9bd055a0aac69fc1b9001d3496017800e99330b8c10c810100aa332a619c1b904312ff624d842b0da234925d4c39110a12ce635c81bd070e2ce21d4c3db07aa0ea245ec18f031201ca1dec05b117a0ef41cf88e2961f10bc0074acf803210d44ab80a3000d2a0e34a83418e621cd44e8834104ca12324a4c18f0822151248ac0b316b5208e28f85428f33129c20785468ed70f1c205854302c2147a373c29f063a261a372c4a909de225a2ccc313156d1616207867289030c4c41982fd104d000e0018ba885070a0c0c3445d837a25221fcc303105d0e562aa857884f71ddc13d400380060c4c18e8a8305fe1fea0e9c2ff104501163ff87dd0fd21ff41de88048007120427f847f0d8221bc47f8725122a032c06486890dce1b9431182bb08ba0704129838f0b0a16641fc85a10a462b3c3bb806b072a2c3c3b5879907b20ec464c80450006074a567c4ff0d8211fc47f86e70e4a1b9443780cb122a)) (q (ReplayFast.packedGroup 6 0x34b4646420f951a210a08cc4150a8d041617180290202064408a820901aa00ac05cc4350171040605282e3049e2314110818d0052046408084ad05b5040605282e30592042406a824f119201cc08288c5044200ac21a8029095e0ed408041198592042417180d5014a0b4c0158435136212bc08c4203951a20320ffc4150bb5042610a800e814b00a40ec82c702120b3419583330662274c18282e303ba061c0898029040200bc0ff81d9005610d40c6835d101a003c3fc80a50dd2282c40481190b060e7425787fd16a614744d484c1097a08d454b880a821308041718203120a0422101c029005e076456b4109805207740c382e303fe0d9c0898473038200ac0c6895f1002080c141810884072034557820f10161d2c404402b80561ffc14a80290372080a14ac02905c6067c16888f2849f0cc45c04203852a003a015c02905c600ac0dc820316c20b3a104c2e30411080e01585d90bae212410188468423147c29f4203805206a40c685a30606212a015c029040608440c682e3049e0b641af82cf037a00bc01585db0402286c06e884d108a34b40c88a35022a274c29d873886bf063417182ad01aa25ac46482d3120a21140c3830506562134089881f1a5a1ba408c8a0b10910b6e0dd85da85b3085414a82cf801e0b260d9802885431e2c69d89c6849f00a441b82950542003c0de824e854300a40da824e852b03540598200849f06341ce8b5f107200a410882e30bb6286c42182950d2a1a8c1278201191e02ec167810509520d9c5b58416849f00bc059824e852b00a410182e317e60854127c1b3001d08fe52384a8842b06e4014420991923362100c2e31192061c085411993a60a5401488c9030e0b8c29d8101847e1ce207fc02905c6080402a89d305a500a61b282e305b2070410a818d0d7a11c401480ff1006257c41f83050b560fb207fc119100100a6238818d0d7a0d9408c82e30592040416d810b05b207640e080ff005208541d085b1049e214448a83ed060a0d9c16b82a104120d7a127c18d0b6211c41b2810105920b8c16d810b0156044c23982d90382085466b86d90946257c182824f0d7a0fb4424424f87420e741274471831a046408082c905c60b6c08580ab022603fc23843658232040416482e305b6042c055811301fe06341b2847190aa335c251884d0e5230aa1b2c2e3031a00a408082d903b20b2416d811302160a5c5bd8367044617541ce82cd060a02ac2398365122a08d4257824f106d0d96171818d01fe00a408082c905b6044c08c829706ce274c4308305094634d41818852846b0e740558473122a12bc11a8847049f135c2388438846b11c44ca87fe8233040416482e305b6042c089847305b2070401480ff042a063411a828309520d941ad8223097604644218865185e266a08cc4bb05c6063410a802901fe040416c82c905b6042c0898473046a0a0c25483650656093c4128119107d093e16d82e3005204040c6821501fe0b64164810b022611cc11a828309520d944e983050d9207042b68c2f060634d442041198dd2063416c81c105c60b2408082db022611cc014821501fe042c11a828309520d944e98075060a1b24527868f0aa6154448b82f30232093c3bc879d044d15b616d82e3005204040c6821501fe0b64164810b022611cc11a828309520d941ad822313a60c1436485d51a6a0c0c42d45399012175440244bb85b60b8c0148101031a085407f82d90592042c0898473046a0a0c254836506b6088c2d083050d92070425d83ed109912ee1718101059208d414182db0052063410a80ff05b2042c089847309520d941ad82230b42274c03a832b060a1b2405581c107da210c25d88288a430e44364878b168e293c2c6814d0d0e18ac1798769023a2eba25dc39108421b241e18b471222163425d8a6b029a18ac45843ed8c522fc4505436583820d9c16b829704120d7c1b283ed10761b3442e43ed985e0fb21b2c83f185e21621afc6950d420d9216dc2d9020200a41718055040e332a141c05b095a044a11ac18d0052040407f82e3046a0a0c16d8367052e202216dc30513a60cac1ad858310ca291c412428388ae0b2408082e305060b6c4e98055095e044a16dc2c905b2040401482e312720d9c6378207095e2d62141c28305b10b2616c81dd00520b2216cc02905c63264168c8c506b62e02141c02902020b8c0ee81d9122a0a0c027810b05930364165893900e50a0e22b823505060404014818d05c634b4007883f01aa0a5c5138cca8507040407f802905c6219414b8c9906ce07644e982cb00aa289c1648112846b03fc014818d050608d464c428381fe063417188c506b6036416982358382083e2d5880d09fe30c2080c283020103fe0148215187e0ccc49c4029831a085407f835f03ba061c168839f088a0764014820f046a2152168c2e301ba338c329423581560b8c48287470e821c6c06a8853001e1ca405a8844841f00a407f835f03ba1114055818703b20854107852101aa08d40078843016a1d1c3a088370e52210211ac0ff06be07742228215030e00a4107852101fa0b8c06c88c50446168403982d101aa063422b839f03b2070460e8b7b046a1d1c3a0891505b60b6211ac457073e08d4007452185c624144c68112841f00a40c686bd01fe0d7c0ee8445030e07640e0821505c6) (q (ReplayFast.packedGroup 6 0x45a048c121011e203427f847f0d7e026406c80d501760b8c048845f14961a243fc8acb05520ce408bccc71a5a18a464487fc8123048422b82e30122016c027839b0ffa003c6968ac8812307741718c730441023e084809901b20354090845705c61b4c048808f00e6274461f81dd12a61a74358800f009e02d4594891308a6024e28d8144811f024404c805103c20412028c8050242042404c80d508ae0e7c02887fd185e0704082405180aa0b8c2558051077e003c0ec808e8123201409081090132036406a845705c6247408b805b09561744049809100960252049c6d305c6274461f89530d3a1ac4582800e812312ac02d809101260ee41b4838111a6003c0d48a9e822f048423f86bf0b421c64402809901b202ec22b82e30ffa045c4048955050a30bc1c881c1138e118c31184f90a02051403a8055054208642f28be2828b1b4c4e88997187d045e09086d30132036422b86510bb607840828073187e1abc403410581b2035417180550209042604c80d505c6042408b82cb028a319208bc10900de03b404c87ff024211d40298007101a201435f80bb022e035401282e312a6003c0b08809123213e42f787550dde1cec3118a0d03822dfc0f04161821201bc07680990ffe048423a8053000e203440286bf01b2115c1718955073e16942f387fd006701640198626828b042402a809901b20b8c580410981da02643ff812108ea014c003880d0176045c06c80d505c601cc4e881dd12a60424007405381b2035405d812108ae0b8c08d805b0bae238c476839f001e06f402988f1043d046e35f845707361ff459f8af6822f1ffc36982028213048435f804f0ffe11d404c80bb05c603b4003880d0da62e5c355891909f21cec066c25b186502660908099189a1b2422b82e305a6070446781090ffe11d408d8055028a033408b811101221b4c16b86ab055a003c3ff84af171a20142d2854b0b12188c3ea873a8237046c0a2c0ab02121ffc26b8121143a1ffa08dc2e3013231bc0848121189a1b2416981c1119e115c066815702461b4c61f86af0d3a1aac156873b001e188c0278111095e117440285a5142d0336171812108ae0332084c12101320b8c4678109001e0ab405982d70da6203408b810118d1045e02a83fd021504260be81210132313436482e305a6070402780b50216044423984ab0ffa16c408486d305ae1aac08b8c6f010e00d44c28804806b0e1c0de8034822f1b4c2d8812107221b240ab873b0c461632084c12110d63134171880d07fa13fc5b38c6f181205ec318862f027622c2066c10f0216016c257409982c2078409082e3031a23f43fc80990ffe108423a84d7019a10dc4fb880b0a9620142a488e506d22e12066c161031a02643ff84d702fa07840e081210ffe11d421089d100aa1b2422b839f060a293c3fe8355086e14ac1b483f100b20eec40485a117050266171816103b206344e8805511fa1fe40f081c1060a048407682b30132003c00880b5022212ac3fe83c3019a046c0a28553149d0336527868f0d0e0bca04cc2e302c206344e8817d00aa01d447e87f9068a04840f082c503820c1407682b3013202cc45c8b610222045c09487fd08e612fc1e181090a0203343c3877d06aa091c100c2ef0d160bd2084cb610ffa0f1c05987190402222c40589310e7a2bc40844201963620220c6c161058a07740128123041205840ec81dd05c6003c100804f016a0cec69e810a82c304840b08339068606320b0c161004a0b8c103800f055a2fcc3698123041302cc45c815b00e60d241fe8a22840f048417188d716e61b4c091880d04020cec039805507fa044c2558d2d0ff90806090818d98d220320b0c2e302c20b8c61b804f060a0484091880d016a042c0aa83fd00e60ce411f87f882c328344e841238ffe031c406412182c2048c182887f0241058609188010db2037417184a3031a2b644a181dd03c2068c1308073050605841ce89f0834701540c78112831b200425181230db203741718b6f186e063c16282608247200436c80dd05c6257c358812309462b642358b6f0a2e063c63741239002037462682e305a607044af86b10242048c2a586bd0b4a162c1c78963118e11cc27c88ad100203746268cd70ffd048e0c687fd0926048a0c6c80105c6257c34e86af15b2117440241238242200406e8c4d19ae0b8c169895f073a231c27c88ad0ffd048601287fa821300241c58b610719041650680959602003a029cb8d012a014a080c2ad11f6040403980a906761a8c16b4101824223ec03940ff84fa31c205cc1b31a7d02960278b9080570b8c2d085ab0b62169441f883b11de06ec02a804f0052003c1568c3f1086009441580a501aa0ab402a82e3016622e4015820b18de1a840918c2c80570154171802b02b623c410d40a5818e20da015c0d5055a013c1718285040e2e740ad86a3177202cc054402985c60a344a24025805206cc014802b01fe0354012800e805700a417180a50056037436c896b0402235c692402b820200ac10480d5021100ae0828101031a0e7c05282e3049e2314110802b086a00a400581a1034606d410785d9017211144e7832f172e099c32383c9071a10741dc40b9805200ac080820901aa02e2107c0a505c6093c4628221005206d40c685db143600ac0828101041202ec0d48801041e) (ReplayFast.packedGroup 6 0x121c40084910ffe12643fe880b0dba2b7c49b8808859f169416841f583ea203440584990ffa12443ff8487100205d41698c0f100a0b3c3f488dd06a50b4e0fa880d13ba202a0fac80b09221ffc2438801085612643fe849708e603b4368817505a6139c27683cd03ea20242b38c75100a0d643fb89a10d72155c5ed845d15b10b4e3fe842b0a2a22fc368880b181e024440286970ace0d4c40483050e861cd2168cadf0b6e2022167c80b0dba1aec24c87fd090e125c0ba85671012103c2ec870506b20d4c2f985f90bfe09a418b86771676188c3bd8a5f0e3d0b3635d85070e450b2e05183e485931c340f08ba4858f072c365889f111a154c4c742c58d920e444888b5509f6030a153c7ff00321f72150c4dd15fd0a56030828b8eea1ef212cc2590e65093e215824e85070bf4181882684fb342c1bd4267807e0ebc04180f681870e445a38463084e030c4584261951634e212ec49b1135061601887dc82e305c40c2877881430284230425b84aa32ca0e8c25103a1093e24d8c22847f103c1c44235988a1062088c10f176a0442112c6e90449087e0018800837b170431481bc842b16ac31486c114161a2c58c82bd14721c920dec1cb037905be25085151a2a343447a414982de0c940a4420f82ee1eb2105ccb9129503ae217842b01d508263468428840f17ec2db8b32840705a445841ff8856126c22741f58e862aca0f9c4a7183507661878c90839321c40e7830f0d01054664b8cdc829303040a4850302a1001e00c8006837b30c427c8b0a83732f3438185ff0f7905ce07a829f06320afc0578172836b156415786b283470c4c4b441978d3a2bca0c6c5f30ae615bc3b0865a82f713e45bb41618da2024a0acc6df0dc21eda00ec015003a07e2065c78304ea07cc3bc80cf01960afa0a6c6c10b66227a0a2c5c514e904160518104811307842e8808882771d3c680411b8556309a08bcb89062e0c543d3410b8c62072418a8b8f0cfe1c92084c55911b1041635a8cf28203156c5db409f89120fec2e1809f0a4503fe2548d0881fb1d3c68f8366819b104c0fa409581c2024e24d88ae81233044612844e811f0564263408985be0cc44e988c51375018e2ad85f080a7130c263404d8bb2024a022c51109d2150a01ac36918a500c617180350062014c022804d034501160298035031e0154018804502421ffc210880505c611cc25687fd009a042c0558994809b0154171806d160231cc0c780d5020a003c0f0804d00c6023c04b405380a600c40768045000e2034369803505c630fc4e886ab055a0aac3998735001e1464027807303ba0332029c03101da0114003880d0ffe201401a87430e7e202440585b70bf6014c61f82a910ee1fe2029c5fb0242115c17180550516014c2b585650352152c0f0821880a701541b4836f0ffa12b42088690808b0b8c02280b50166003c029808901b22c02047c41103fd02260298045016a02cc007803509520b8c08981891601014e02280b50166003c155819700622014090845705c60acc0f8803700b6015407e87fd187e2dcc5ef880d0a96169c1c88483164a141451f8587075a18c4317836d03a201463cd87bc808b00d425482e3008a0154028807301b206240874051808a013c02d8035095200c417181dd00a2003c2178bf30d2a2e6a028c07118e6077415581b30452069c12e8ad0808b00d425482e302222d5c06a809503720b8c01a84a916ae04540c780ff00e500c601a8045037a00c43ff84a90f66330c216843f09da2fb2018c031024211e4029403180a20484022804f11c61b2401a82e3006216842eb87fd0722120c04887ff011e1084645813b0312042c0558c8512220222048c4a9016a0442047c0510062175c3fe81210906011402788e307221684364803505c61ffc2108c8b023620346428911029a0224055810b031e2744637408994d629743bd8b4480630114004809118e6011402781bd05c6087c0ee80510ca2238c01a806d0312042c05a80310ffe15ec6458975101a14640a24051808a06f402780090ac200d417188090a72024404780d903122dbc08584a90062048c2bd8743068a1312022c561008a035406c8051101214e4047405180a2048422b82e301da0a9c3ff83bd07361ff404c8af6808b01442b0812108ae0b8c07681f116560e7c04482a7008a026624186cc811301440448561006a0b8c40485390052003c156821309521ae4059842f1172043c22781010312139c094409380b612b468d4089806a0b8c0d184a90425014601a812105c620343698051038207640f0800f055a03546578c3f05ae1fe403a8055031e068c182828308e612a43fe802b0ffe108404488ef101102261c886bf16861482028c2e3101a1b4c5f9800f0556022446b40358242115c04c80bb01aa03640848051077a0e6c3fe8af70786070408b85d51746203401a800f055602260828c3e806b048422b82e3009e02d41c381bd006a08640448073187e096c049859c822f048422b839b15ee0b8c0478ba3101a045c007804f1269045e17182ab036a023461f409185c62e2c4a2800e811f0b8c14280291716003a028c12108fe026406c80bb05c6023c406809100e6015408b80510dae0784623822117ba0e3c36241178242023c40684ff08fe1afc04c80bb05c6117c52586890ff22b2c39182a9060a))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc0e5807703f609b4020888d029609d43b281f9035205342a985490b5200ec064875d003a0084460880500d603c63ff837f03e62dc203bc0f1101201dc1cf803b0072072c2d986c100d612b42078c7f0ffe11ec0a640f18b522012060c40f0ba619f2040c6b90d5a2c1467c4077873e00ec01c81cb0b661b04040885310c62c5c42084ad081e16a442d8c7f0ba6212c1df80f1006e20cc0fd80c100ed03c63a7847908422c5c42084ad081e0d7c2e984c9112103be45e870e818300ec3a180410626219a040c081101101ae0358800810320042d488050076072c2d986c103a601ae2c683910ff900ee0a686870d8200ec239806b161613e438f81cb0b6622342c680bb071e122c3ff88af00ff1b44406406b98fa00ea020c5b310e500ee0e585b30d8222340a6858d10e6052c2a98081061e010401d80c908b601ac1398271069e1ddc202406b802e07ec3ae8b4b0ec901062d98873010205342a9868f039622340a586c10b1a16a401c80ed061e0c4c0e58041069e05c40fb80170f1a06c2020c1cb00821df403587690f8e1e1c3c887b1017a033c1c98001074a2ae2020ca3300fe010405e87af072502f660b85288103053434389a91512202a01cc1cb0b6622343ee86c102de03bc24b858d017a03040a6855310e603c412583e50726282402181610ac200e4040898b00420b1a0b7c1cb0b66348a077c7dd02de0a2c0b08561039616cc36080bd111a05342c688730aa604ec01cc5b3039603c412580c101de0e4c3d587b10eb61da401c801d155903be12580c1039616cc504808101de09ec1a7895a810302044ad801d0ead0a2e0e585b3111a05344ec828b01821a1c2a8849900861d9c504826d058e00841d883f50cb222c4269870282df1f740b782ff09320a2a17fc16f0b661f740e589d90ca205842b081f10516053444683a100861d9c50485490aa20304267826d03521d94163877f002200841d588e507ea28bc2be89c10f7e22c2145c5b30396276436080bd029a1634446855301e20e4c060826d0f0105be0b085610fba07c4159816f0d720f0c1d08a09073a06a417f84ef01460a2c42884cf0856126c0ff80e51756153428788a90f490bfe0b0816f0786214c1d0839d17fa219c2d98ac5090221ca0b7c5b303961f740b083250d8205bc425814d0d1a154c2a880bd10e622342c680c101e2092c0588a95087229ac26888b082df16cc0e587dd02c20c9435a816f05fe1d2468e84c9029a1a3455e87fe85ff05843ee81f1107e133c504814d03521524537857882df058405187dd039616cc0e9884910a20064418874d02de20d456282ff10490c9624c832507870f7c27780a305160f0a1efc6b91082214c43185d306fe07cc60788df07af13b41e643c390a2303c41f432589222124553884b03a71d2430785d3081e1ad468e867d0ce612942f6866a82c31f7419283df039616cc36082b310e622342d4858d017603141c7884f03a6006440b8161108d074e3ee832507be16a442d83d710b21d240e5814d105e0f0c51681d287bf125c0e585b30d8202f4439888d029a163406280c10aa603c412583e507be0e4a1f2c7ab0f621d6c3b4801d14790f7e2d4885b07be09c41fc43df8396223443980ef12b90f5e2d983d704e6072c0e489d9002e0b1a1ebc5a907f2216a192c3250fb90f0e0e585b30d821a3c2a5885d0d020afc2c68305017603141c7884f1a2a1b4428a8bf4864b072c2d986c1017a05342d4888d0b1a1a1c2a98551018a03041c787070e0a213c078832507ba1544343847b0c02211c26584b517fa1c7c42e432587ba0ade59d8bee81e31d9c00b8ae881df03c4077801d056e092c4c7408981120c9207cc35904d203e209ec29f060e04f21dec39107190eee2e383b58c220f7a1b9c3730b0232da18ac6dd171e0c5455b43b3894e217a145c749152d04d630b8716821310ac2178b0f07362da408440f989921c545d8407784d232f2009c17701f204e409a85250a5601dc00983d709720a2a1c6c6bd12fd0b6e20782da871300c43fb437b8d6e13cc649436d95c607fc20580fb0a7d0d962ea8af485972a4435a8d1d19460b2a1afc40f18310d563a78c350cfa150c289828686932ecc605842d07d60f321a2c28f06c2025a19dc8f303dd0ce61c8882c865f0fdc32d4325928e25e217ac5bf1391020e17e87f880f7020c03d42ef895a129c15342db917a151216cc8050b761ff2169c4cb09fa22aa167c4d91545091e21188b714d108561238226827703b42398497090e124424c88010ffe1ff409d84ef181e2014169880d059e1d343a487fb1012085416c838f163e10ea10ac6d90daa1fdc1898214859f11cc24b8487100212443ff84990ffa04ec2778c0f100a0b3c35b8b1106d21d4407687170be60b6c16c89650da90b6e35b875109de1c5c2f98801181e20141678b1106d2259421d42d98d6e13bc2158091115d0b4e35b84ef16221b4428a873f11360ecc29e413b89321ff424887ff090e200424b81f50ff604ec168c80d0e8e05bc37b86f9079a13b44a7413b901612443ff8487100210ac24c87fd08e604ec40289dd10bd04ee40586dd0d7607d43fd84910ffe121c400842b09321ff424b8473059e0b442a58b5d10121d3c2078d31050e246c2f9813b0cf21fa431185a90b0e1c7c3fb838f09f21b6423342d1892e) (ReplayFast.packedGroup 6 0x205443e87de82a70bc41798227023a078a09ac0b10ffd03ee28988a0803b0c0c00e40458dae2de4102401d808a007435b81b0803b007427486f30e9204d2048c5411a06065200ec303012200740b2826906b21fea00ec0450606327c3a4815d1a721bd436d86a709de09844d6840b02b6063c07d85470a8612a424d84f908ca147c3ee876b02be00745478204803b2034118859f0382054c00e4231901a07de35d8ac282a72b343fb401d903a20b4408801d081902463a48045101a0c0c64f815d09de34e437a86db0d5209844d6840b02b61adc07d86bb0cfa19e42e786230b22163c31f80ef0fba0bb4048815302ab22942a1415382aa0b543fb88010ff6281c3fc40e982a62b9c0ff80e882ab055469340ef895203ba0aec045101a0c0c00380fb0e92347435a860f0aaa171c27884ef094a057411e40fb808a0c0c3a480fb1a3a13bc0d8c1230ff503ee07d86050e920c0c1e48261036103ee07d83030e920f3430a818f036301144068007800e1ffa0c7c7511a7103ee3a4839d060601140c783cd094a26b430a81b10ffe1adc69c86a90122102c58185df051a19e4327806f00e207da048c49b03fe22bc38780fb012107de35b8303008a1d2411884a9032a208a0d8c303008a203421a8006831f1d241e4860504c21ffc022880d0e9218141e48261000f001c3fd415d8e92103c2e6892a82b71a743558716821b13a41e6404586061bbc3a480450c2e0dec08684f1081626b4387815b117a05320adc64104b219e2086c10d079a185c02286ef0e92144427485411a062a0c64940458c2e1bbc1bd8045029b1f743fd80190ffd011602287490a5e14640a6863d1a410536022851510021bbc1bd87ff008a12b427c8c850ff9011608686ef0e92011420584150a6a05340ae87310cc6190464980730d36056c26383cc82bb1d2434a815c829b1bbc39a87370d2a198c47040458e9204340a68543008a11a20a6c6ef029a1d2439a86950a6e057630b88e0829b1fec0a68749021a057400c87dd031e12942a1415d821a1d2430b81f70ffd05363778749021a12942a18341119a1cb430b8678821b1bbc3a4863b0c0a097c39886a10d2a17c4470810d0a6a08dc33c410d8c761d2412f8737021a0f1c47a410d8dde1d2412f8cef0c7618141bd87370e621a842f882f90ffe05345dd86d3091a151420781b10ffa0e4423b83f1068e057434a88e1099216c450e80ab161a04320d8c63b0e921bbc302837b04be1cc43ff814d0da633bc3ee81b1003211f4415425f8c0a18ec3a485191a42146430286ef0e9214b420a8c9300e61a6434a825e829b1d24377814d10010fb636387f687d70e443c543e781aa04421f2c42b093a2eca1f0cd33101908a62a4854b151d078e1e2879e834f1ae41bf88d1016610bc577415190ea069a084caf70b9615545f5892d021103ae0f1822913fd01b6360815080bf017c03680ea87bf22cc3fc43d385ca1fa21e3c1931a3106361b48a4103190f0e3a68d38875713b42a143a5892e060c07c438b87f6124c1d8437b8e7e34e21bac61312e10dce2158888808f16f400c848b008d0d7e37587d8869f0a34680433b8e9e0d7a192c26511790c6e68b867685ff06dc4dc42c7817e02b407942bf8816280a15cc2970baa0b7c02e80fc856f1d3c24d84e70a1e2b8c2a086951a3e226c1ce894085172c3c2294231889630441c583c70816341c57d8546845b17cc38442218c2627a42bb8bbf005e22ea0fbc71917420dec1e641d98b6a2bf20ebc33b044100ce036861b00b200cc5c341d38abe08b42f841bd8baa0f9a0d8c811102600643ef41a780ce09120cdcbd70af105be4438be7017628dc15a41518002221c0ec83110c69011e26a8bcd06e62eb438589cd166a2b1c4818a4d0ac60dd43bd876d0a5605c4023826b03f905363688cfa8297142c1c782b8819f123c5f440cb88361512064c55f13f101de2af81d70462069a035c49f0856225c608800e808318a4000403982761f7200bc9ab101500164be87fb174e0a7c36081cb057e28b418c80010b661b8c01c80ed167600ec49b8705165e2ffc32a877b0f7a07dc00b87830f2606c4002819b08b2033a01cc6c1000216cc0e5829f110e0c6c5168319007200ee3718b3b0e0a1c1c2f284e50f9d00e60e586250fba276459d8bff116100761838900800300743fd806b007200ec0c88001094601041828077101a145468a85410a8a1bdc37c83e1079901de01c803b0002128c360814d16161a1c452406b807200ec00084a30e9e1d1c40481bd1019007601c803b0002128c0208313101a14545854001807600042d480770b66072c03581fb04e605840a5826d03f206a401c80ed0d82053444685490d1e154c06480cb0eb6007401088c10ff6201418180f1108101ae03b803b007203b40e585b30d8205bc2c6806b0cbe0e940a8876f19b505be03b82730ff600045d3416190a60c0c416414b839616cc3608b16800301dc0e585b30d821634000814b072220020a5c041039616cc360888d029601ac2c6803901da00ec0b0826d0ed21f040a6855102de196c2fe82b682df196420183d316390586035865d0cbe17f41d284030ede0542035c2751805000601c85b3039603b403b80410d8222340a5814d0aa61a3c2d481f903f609d41f9826d0eca1e1c3c7806b019e00040d8406b8d82)) (q (ReplayFast.packedGroup 6 0x3b460884c707420e04447899d0b39131e3fe84b107f6115c05e429989960aac3fb84c5098d056e26587f905de056c528841882b70bbc30b84cb0ff200643ff815b053213cc2758a5108520f32265c30105dd0e4e1c9838c85df202c17782b1855e1fe44498ad90fed0abe15882af001d0bbe177880b12d20aa43fb831309960c3c0b683050d561a9463a817510120d6413084470896188c219842708860004039807504f1132e543880a85df202c3fc89ab00321ffc358869d101604ec3fc86e30e0e1324608887707ba17cc4b4830d14ca0c2418280110d561a9435782ef09361ff440081750f4e2cec1638809007609846258447100a109c2a783fc898f00643ff82b3053a0abc54287f9130e2004441829d057a02ec1d2849b0dd2270c39144c5860e1fe21c5c0430715130620b8439082206942cf44bf8b2a11041cd441d884e107422344bd866610fc1b344bb86fe307a245c80b0916317c00e448b86021192022c34d060a0c4c02287f688cb202435d87f9061a296c5228a5106a60d4463187dd17b609cc3cb803113661fda11ac9d70469117600e880a88ab17cc264801d0e16202a229cb4f0ffd110612c807f08a50fa612c807f04b90efe206848a82bb1af40ae81cb13120aea19acaa7091e1f82195c7f50002206a0ebc26508ba075c165c05502530cdc19a807281171764207874f1169015e2e781e10435012e3a78191003a0ccc4e98331082a151425e84551952022c27b8441095206443a7833313a60cc41958415009604a42a2845500ae31644b1894301ae0e740f2800e82bf1034199844a819b104c047c411079901660af808e806700cc02c836107d2033211ac3b716da0efa106c01d01460b2c30785c7041a18e411a411785be0a5c4654109860206ec30f86b913820f3437f880b022e04241ba87f7036b31d44044117901606ec30f86b913820f3421686ff069a045c404846f0c260d941468993070e15e40da87fd073a003c09285490976188c33b867508ca139c298889c89771aec40586dd07fa0fe438f8801062615d225cc4e312c10e96215849b00fe09641d28a1e895f17342c244a5872212141d6449d8be606ec2bc449989ce230a245c33d088d122624289b48903188c222447d8ab610e4229859f04b20e6a23bc4f9089511d6311845288e314b4235c6071a4111a62198446877b188c1de8426850b103c3cc85d90a7a055c14d8285134e33aa232c7190ea5117e38c864c88bb1c6432744598e32192a22ac7190a3d114e398880c88971cd440644478e662032222c7371019110e28c880c887f1d1c40644398c86203219fc33f10190cde19b880c866b0cd440643438686203221bc64510190cb6196880c86670ccc40644338c822032214c63b1019109e31e880c88471cbc406433d867a203220ec7451019106639e880c882f1b3c40644138df22032208c6f710191036369880c880b1bec40643a5893a228a07cc0f9003905be365816e86db12a41b64299874a0072019c2990065089636382248807152c656435d89062c92108c2110a8d0c6e004831a81f70d7407d43eb8d920faa110c6b904410ae601282b88593048416443fd8d9234da08ac0a30229076636481d8871716fc1c543bb8aaa0eea16dc4ad05b5066e0db819a83cf17240f343f98dba1c8215ac68505690fde24c895a841b1ad410643f38dfe10ca031c6fd00c503ae0db80ea81130b7c044402b80561fca014c5d50051015e256805687cf12b44a443db851a2b821e3c6b919390176012805c81bf155c06f43658c260d921bdc6b70dc90d6e35a8cf086ab19e433982850bbd0d1e35186950a5a14bc572434188d21c5a18fc01d1011069e04081a68243048457b845707350c6e05983e685f32c3c67b42f380321ffc5eb8c4a85e3188c502880c8537144440642958d5a110c3e840e38db2038c28b846a84af1cfc40641238dd21aec55d831f0e41031e35c83c912e5027e3ff80190fba027c3fc80c7006222043fb40c78fd2027c3fc87ff008e202c09180c717b625da063cc5b0e7a122c567829b12fa1fdc36988e6813f31e4023c7ff14021ffc24584d50e0e1b7c59e89af139a0f6c3de8295008e1fdc576830f166e2f145a48768808f1ffc00c87dd018e203414a83050916135438386df0db626444d78b3d0da600c43f482f1008e17ec04f8256808f1ffc24584d5167a1c1c36f89af139a0f6c02342f1891613544e683db04e6011e0238600852b13542458707167a26bc4e6868b0dbe0f6c1a983510ef60a5400c817104d61fa40c2c1850fed0a5615d824902e108be43a8244803728ac09b801b16762d945e4829480c708bc03142618e862032022c2a90089097e35c81f3094e0dfc2e988df079a25cc356822684b31454406425789aa27345978bc71206007c3eb424f8d562662108c73f042108d611a8672847b10b425484e7089d03ee4e9835b082a19f206fc60b189502a63a786b911d60e1c1ca85550c7e18e468f8c29085a139c1aa84150cda01cc28985410952126c223839b01f61b5c56c8ca701be130c05440fb93ce0bac34f80fb01f907a612b831b03d106960d285f0846f0aa467241158c1234e2013c0b505c2012c08a89bd004e1a7422a42318d82093a113c6b909da24ca102c31d0f69078e2a98c7683630e0c330418f901630543fc415d9026) (q (ReplayFast.packedGroup 6 0x18d411ac16906220d4a077c405082e0f845e0818b079a13b4077420399c20d641a88169060a0c3c22386350002105a086cb65167633841038a7914ce2ffc2dc820281231fec3ff80190fba20140488257101609843ff84e31012033c2b34091900a1fec086807f04b2128c048880b12ae0c7c220844b04ca22f419f409184b220143ff84e3019e1ff438585670be60244404410d8ff61ffc40282db0686202c4008957003a0c7c5ed8351060a0dbc20684470896188c27c8bbd09be0fc41c78a6702ca12b400e854709e2043411a85dd08710dbe00e8bdb0fee301465a43438ffe20041a1836388ba20221a1c47908421ff41b7899512ce04cc53342db8ffe0b6c27184ad019e1ff216dc7ff09c6033c40089e10e161ff42b383690be62024048840f06c613e469084df08660e3c5b1419589c6277a0abc43306850246207836305b610cc69040878f32103c0ab81950536021c1e48429079a33ac30c83ee80b309641d2842b0936341c1e583cd0826139c02c8090879710442148440879311ac14983cc877f10a4221847086c701c41b1432584ae255c12c84410a820c9422543bb90122be43fe4343868611121a3c2610e1e151c2a0841508860d1c0c58072867f09642a2844107e2188c5de424f882e104423e41dd880a0efa0c5c405067e11a2073c2df01ce0a2425e40e7866610fc16f8025081a062c68f81dd11920b5412782ad02be096407343af88aa14f2142c34f00b6115414283c086e30b8451a4281850227ec1b1c44305b50d5e20784ad081a101419e83bf089610cc2148443053633ac5b1433b81ba0e9213ec40d05520cf413e82d5017607041f541f984b227c20c4c2970b9e10fc0fc41278a820624093432f8856127c10242ef8bd617a450942d98de62c2216bc29b02bd0b3615c8415058f150c22a86788573188c000842683f3109c33d83e3082a07e2151c4f9090107de20784a70f3214f41b184f903ee19e2143c1c30bee17f40a9427d881a0cf416b41b98ffa007440586dd0d7616c41c88cff0a0e14144e3838d0b0e16341fc80c5100a154412883050fee0ae43f48043154a12941e8827d116202145364155803a202c31187f9037227bc00e880b0dba1aec3a781548373102c20787fd03720b642e285b104171ae444287e88373007420787fd1016188c20a83f103720c1409486bb07f106e600e880b0c461d3c1b381b905fa1aec36e87f90e3e1f344e284f90fee13242a082e105be11cc24d87dd0fd22004552804308b6082a104c42d079906e61d084350c4610cc21384291a3e0e7422983cd07d2104c14d880102be150424183910fee12a460387dc806b11142218287053600d43fe840f178619e20d6c619079900d62228443050e0a6c01a8411079a034620589e2806b111412c88010906318427c84470532105c1c880bf032212a42a38035134902fe3fb8cfd0fb902863fe82d90b621ae421384170776033422340698b621d3c01c87dd00d200fc28483af01420fc467387e880f702843f481ad0412282c404880b0d7a0bbc3fe85b1072224f41fc87230c4618bc31884f9017e20142a581b90e4e01ec1b787ff09520d4c3fd81910e9e27742a040bf8baa11bc146861318a9028605082091015028616387dd035a02842d986bd17120b34151893d07f21c8c31786310a0a0cbc3fe8391154a010c25283d10f461dec3db808504ce1e0c53680bf01a10cbe40487dd04be0be643e87fe858f06b405085610d7a08244058a0b101224f41fc87230c5e18c416387fb05f21ff412f821285f31af42d987230a0a282c1c88b74858f13e42d981910e9e271448d84c907ba0cec2a187a30ffa0fc4628420991fe00745a640f18ffe0dfc04086b903e603c40db8bd71896071617c800e814302840d6c32f00710286402854b11fe16cc35e8a0b1012007440583f90e4618bc31884f90a0a06e40d687fd072230bc39381c506e22e7c10480a10d2506b635e801d10160fe43178623100a152c2d9840f06ae1fec3a782910cf217cc22a8a81123e15944f6833b0a8606b41ec87dd02ca0b1c43c41b98a0e14143d187690bfe28940dc432f91fe1af423984830ffa2d34207801d10161c8c27c832f0ff62774492853e865f06443a7854485df115c1cf87e911fe01345a640f987960f2427a830301f10a66199840d088d03e63fd817d07960f2427a86f10e0203e4245847f083210a4400807f1216111a07cc3cb079213d430287010ff605f4245842901f107e620b8129019a107206dc4a30886036a0c1c26104b20fa4222838f0c460e3421340d181a21d741c881c503c607e20adc2590895004626582990022003c1568969098a1fda008c15b10120bbc26386ab0d3a060c38b861d100a16dc2f984cb0ff204ec00c86a500222a4c532817512d2294466a84b3060a0c2422584470eca13e414d86230f522c6c604832f06ee2ad20c1c4c709961fe4177813b00321ffc35586a5099213bc0c1896914a214941828476898f0a640ad880909961fe4177813b00321ffc0ba896914a229c466a8cd3098a0c2412b83590fd21de43fb886d0d061dcc156800f0022018426384c909e613ac2958137079a196432b811d0bc60cba263c2990996056c40487f9027625a426287f7055a003c008830919aa334c3b487cb05de294412b8a7102ea00643ff86b10d3a) (ReplayFast.packedGroup 6 0x1da43d48773002617d455a8a5500420ddc1fd8b1b05e2196a009c7bd099a04740098137015e018206dc7fb003201e403fc17d0602267c3fc403f807e22c203cc80b0ff60064543880b0ff6006c00c807f00f102765e083cc80f31f740f8838902fa0d6443f824b09ba26ac5768b3d04f2021403c852b0a4e04e409b847f013a047c3c4850c812f053c13c407f8ff600644028c430acd006e00d87e880cb1adc4ab80968037006c03287ff0d6e1fec4ab801900fe025e404861708320b6438b84f301f20f3203fca770031019621a806480c710e4031401b8fd2202c3fd8019100a13740be887f16762f341ac8b35179209ac4588147003501d60398c3b012d019600c8033813e1fea00cc03306060062019c033101500d603f815a806700d400c80e701b600d400c843f02da202414b803301fa0d9c0388433088a14cc21f82970cf2111414d81ac806700d40b6880901b600641b08019087e2014172818901d200cc03f82590306112c22286a90c460e341c7846709421f7409a87fd09721ffa019c019052e10fc01984450316340420784550a8500ce00c81890d7a0b9427c803300ea1ff44008391017d00ce221801903120e7c14b843f00e61054032815d0316129c019418b900a1ff41de880082bb348433d8243042e025a032c41505360a5c21f854708aa0efc33e8217068a01941e640e985ca00e206dc0e9003204a40c98035066e2314196843f02ba105416385430852329406d415d80320cb4404818f100903a600c8129087e108c14d8337065a20140c78809082a0f2201dc49b09da00ea03ac433011500d640587e901d200640b680350406006421f807502be10442098333088a20241e68433084e18642058d1f0a8619f42a284c909da177c3ff8135094228744004035803210fc074816d00ea103440285bd0886260c0ae8d1f0a6620240c584330ff200d469086e30459057621f84431306096414d85bd1012200443e87ff006a10a41de83cd0ffa129c0b14035887e1ffc1998299006a10444f5845280eb20140768019087e01d40ca8445039e347c0ae8203852220220e7c623086610dc0008818832b03b421f84430536260c0ae8d1f0a66065440c84331a4206b623581ac832b16f412c8801032a0be20aec2eb06cd01d640280ed003210fc18283370252260c0c98075103210540e7813b058e15142a1842709921154101867d0ffe177c05884a102b9073e20a829b08460f2203ac129032601d419b8983065a0c142de843f069a1b040e782cd040e20920e7c6c1060a16f40e78207853e2a6418c827b153a2a820b6c80502da00620e7c4f904b2208424380c510dd03a640580e90fba006440281cf02da078e3fb81e31011080e40c84291949078e1488370839f0ccc3fb40e981d2202a0d7c417082210e422340e981d21fa20b1c4ed0e1d03a6402801902c616f40b680e9032b10d421f8809057200d422284ed077e114a074c43f066e04a44c1819301d105b62fd88770105058e00c810d85fa036a074c80905721054149846b058e0a6c1e640db8ad21ffa067c44302c5032e24d803a812303142448485197100ee12c83a501d2150200cc7fb003200ec4ab82571a720c043068621010e1f741e681750ff20a6c1a98305060e112c20687f6810f255c12b8d390c42183418080ce8077202c04387fb01b6201400c809102ea03b40f887f712d20d64182824b021a2024130805901962004404840d0ffa0e6c1de822903ba111c3fc86a700760ff4547410d82ea03b401c835912d2092c59d8b650bf616dc5ff8207181a1e9c3dd893b078a00842b38a430f1e1f4c1d383a3035e196c0f18636810f202c3fd80db100a006404880ed021a0e84253856710120a34130812705aa0efc043410d827605d44b4816d06b20c3c0ba80ed03e21ff463a880904f2098402c803f1346200206dc7dd0ff602441c4880b0ff6036c13081b481b71fec4028019012207c463a8809027a036c3fc87fd01de0c442a5839d07d220045278b6516760ff40e787ce81b712a414240cf879a0a6c08687a481970b54303834e803302443fd87ff00321f7401880cf0ff620143ff80190fba065412b825912ae110403f844b04ca188c22b80cb07ce01cc06d838f071a10ea065c301019506563fb89e50ff61ffc0678805003a20244008479084213846248cd506021fe414f830719a60d7c1a988b1025a1bb448340cf900a033c0484127881e0ebc68040cf8ffe033c1308809032a202a067c7ff1016138c4ef8809051a033c38587fd0be63402065c01d04ae255c03f825909460c94220844b09e20994246887b0195043627784a906f6049a048c7e90ff60244101810d10090b56253840f05aa341c5a7853c85ab0a6c1eb8086821b04343ee880b003a08d65388808821b16f41768235021a2024130805918c21fdc20682db067a0aa40ee82d50c4629642134235846a0c446708b3b16ca1f74458830f12d1080e40287fb040602441b185bd04e60cec405895704ae34e42f98a930fee197414d840d08e90cee1398c0518f50c46272836a84071fec0488805021a2024130880505b612a410187f7081a0cec0ee818b084e22f41cf835706210b6e3fc8cd305b50c462148ca5068d0b6e5b28b3b19c21fe453188db09ca22c2101cb6519c20ae444987f9080a080c13580ef0002)))) (q (q (ReplayFast.packedGroup 6 0x18e00780630f720f32026c7fb0b321fda01dc0070aaa1ae42e5892d021225644df800f082e0fcc5eb402180fa0d343fb813b150a038c40485c1009a01e421f80ad0ffa010c06e802100762002010c043018a12245e7817301ee02bc0b380208077001c021813b0fee03b435c843507d20e94065803b071e02ec273845304ce05cc5eb80630ff101e605687fd0086024403c8800812302444e24079800e1ae424d842b04621b5406d82270ff2139c1e6810101be0aba026c7f702761374593820f09f21ff4026800300f1038e0f880f90153001c12f874f0b8e184c14880a90ce9036e00386b9093610ac1188c110ff20abc06d40e1872e28c43bf81810f8a02f206ec1c704da337203cc007082e2a143fb813b03e21554486892f0b9201e42f989e7071e10ec23086890e0901f603e80dd01c2001c21f84170aaa1ae43fb87e902762a142e5892d093a21dc3fc8405065a0abc01a844b0d66200427c841f1421038600384dd0d721fa410784bb0ff9037600385550d721fa42e5849d1235036e00385550d72126c1e38cbe815b001c0f98bd71219029e00386b90fd21ff44ac8c1f0b7e0fec0c6407d901201d6105800680271584003c075000e3174009407b804a0b8424f8adb01ba0c6c5b98b0680eb1fec181880b000e137407e404d900234143fe403d8f2a1de401e827503a900fe0e18152800f001c01f87fe808b188c6904007808a001c17e8568808b2e9c003c013000e00fe026803f008a004c40287fb12360c442fc8ab119c22cec402801311622b546674051952a050c458404d808a0134009404580f6014403a84a903220acc170880903c61d3c0b1804480f7004c5d380510fee20244ee874f00ea12a40c880130a820bf427c83de80eb2e9c028807500261b74404874f05fa1fe443b89dd0be607da03ac051174e1f7401f8805002604ec36e88090ffa01d405680af05fa1fe459d88db06222d9443c813103560a9417b819d028901d601f804307ee252c54a8165027e1d3c148803f100a16f400982fd12361fe40aa85f30bf217fc59d867911620fc409185630761015e05980d501fd012e0378066807f00fc402804b0026013401f8051900a012c5d3404d89161fea025cb5d002500fe01f87e8808b274c0258118807f00fc02888090952016c1e08381051a176440283630026015c35d804d071e0da402287fb00f6313c00780b306fa103c1c4813d0ff22f0415787c9079a139c46186ff024a250445e834b047601d203dc54b0b4a234c0d4895104390146022803f10120d8c06d805100fa004c36e838910020c4c03d405180a201f600985990711014600986bb073a277402884f9136e0c4c3fb4051885612a45f28a1f0d2a0db2022c03f0566015c1c487fa807f0d8c009805710120a3400e803f0742103c2ec804500fa1fec02887dd10021fdc0fa83130295014621a805080fb176420783a1051a10d456f87fb00a3004c40285a50a961aec36e87f7159a0c4c1fc86230c5e19dc2f987030aca100c25a83d91a250116404803f0bb2129c20787dd051a0d8c15980a701b62004028803900262f2c3fc817512d2229c18a8045062e09e405d807d01ed036e02b87fa80a3004c35d86dd100a152c2d2839f076e0da446985650be617e42ff86770c460fe42c4871f0332141402881d0814f2b7c22b85d9081e0e841468013100a246c59d8b65062217cc3db86770efe188c1c9403f80ae00fc00987dd0ff6068c3fb408b80d2203c4b440699022036c40e403f8026015c3ee813b06c61aec404828d007e173c0f0806907362a3c67686a70d5e188c1fc830501c2331405d80a705f608e44e2821d006e32e407a40698b9e0a3424d81e100261aec36e87fb1796022c3fc403f8fba01a400986bb073a1b7424d86d9115e2f8405d84f919fe26dc5e8862f00261f7409d88050ff61ff418b8175062203dc59d803e81c3004c04ec7f9061a1fea045c9bf13ba304c00780e1086201144fa4069900a004c2a5813b10021fec3fe839107fa18bc0ba8013100a16941a9831116760d64598808519d1015e404836300ae1d3c172802500260a340c88367060a0fb425486dd0e0e13244fa854080af20243a7828d00260d8c36e86bb00ae129c04589d5024d015e1b188090fba004c402813b0ffa0a3436e8435013a0b7c02b83110e0a2cec5b285f30ef61f0c0718801072230bc0dc835d0c46094c38e80690f45038e1ce80130d761d3c24d842b0db2119c07184f919fe1c8c311830501f502763fb813b00261aec21a87fd013a044c40080c5072206e4231871d0a15044e009823101050276009809d10021b9c041409d8b9e004c24d823102261fe415b809c81f70d54299836680af0a342e7811700ae090407d41138e9e13b42058cc081fb271400940db8dce08c4416401994260bbc2cd826308b1004e06d8013003203e617e89ab0ff1006e1b383050252015410c801b0225036e06d880a81d3105c2ad84390b2d036e181801280f302ec0628373100100861938cd10ef1006e05d81c10585004e00d81f1003201e44ab87fb0026202430b841902fa027c35b83010e2e1fe4264835306b22204669824b04f2021429584970309004e3fd80790036006440280db071216dc0be8957013e10d43ee87f700721034436830106b233541a987f904de0c1418587650ef2) (q (ReplayFast.packedGroup 6 0x1fe2001c01102c6022c0648003003a20243fd880f17b1000e064801102ca04f401d87f70ff2000c197880081930c04008408b8606004203cc24f01fe03a201dc03b0022018e051801900c6031c15581e502960324104855c80c704240b2815b0dae2c3c00782ad020900ee01d801100c601a6051825702ca34e2031c0630fb9001e20c800680c7059409e816300f204240c9880902b600643fb87fd0fd206641fd8043092a0da455580dd01c2036c22b8489161e12c4236403b8022059409e8163014600ec3ee801d07860c0403487f717b6248a01dc06303521f740b2813d02c61fdc3f487fd0006200436a81490076051465d8809049209d4655406382ca04f405180630fba0f0c180808a80c704240b2801900c6045c0b18165027a0da40ccc7e90fba1ff41c58808832b1714554419388e621a4510842b199205c2003c20d000d063e67a800681e303c4003418d844e001a08ac115000d062e12f8006831306c40034187852a001a090c121000d06160de80068307069c00341818442001a0b9c2bf000d05c61f2800681d703ac003416d837e001a0b3c1bb000d0206040800682cb18740034163907a001a0aec365000d0306060800682b7312c00341558c3e001a0a9c19b000d052e0db800682870ecc003401380261d5a09fcbd7000d046e08d8006805300a40034105820a001a09ec90d000d028e051800682730ed4003413383e6001a098c1e7000d049e00983988247004c29c411f91c6001a08ecad3000d04663868006822f0d6c00341138b96001a087caf7000d04262aa8006820323dc00340ff8b92001a07ecc0b000d03ee2e3800681f327fc00340f780262dd207ac3db000d03be4e0800681c711bc00340df9986001a06dcc67000d0356474800681a730a400340cb981e001a063c7b9000d02be0098600815b1f4400340a991de001a053c60b000d02462e9800681130e0c003407d80260de203dc385000d01d61c3800680e715dc003406b8af2001a031c57f000d015e2bd800680ab156400340538aae001a028c613000d00c635a8006804f0dfc00340218bae001a00cc6b9000d004601080190ff6202c00880310fd2009c028880900a634a43fc4053800e1b5c2aa86b90552101404486b317ae10bc625806280a3001c2aa86b90b8e031c3098051019a312c56c8cbe804f001c3fd801100621fa436b85550d72009c4048bdb14f61fe40448bd7121a312c3fe80530952277444b800f036e07943dc82330799014e35d86dd059e0bd42498c390bee0b4c316877b02e2299a013c0070d720dd402881b713ba01aa008c0070ff600e43ee80110dae155435c80270076202402980ad009a1ff45eb85bf12b21fa45ed83bb008606a40fd857f03820da461483ad087234aa029c7fb150e1f7201dc05500e9009e3fd87dd17961fe401d87e900e608d200cc80b0042006400386b905c200fc40582fd0ff2009c02989ab0952064425e8add1305009e00386b900f6014417e87f905c2202c36b8555135612a40c880ad00ae009c1cd800f036e0aac0f280eb019211642cf4051800e1b5c2aa86b90b8e031c5ea86130736312c6538ad9125202cc06a88b909860f3200cc00700320ccc3ee86b9007e01f440487e90aaa0bf43fc89ab087e02b40d787fd007a0f3461487b900a22f5c1e787d1015606a41fb8877167628ec0b385f717dd014600389ef0aaa1ae443b85f318960a2a01ec43f08260b5a00cc0070d761f7435c803f007201f440487e90b820acc00c80ad0ffa010c17e87f914b6236c43b8b3b09ca17dc028877b026600f452980f68113001c35c842d046d006600386bb0dba1f7435c803f007201f440487e905a60b3c00c87fd07f62e6200cc0070d76170436b85550d72243400c85f317ae2004200842d046e13fc49e87f906422c5203ec0070d7200fc039c7e90dae015600385c700721f742aa86b917aa184c1ba87fd11d606a402185c506d205141d681c1199900fe003808905be0b22010c80b00421f743fb803f0ff6015403988930ff206d413080ee80e7014c3fe84170ff6124c039807912da202203cc007082e155435c85c70c26109c1ba80c703d2165a039c0070ffa124c35c81f1110a029c40440558b321fea01fc007007e014c07c84a9032210fc02a80790d621ecc15787f910ee236c2f984c9032e150448a829b036e01ca03cc007082e155435c804d17ae312c03981b7161e1acc113808e80e7001c2aa86b90afe0e5461484c10b26093a02ac0070b9606ec14482e504460b2c1b34053800e243449784ab0c1606dc48a8348807f001c3fb86dd00a61fa402a84a9015220241918073007e0a7435887b3055e1fe448d831d050e28b2039c00709521ae40db81bf122a2c3c650403f800e1fdc02980a9101212a42aa86b9007e126448a8225010500fe00387f70fd20c8c36e85550d722f5c2bf8c290bc60bf43fc891b053e0c7451685fd007d015600385550d72000c400842b093e1ecc00c82050ff20abc65f86ff18020bfc48a84508033001c2aa890d0b922f5400c4053800e155435c85cb125a06ec4ac828905ca2f5c49f822303be076c02a818700e6245400780d3021e08f424f821e80430084405404d800e1ae4209829b09ce10b402940218042001c2aa86b90ff61fdc00888930ff2013420b84050d6610bc21682f317ae) (ReplayFast.packedGroup 6 0x1292002cb6b000610ac24d818d0ca2048c0c5839d003201440ae816700d6039424c803e8003017c002800700762e9c02f8007000a000c21f80170ffa1fdc00d87e9008e072c000832d080a188c01a800b1001006e00187f70d7a0a240b382fd0ff20a7c1728191087e006c4fe84a90ffd002e00185b10d7a0e442418107056a0aec52783050d1a05ec2224007974e000c002805f001600f40038651002e04fc07387e9099e000c3ee80170ffa16ac01186bd087e0e7402e87ff00320fa44008391122216bc552819507fe0fd41b480c300e613e4353815e8017000c003801700be001401186bd087e0e743fe87dd0fee01743ff83e910020e44062850b017e002c3954007800a017c017803d081a0ccc00b8023000e1f744048003002e1ff4021843f073a04fc1488045100221f41c887ff154a0fc433c8623085210cc03e83cd1a3e13e41d5404587d2096401a81350d522922017c01700be0014003843f004b000c3fe87dd10121fdc0e58b4105721d9c400844104d20344066402380060e743f283e9014d001e0018809002e1ff43f480390b62001a005c3050545001e02f800a800b017c00380250046000c002862903e21af400b839d069a0c0c420832b05c20bf441386e901321c7c0b084f91a1d0016181886300060a4418186bd000a206c17e8371104e1ba40174005800600141414023804a001c02f804503e2005c3fe802305c2000c04c8088808b000c36e86bd10120a44022802f06e101160f88062804b2e9c0018007002e1b74012804514ae1414283800308ae1f942d986bd0ffa1f741c88b21154a24442d7877907ea1dea022c003002e009422b87e5000e017c3fe87dd10120e4455283f100061d3c00b8051052219e443e86230371009602f8089004900be028874f060a0cc44e98721082a0112012c8010006017c00b800703e20e7403186d90106000c36e86bd13fa236c43b8b3b0ffe049c452825c800f017c00380670606009400187e9101600bc5c440258606202401287f50006005c40480250fde0e4424187f30d7a1b7417e87eb11b6180c07b402580060a44028874f024603d401282e502ce02940b9841502a2086a033c00700ce000c314801708ae1f943fe87e90fba1cac06287f705be0262033c05f002e001c22b87e50006202400b87fd00ce1fa203bc1d300ee117a044c0030dba18a435e83f914ae2cec5978bff0111029e09d83350fc502260a7876280cf16c4005c003052201443a7812301c603d40b3867502e60da41f88415076200dc054821d05be21d413181ef048a002c03340078006017c40080890ca21fa4181880b0dba001c5a6802f804a1fdc18e8082800f000c02f830310161b7400b839d0fba295c01784f90ffe126c2158be105fa001a044c0030fd2202414b801d0246005c1ce805101c605740b3875f06d2188c05383d3004a28d404481d700320612053c80b0dba00e43ee8cff09f209743ff81350879023626684db1161022e00184930d7a0fec2d5880b09ba2f1c5978b3d135229f4295868702d622c45aa8b228113000c00b82e51012048c14b816701c6014410d812f045d01f60018b470d1a076202ac0ab1841010602a814b00d5005e18180168047010400140179016005c011403b83220b84199840d007a12f417e827f051e260c5be803a802f005c086406385fa011a00bc017095a10d407840418fd201043fb402f8006138c36e8a0b14ae27b40a785f70bfa02c4248887d048d008e00b802f00461ffc02ec4e3087e236c3ee87f910fa0cb42028035100100be4e2802309c61ffa011c00300ba0e7c03180230992236c0414023802e10fc2538133004e050c4d280fd0d5a1aa421780b7004600bc33283b9015a04a42048c3d088d018e00b86dd12421b742538027028603f4356842f016e00bc44c80ac80bb005c16889dd0195016e255802701220602023c0030fee1fa400287f8807f014c1e6403b825603640674003807e018c023803b02ca000c3ff805b014600c43fd87e9013e0c7c645825701f61c5c2748a79079a0c140d7404780060a9c3fd803f860600ee031803b007e029c02d80030ffe0acc40587fb0fd2138c023808b10122f6c2e0805d0ffa123c1ac8a79139a1c1c0bc81690dc60ca412a82510cbe0e9c66e405d874204c4400870b13c228742fe8707003e01f43d4815880b7048402d811e807f0384405403b8006053440580a700c60ccc00187ff0fba138c09a803b087e28744008035080a15a201dc0030ffe138c031805d007e00ea02ec7dd02ee000c09a80390ffe28745fd80f3100213e405d8bd30f4100fe0f08113021e00fc02e82df07361a744f981190172023203cc08902da015a031c06301ba03a40b18257014600c40b280790e2e13a41a040fb814600c43108d2e81d3018c06e801d00060c0c3ff880919161fea06ec0630fee202c05380e10ff631d4404808b81f6037404540e180060432053c80b000628543ff4079821210e420880a700f10376213826100a212ba03cc1a500f1032610987fa8117022c34b8109084e098409c80cc8117105c084842704c212fa031c05f000600ca02fc303002f0bf400b87f880771ffc3ee87fd12de1fa2008c0df0032113c560805f0221001e3fb82050ff1000e00880630022059409e808b0006001c064816310121fec3fb87e90892))) (q (ReplayFast.packedGroup 6 0x321400a400f839a000a006c6bd0005002e2478014801316ac00140078006005400487e91016005c00085ab0d7a322c63a889517fe2d4466a8a6702d2001a004c017000207c401140018022000400b809f001600340048809003a098400d801f0022038c11f80f480172024000800b002e0064007401b800a098402882810181006600a80030032202400e82610d7a0d8c3f485b30ad2005400182ab029608ac0ee80f90c46070423d8588801f005c404800100160064007801b003a007e002801500060e7400f840d1012098401586bd06c61ff42478801190a0e444e584f90176055c0f5802505520cf416e4025802a000c35e87f9158e1b8c07b401f800a128c0fc401d8022084a005c00502460a341718029014a003a000c0010032007400b87e90fee202413080510572002c20780910ce500760088213002d002e40482b904c20d8c3fe889300161fe440084050881006e028809100f10006000801110120144091828d01c6006400d823f01ea0324130401b800a000c0b3804f005a08bc10e401980020044019401580221ffa005c00303960ae40054011800a004400e81f10036194405980b5001e0054001801902ca009c2678040802b00140018011016602d4007801d002e006c13985b3031e202c1ac8c750562052c0b487f702021e9c0858005002a12a40c68019081a0134047811a803700140018011002a20240c5839d003a16cc05980b50d7a0d8c00787fd00361fdc5af88010722000c59d801900a2052c07b81870db61b7401b401b800a000c00880b5002e007415880b3001e07c4159804700a2052c11580c701f207b4160801a803b007c00b8005002a00741808465010d007e00b801f0047202c63a8024803f001400880b3016a006440487e90246003c02880408023000c00280150952006411e802303e200bc051801d06f613bc08a801f01be07fc226844f032e23e40088257099e003c03d80d30d462a4c03581a1033e17c422f826500de01c453f82dd0836040c108402f804600e40178003002e09cc35e83510b660d640a08cd50992202c63a89dd000e1c1a017c023007219440f8802e807300e40028003002a13b426488090046006411e801706c60f344ee85e304c210a467089ef121e01b43fc81dd0fed00e600280151012062c01181f1003208f4254889701be28a4226819711f2003c0698011000a181c00a84a9003203ac0a981d3117a199c33485468023000417380108047008c3f48003000a00542778019047a12a422680d3003a045412b819715260dec06f800f014606cc03b402f800a000c00a8019047a12a401740238046009400b4023802e008c63a880a80471fa400280151012006411e8123004500de206811a805f007c06f844f11f2133c0a98b0e8023001400a84a90032225c0ff80108047001400a84a9003206040b3818501a5005600a8023005d009e00281650032009c25580810312036c0e240158002005c00a817d10160194180809d06a500be017801700fe0092017c0151015009600283890fd1007e00284ab01f9005600180150d7a16ac00f80ab09ba005c0be83530f5a0d64385827704de19642fe85f714560a8425b814716d613ec688401f802a007c011ca77002d007e00f847f0926008c3fe401f802a007c26e817d192a25dc32c852a804700140b881830fe1007e380808b003d006e0258244802b0014404801500b6320200ac001002a1fec26e817d12ee0d4c64a852b11162cd43838b3d04d6053c1ea86df1161005600088090036005200fc001000a000c3f6811d1055006e26e817d10fe0d6429580850496025c44540158fda00140008003023a20ac2d8812300320144071816702aa03bc020807500d60f3400786af096613744d589a90e16207436f8125015e035c19c83a8802703b4002400780061a1c371825b06510016000814d000a004c00380691015001e3ee8003002e004c00c86bd02ea00e41ac89691676092c0038a7102fe2cbc5ff87a70f6e1d645218633029e051c3b68771002a02ac0308049026e030c26481ff1001001e0008003002e00e44b483051676004c35e80051012062c13080a10ffa01644008391000e03dc3f482ed0dc6009413e87f88027005c00d880b02ca1f7400f80230ffa004c53887e88027059c00940238006005c01c817d10da16ac002898107f60c043fc8cd506a60d645758309011a1df42a887c7058a02f2009c0270025007e00280648027008402b4007800600042d8802305d2001a002c0051012000c3ee801702ea291458987f90602202c3d3831717110016000814d0fba0014405824d002d00160008003000a19443ee86c30dba006c0c5839d02761ff42d8802f05da005c4ee8b8f0fd2010c01b880107220d742528aa50a0e0f442038a7304e2026c00f81fd1536004a01bc0190db2024c02a81fe805f1f7400d80050047000c328812303161ff42d8839d00320144071815d02ce0a34020836900ea01ac0078549012a20042528cb1149d006e3ee8a87002d0016000814d000a202c00e87dd000a202c54487f70626220a002c0030fba2dac0c5813b0ffa16c4002801b10020e4400b87f70626142a00dc0030dba126c00b87f7159a1fa418984f902dd005e00087fa800b000c00087dd16d6062c3fe85b105d2001440080078006038c0548369006e) (q (ReplayFast.packedGroup 2 0xe00b80010012003400380110036095c18087f919a603ec01880a302ca1c5c27483cd0bc6014c66a800501aa3014001897b060e0a7c01087790eca003c15e83530ffa1e743c282150026002c00a8200800b0e2400240118022027a00ac12d0029000e0e480028037322c00a40138026109400a40198006) (ReplayFast.packedGroup 1 0x80170012001c008801b04ae335418080a30ca21fe466980030fd22f6c0238a6306a210343b483050896111c3e0803509f2188c400801919b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479279 : (runProg 6 (evenMask 217) (s2479279,get4 s2479279 0) p2479279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h26 h28 h58 h60 h64 h90 h94 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479279 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4026 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,Z2031,(R Z2776 u22 22)⟩,⟨(R u7 Z342 7),(R u86 Z1212 86),Z2230,(R u57 Z2920 57)⟩,⟨Z577,(R u94 (R u86 Z1535 86) 94),Z2389,Z3158⟩,⟨Z776,Z1753,Z2593,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u57 Z2067 57),(R u86 Z2799 86)⟩,⟨(R u1 Z401 1),(R u57 Z1250 57),Z2254,(R u121 Z2936 121)⟩,⟨Z637,Z1569,Z2435,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z843 65),Z1818,Z2647,Z3545⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,(R u94 (R u86 Z1120 86) 94),Z2150,Z2841⟩,⟨Z499,(R (R Z1366 u28 28) u155 155),(R u101 Z2316 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z713 7),Z1595,Z2484,Z3294⟩,⟨Z917,Z1870,(R u60 Z2665 60),Z3696⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4161,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1172 71),(R Z2194 u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨Z535,Z1426,(R u14 Z2347 14),(R u57 Z3111 57)⟩,⟨(R u71 Z751 71),(R u94 Z1644 94),Z2541,Z3323⟩,⟨Z952,(R u101 Z1933 101),(R Z2698 u124 124),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4030 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z2048,Z2784⟩,⟨(R u71 Z363 71),(R u86 Z1219 86),Z2234,(R u57 Z2924 57)⟩,⟨Z587,Z1555,(R Z2404 u39 39),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z791,(R Z1760 u97 97),(R Z2616 u179 179),Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u86 Z1050 86),(R u57 Z2080 57),Z2811⟩,⟨Z436,(R u121 Z1274 121),Z2262,(R u121 Z2940 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1579,(R (R Z2460 u64 64) u176 176),Z3246⟩,⟨Z864,(R Z1839 u164 164),Z2651,Z3635⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4136,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1135 7),Z2161,(R Z2855 u103 103)⟩,⟨Z509,Z1381,Z2329,(R u57 Z3013 57)⟩,⟨(R u7 Z720 7),Z1603,Z2488,Z3304⟩,⟨Z924,(R u101 Z1892 101),Z2676,Z3756⟩⟩,⟨⟨(R u7 Z304 7),Z1182,Z2218,Z2891⟩,⟨(R Z544 u67 67),(R (R Z1443 u90 90) u124 124),Z2358,(R u57 Z3118 57)⟩,⟨(R u14 Z761 14),Z1712,(R (R Z2565 u58 58) u178 178),Z3328⟩,⟨(R Z964 u67 67),(R u101 Z1938 101),(R u101 Z2729 101),(R (R Z3981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z1009,Z2055,Z2791⟩,⟨(R u71 Z368 71),(R u86 Z1223 86),(R u60 Z2239 60),(R u57 Z2928 57)⟩,⟨Z596,Z1559,Z2411,(R u94 Z3197 94)⟩,⟨Z803,Z1773,Z2627,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4075,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1062,(R u121 Z2106 121),Z2824⟩,⟨(R u14 Z453 14),(R u121 Z1280 121),(R Z2274 u124 124),(R u121 Z2944 121)⟩,⟨(R u14 Z659 14),Z1585,Z2469,Z3258⟩,⟨(R (R Z889 u22 22) u26 26),(R Z1844 u164 164),(R u60 Z2655 60),Z3651⟩⟩,⟨⟨⟨Z182,Z4143,Z182,Z182⟩,(R u7 Z1146 7),Z2167,Z2859⟩,⟨(R Z519 u3 3),Z1387,(R u14 Z2336 14),(R u121 Z3037 121)⟩,⟨(R Z728 u143 143),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),(R Z3311 u124 124)⟩,⟨(R Z938 u3 3),(R u37 Z1906 37),Z2683,Z3823⟩⟩,⟨⟨(R u71 Z330 71),Z1199,Z2222,Z2902⟩,⟨Z548,(R (R Z1469 u30 30) u157 157),Z2369,(R u121 Z3136 121)⟩,⟨Z768,Z1728,Z2578,Z3372⟩,⟨Z970,Z2011,Z2748,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,(R Z2059 u103 103),(R u86 Z2795 86)⟩,⟨Z387,Z1227,(R u60 Z2243 60),(R u121 Z2932 121)⟩,⟨(R u14 Z602 14),Z1564,Z2418,Z3211⟩,⟨(R u1 Z814 1),Z1799,Z2643,Z3505⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,(R u94 (R u86 Z1107 86) 94),(R (R Z2140 u58 58) u170 170),Z2833⟩,⟨(R (R Z491 u78 78) u90 90),(R (R Z1362 u28 28) u155 155),(R u37 Z2291 37),(R u121 Z2980 121)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1590,Z2478,Z3262⟩,⟨(R u86 Z902 86),Z1866,Z2660,Z3666⟩⟩,⟨⟨⟨Z186,Z4154,Z186,Z186⟩,(R u71 Z1163 71),Z2185,Z2875⟩,⟨Z525,Z1391,Z2343,(R u121 Z3041 121)⟩,⟨(R u71 Z742 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3318⟩,⟨Z945,(R u37 Z1910 37),Z2692,Z3866⟩⟩,⟨⟨(R u7 Z337 7),(R Z1205 u22 22),(R u60 Z2226 60),Z2909⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 Z1475 94),Z2382,(R u121 Z3143 121)⟩,⟨(R u14 Z772 14),(R Z1735 u33 33),Z2589,Z3384⟩,⟨(R (R Z994 u28 28) u148 148),Z2026,Z2758,(R (R Z4018 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4027 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1000,(R Z2033 u39 39),Z2780⟩,⟨(R u7 Z343 7),Z1213,(R u60 Z2231 60),(R u57 Z2921 57)⟩,⟨Z578,(R u94 (R u86 Z1541 86) 94),Z2392,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1754,Z2594,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u57 Z2070 57),Z2806⟩,⟨(R u65 Z415 65),(R u57 Z1251 57),Z2256,(R u121 Z2937 121)⟩,⟨Z638,Z1571,(R (R Z2456 u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z845 65),Z1822,Z2648,Z3610⟩⟩,⟨⟨⟨Z161,Z4113,Z161,Z161⟩,(R u94 (R u86 Z1122 86) 94),Z2152,Z2843⟩,⟨Z500,(R Z1367 u155 155),(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨(R u7 Z714 7),Z1597,Z2485,Z3298⟩,⟨Z919,(R u37 Z1885 37),Z2666,Z3752⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4163,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u71 Z1174 71),(R Z2195 u171 171),Z2888⟩,⟨Z538,Z1428,(R u14 Z2348 14),(R u57 Z3112 57)⟩,⟨Z754,(R u94 Z1646 94),Z2560,Z3324⟩,⟨Z954,(R u101 Z1934 101),Z2700,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4032 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z2051,(R u86 Z2786 86)⟩,⟨(R u71 Z365 71),(R u86 Z1220 86),(R u60 Z2235 60),(R u57 Z2925 57)⟩,⟨Z593,Z1556,(R Z2406 u39 39),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z794,(R Z1761 u97 97),(R Z2618 u179 179),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u86 Z1054 86),(R u121 Z2093 121),Z2813⟩,⟨Z440,(R u121 Z1276 121),Z2264,(R u121 Z2941 121)⟩,⟨(R (R Z650 u69 69) u78 78),Z1580,(R (R Z2461 u64 64) u176 176),Z3247⟩,⟨Z868,(R Z1840 u164 164),(R u60 Z2652 60),Z3644⟩⟩,⟨⟨⟨Z178,Z4138,Z178,Z178⟩,(R u7 Z1137 7),Z2164,(R Z2856 u103 103)⟩,⟨Z512,Z1384,Z2332,(R u57 Z3014 57)⟩,⟨(R u7 Z722 7),Z1604,(R u57 Z2490 57),Z3305⟩,⟨Z926,(R u101 Z1901 101),Z2677,Z3757⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,Z2219,Z2892⟩,⟨(R Z545 u67 67),(R (R Z1444 u90 90) u124 124),Z2361,(R u57 Z3123 57)⟩,⟨(R u14 Z762 14),Z1723,(R (R Z2567 u58 58) u178 178),Z3351⟩,⟨(R Z966 u67 67),(R u101 Z1939 101),(R u101 Z2732 101),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1011,Z2056,(R u86 Z2792 86)⟩,⟨(R u71 Z369 71),(R u86 Z1224 86),(R u60 Z2240 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z597,Z1560,Z2412,(R u94 Z3199 94)⟩,⟨Z804,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2630,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,(R u121 Z2109 121),(R Z2829 u39 39)⟩,⟨Z470,Z1341,Z2276,(R u121 Z2945 121)⟩,⟨(R u14 Z665 14),Z1586,Z2470,Z3259⟩,⟨(R u86 Z891 86),Z1845,(R u60 Z2656 60),Z3661⟩⟩,⟨⟨⟨Z183,Z4145,Z183,Z183⟩,(R u7 Z1148 7),Z2168,Z2862⟩,⟨Z520,Z1388,(R u14 Z2339 14),(R u121 Z3038 121)⟩,⟨(R u71 Z736 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),(R Z3313 u124 124)⟩,⟨(R Z940 u3 3),(R u37 Z1907 37),Z2685,Z3824⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1200,Z2223,Z2906⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),Z2372,(R u121 Z3137 121)⟩,⟨(R u14 Z769 14),Z1729,Z2579,Z3373⟩,⟨Z971,Z2022,Z2753,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4048,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1018,(R Z2060 u103 103),Z2796⟩,⟨(R u1 Z389 1),Z1228,Z2250,(R u121 Z2933 121)⟩,⟨(R u14 Z605 14),Z1565,(R Z2430 u103 103),Z3225⟩,⟨(R u1 Z821 1),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2644,Z3506⟩⟩,⟨⟨⟨Z157,Z4108,Z157,Z157⟩,(R u94 (R u86 Z1110 86) 94),(R (R Z2141 u58 58) u170 170),Z2834⟩,⟨Z493,(R (R Z1363 u28 28) u155 155),(R Z2299 u173 173),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z705,Z1591,Z2479,Z3263⟩,⟨(R u86 Z903 86),Z1867,(R u60 Z2661 60),Z3668⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,(R u71 Z1165 71),Z2188,(R (R Z2880 u64 64) u184 184)⟩,⟨Z526,Z1392,(R u14 Z2344 14),Z3105⟩,⟨(R u71 Z745 71),(R u94 Z1634 94),(R u121 Z2525 121),Z3319⟩,⟨Z947,(R u37 Z1911 37),(R Z2694 u124 124),Z3868⟩⟩,⟨⟨(R u7 Z339 7),(R Z1206 u22 22),Z2227,Z2910⟩,⟨Z573,Z1499,Z2383,(R u121 Z3144 121)⟩,⟨(R u14 Z773 14),(R Z1737 u33 33),Z2590,Z3385⟩,⟨(R (R Z995 u28 28) u148 148),Z2028,Z2764,(R (R Z4019 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4028 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R Z2034 u39 39),Z2781⟩,⟨(R u7 Z344 7),Z1215,Z2232,(R u57 Z2922 57)⟩,⟨Z579,Z1553,Z2394,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z778,Z1755,Z2613,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u57 Z2074 57),Z2807⟩,⟨(R u65 Z422 65),(R u57 Z1253 57),Z2258,(R u121 Z2938 121)⟩,⟨Z644,Z1572,(R (R Z2458 u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z849 65),Z1825,(R u60 Z2649 60),Z3613⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4132,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u86 Z1125 86),Z2154,Z2850⟩,⟨Z503,Z1378,(R u101 Z2322 101),(R u57 Z3011 57)⟩,⟨(R u7 Z716 7),Z1598,Z2486,Z3299⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2667 60),Z3753⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4164,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u71 Z1175 71),Z2201,Z2889⟩,⟨(R Z540 u67 67),Z1437,(R u14 Z2349 14),(R u57 Z3116 57)⟩,⟨Z758,(R u94 Z1647 94),(R (R Z2562 u58 58) u178 178),Z3325⟩,⟨Z958,(R u101 Z1936 101),(R u37 Z2703 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4033 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1005,Z2053,(R u86 Z2788 86)⟩,⟨(R u71 Z366 71),(R u86 Z1221 86),Z2236,(R u57 Z2926 57)⟩,⟨Z594,Z1557,(R Z2408 u39 39),(R u94 Z3188 94)⟩,⟨Z801,(R Z1763 u97 97),(R Z2619 u179 179),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u86 Z1056 86),(R u121 Z2096 121),Z2815⟩,⟨(R u14 Z441 14),(R u121 Z1277 121),Z2267,(R u121 Z2942 121)⟩,⟨(R u14 Z653 14),Z1583,Z2463,Z3255⟩,⟨Z880,(R Z1842 u164 164),Z2653,Z3645⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,(R u7 Z1139 7),Z2165,(R Z2857 u103 103)⟩,⟨(R Z514 u3 3),Z1385,(R u14 Z2333 14),(R u57 Z3015 57)⟩,⟨(R u7 Z723 7),Z1606,(R u57 Z2493 57),Z3306⟩,⟨Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2679,Z3816⟩⟩,⟨⟨(R u71 Z320 71),Z1189,Z2220,Z2895⟩,⟨Z546,(R (R Z1446 u90 90) u124 124),Z2366,(R u57 Z3124 57)⟩,⟨Z764,Z1724,Z2568,Z3353⟩,⟨(R Z968 u67 67),(R u101 Z1940 101),(R u101 Z2738 101),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,Z2057,Z2793⟩,⟨(R u71 Z370 71),Z1225,Z2241,(R u121 Z2930 121)⟩,⟨Z598,Z1562,Z2414,(R u94 Z3200 94)⟩,⟨(R Z805 u78 78),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2641,Z3500⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,(R Z1075 u69 69),Z2117,(R Z2830 u39 39)⟩,⟨Z481,Z1355,(R u37 Z2278 37),(R u121 Z2977 121)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1588,Z2472,Z3260⟩,⟨Z894,Z1861,Z2657,Z3663⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,(R u7 Z1149 7),Z2169,Z2863⟩,⟨Z522,Z1389,Z2341,(R u121 Z3039 121)⟩,⟨(R u71 Z739 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2516 121),(R Z3316 u124 124)⟩,⟨(R Z943 u3 3),(R u37 Z1908 37),Z2686,Z3825⟩⟩,⟨⟨Z334,Z1201,Z2224,Z2907⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1471 u30 30) u157 157),(R Z2379 u78 78),(R u121 Z3138 121)⟩,⟨(R u14 Z770 14),Z1732,Z2580,Z3380⟩,⟨Z982,Z2023,Z2754,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R Z2061 u103 103),(R u86 Z2797 86)⟩,⟨(R u1 Z392 1),Z1235,Z2251,(R u121 Z2934 121)⟩,⟨(R u14 Z609 14),Z1566,(R Z2432 u103 103),Z3231⟩,⟨(R u1 Z823 1),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2645,Z3519⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,(R u94 (R u86 Z1113 86) 94),(R (R Z2143 u58 58) u170 170),Z2837⟩,⟨Z496,(R (R Z1364 u28 28) u155 155),(R u101 Z2304 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z707 7),Z1592,Z2482,Z3292⟩,⟨Z906,Z1868,(R u60 Z2662 60),Z3670⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4157,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u71 Z1167 71),(R Z2191 u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨Z529,Z1393,(R u14 Z2345 14),(R u57 Z3106 57)⟩,⟨(R u71 Z748 71),(R u94 Z1636 94),(R u121 Z2529 121),Z3321⟩,⟨Z948,(R u37 Z1913 37),(R Z2695 u124 124),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z340 7),(R u86 Z1209 86),Z2228,Z2911⟩,⟨Z574,(R u94 (R u86 Z1528 86) 94),Z2385,(R u121 Z3149 121)⟩,⟨(R u14 Z774 14),Z1749,Z2591,Z3386⟩,⟨(R (R Z996 u28 28) u148 148),Z2029,Z2767,(R (R Z4022 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4029 u26 26) u90 90),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1002,(R Z2035 u39 39),(R u86 Z2783 86)⟩,⟨(R u71 Z362 71),Z1217,(R u60 Z2233 60),(R u57 Z2923 57)⟩,⟨Z581,Z1554,Z2401,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z790,Z1758,(R Z2615 u179 179),Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1046 u5 5) u22 22),(R u57 Z2076 57),Z2808⟩,⟨(R u65 Z424 65),(R u57 Z1254 57),Z2260,(R u121 Z2939 121)⟩,⟨(R (R Z646 u69 69) u78 78),Z1577,(R (R Z2459 u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨Z859,Z1831,Z2650,Z3632⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4134,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1132 7),Z2158,(R Z2853 u103 103)⟩,⟨Z505,Z1379,Z2325,(R u57 Z3012 57)⟩,⟨(R u7 Z719 7),Z1600,Z2487,Z3300⟩,⟨Z922,(R u101 Z1891 101),Z2674,Z3754⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4167,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1177,Z2217,Z2890⟩,⟨(R Z541 u67 67),(R (R Z1442 u90 90) u124 124),Z2356,(R u57 Z3117 57)⟩,⟨(R u14 Z759 14),Z1657,(R (R Z2563 u58 58) u178 178),Z3327⟩,⟨Z961,(R u101 Z1937 101),(R u37 Z2712 37),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4034,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1006,Z2054,Z2790⟩,⟨(R u71 Z367 71),(R u86 Z1222 86),(R u60 Z2237 60),(R u57 Z2927 57)⟩,⟨Z595,Z1558,Z2409,(R u94 Z3193 94)⟩,⟨Z802,Z1765,Z2626,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u86 Z1058 86),(R u121 Z2100 121),Z2817⟩,⟨(R u14 Z451 14),(R u121 Z1279 121),(R Z2270 u124 124),(R u121 Z2943 121)⟩,⟨(R u14 Z656 14),Z1584,Z2466,Z3257⟩,⟨(R (R Z885 u22 22) u26 26),(R Z1843 u164 164),Z2654,Z3647⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R u7 Z1145 7),Z2166,(R Z2858 u103 103)⟩,⟨(R Z515 u3 3),Z1386,Z2335,(R u121 Z3036 121)⟩,⟨(R u7 Z725 7),Z1614,(R u57 Z2497 57),Z3310⟩,⟨Z935,Z1905,Z2680,Z3820⟩⟩,⟨⟨(R u71 Z321 71),Z1191,Z2221,Z2896⟩,⟨Z547,(R (R Z1468 u30 30) u157 157),Z2367,(R u121 Z3132 121)⟩,⟨Z765,Z1726,Z2573,Z3359⟩,⟨(R Z969 u67 67),Z1957,(R u101 Z2740 101),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R Z2058 u103 103),(R u86 Z2794 86)⟩,⟨Z386,Z1226,(R u60 Z2242 60),(R u121 Z2931 121)⟩,⟨Z599,Z1563,Z2415,Z3205⟩,⟨Z811,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2642,Z3501⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u94 (R u86 Z1104 86) 94),(R (R Z2138 u58 58) u170 170),(R Z2832 u39 39)⟩,⟨(R (R Z487 u78 78) u90 90),Z1358,(R u37 Z2285 37),(R u121 Z2978 121)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1589,Z2474,Z3261⟩,⟨(R u86 Z897 86),Z1865,(R u60 Z2658 60),Z3665⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,(R u71 Z1161 71),Z2170,Z2869⟩,⟨Z523,Z1390,(R u14 Z2342 14),(R u121 Z3040 121)⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3317⟩,⟨Z944,(R u37 Z1909 37),Z2689,Z3854⟩⟩,⟨⟨(R u7 Z335 7),Z1202,Z2225,Z2908⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R Z2380 u78 78),(R u121 Z3142 121)⟩,⟨(R u14 Z771 14),(R Z1734 u33 33),Z2588,Z3382⟩,⟨(R (R Z992 u28 28) u148 148),Z2025,Z2755,(R (R Z4017 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2064,(R u86 Z2798 86)⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),Z2253,(R u121 Z2935 121)⟩,⟨(R Z625 u5 5),Z1568,(R Z2434 u103 103),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z840 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2646,Z3524⟩⟩,⟨⟨⟨Z159,Z4110,Z159,Z159⟩,(R u94 (R u86 Z1119 86) 94),Z2148,Z2839⟩,⟨Z497,(R (R Z1365 u28 28) u155 155),(R u101 Z2311 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z710 7),Z1594,Z2483,Z3293⟩,⟨(R u86 Z909 86),Z1869,(R u60 Z2664 60),Z3689⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4158,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u71 Z1169 71),(R Z2193 u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨Z531,Z1425,Z2346,(R u57 Z3110 57)⟩,⟨(R u71 Z749 71),Z1641,(R u121 Z2532 121),Z3322⟩,⟨Z950,(R u101 Z1932 101),(R Z2697 u124 124),Z3943⟩⟩,⟨⟨(R u7 Z341 7),(R u86 Z1210 86),(R u60 Z2229 60),(R u57 Z2919 57)⟩,⟨Z576,(R u94 Z1530 94),Z2388,(R u121 Z3150 121)⟩,⟨Z775,Z1752,Z2592,Z3388⟩,⟨Z997,Z2030,Z2770,(R (R Z4025 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479279 ok2479279)
