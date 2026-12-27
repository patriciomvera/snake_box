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
private def s2479316 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1581121) (lf 128108474212521) (lf 123159664394326)) (node (lf 5905842201) (lf 132506252353737) (lf 974899) (lf 5905842201)) (node (lf 127005875314855) (lf 119311441764505) (lf 139105067180253) (lf 127005875314855)) (node (lf 3959873587) (lf 123709622460577) (lf 105563317338136) (lf 3959873587))) (node (node (lf 92919001325701) (lf 125908377215173) (lf 13429734148749317144652) (lf 138554572243056)) (node (lf 120407194820755) (lf 14698569875) (lf 2023603) (lf 120407194820755)) (node (lf 128104984289445) (lf 14698569883) (lf 9445881521099734106334) (lf 128104984289445)) (node (lf 7919353911) (lf 1876069) (lf 123156577386536) (lf 7919353911))) (node (node (lf 9731940489) (lf 57180510879817) (lf 16980484301) (lf 9731940489)) (node (lf 6510092321) (lf 9002984002601856041108) (lf 8523800679) (lf 6510092321)) (node (lf 1941669) (lf 139103322218701) (lf 1157564759124345056) (lf 1941669)) (node (lf 106115288719513) (lf 64878166204514) (lf 139650191573046) (lf 106115288719513))) (node (node (lf 83572884127876) (lf 7315628109) (lf 508967238281003088) (lf 83572884127876)) (node (lf 8338730055520019054755) (lf 48934106603593) (lf 8389615675) (lf 8338730055520019054755)) (node (lf 106114751783081) (lf 1144036915530088606) (lf 1376296) (lf 106114751783081)) (node (lf 106115691405495) (lf 7047274537) (lf 138551351017536) (lf 106115691405495)))) (node (node (node (lf 10000343173) (lf 12953575601) (lf 1080992019110232232) (lf 138552827412566)) (node (lf 119307280507029) (lf 1080987069898653896) (lf 811091) (lf 119307280507029)) (node (lf 1035923583082487970) (lf 123709622493385) (lf 17249050845) (lf 1035923583082487970)) (node (lf 12550824099) (lf 9445746397716005126304) (lf 123155503644696) (lf 12550824099))) (node (node (lf 110511187435657) (lf 117111747289221) (lf 139104127639781) (lf 110511187435657)) (node (lf 2214813717) (lf 414379549934632980) (lf 1859795) (lf 2214813717)) (node (lf 8560118009301034123428) (lf 68725987057755) (lf 9445881518900173848766) (lf 8560118009301034123428)) (node (lf 100617327796375) (lf 468429893160960036) (lf 138549740404776) (lf 100617327796375))) (node (node (lf 14027202705) (lf 7969930299079227113608) (lf 140203907735787) (lf 14027202705)) (node (lf 123708011454623) (lf 531476438982516818) (lf 7986798647) (lf 123708011454623)) (node (lf 16040468655) (lf 1826911) (lf 3326257) (lf 16040468655)) (node (lf 105565532782744) (lf 9076870068535266394278) (lf 117660227125306) (lf 105565532782744))) (node (node (lf 118207768879251) (lf 14832738501) (lf 141303419347177) (lf 118207768879251)) (node (lf 11342749859) (lf 5973401673) (lf 16980599003) (lf 11342749859)) (node (lf 11879653521) (lf 436900846807679008) (lf 1638472) (lf 11879653521)) (node (lf 106115691372719) (lf 7584161865) (lf 125357748158536) (lf 106115691372719)))) (node (node (node (lf 11074117765) (lf 17248559281) (lf 16846282987) (lf 139653010145376)) (node (lf 119307280490633) (lf 1728595) (lf 2023669) (lf 119307280490633)) (node (lf 6979715113) (lf 1008925627905638600) (lf 572024230805094494) (lf 6979715113)) (node (lf 409620) (lf 6913040483) (lf 138548666662936) (lf 409620))) (node (node (lf 900812294115631236) (lf 1026937276964839556) (lf 132507057823949) (lf 900812294115631236)) (node (lf 12819095707) (lf 121510330785989) (lf 16980549861) (lf 12819095707)) (node (lf 8560118009301034107016) (lf 8389402717) (lf 141304359002305) (lf 8560118009301034107016)) (node (lf 135801968320663) (lf 9003074085041039229092) (lf 109963377180726) (lf 135801968320663))) (node (node (lf 7748434236364146507923) (lf 8560262142083443753096) (lf 140203773485287) (lf 7748434236364146507923)) (node (lf 123708011454609) (lf 122609976533143) (lf 17114783927) (lf 123708011454609)) (node (lf 16040452263) (lf 123710025195735) (lf 3260747) (lf 16040452263)) (node (lf 16980123835) (lf 9076870067985174806694) (lf 138550948364346) (lf 16980123835))) (node (node (lf 100615985488019) (lf 14832738445) (lf 9445818464107210014896) (lf 100615985488019)) (node (lf 15369314469) (lf 5973385289) (lf 17114816699) (lf 15369314469)) (node (lf 16174686353) (lf 141302345490653) (lf 1867876) (lf 16174686353)) (node (lf 140200686117023) (lf 132506789404901) (lf 139651399532616) (lf 140200686117023)))) (node (node (node (lf 13221798021) (lf 1459212463857270853) (lf 68726792478821) (lf 139653278580836)) (node (lf 7969822186296669536392) (lf 14698586323) (lf 2007219) (lf 7969822186296669536392)) (node (lf 97318121824393) (lf 14967087323) (lf 141304358756543) (lf 97318121824393)) (node (lf 1499191) (lf 15369789603) (lf 105564391079976) (lf 1499191))) (node (node (lf 1302673) (lf 15436792007) (lf 16175177933) (lf 1302673)) (node (lf 8191210140627843104918) (lf 121510330671253) (lf 1040503) (lf 8191210140627843104918)) (node (lf 1053944579064422562) (lf 139103322218715) (lf 141304224686305) (lf 1053944579064422562)) (node (lf 9076626847213796245654) (lf 9003074085041038983332) (lf 125356540198966) (lf 9076626847213796245654))) (node (node (lf 5704458261) (lf 1925339) (lf 1144046262788374702) (lf 5704458261)) (node (lf 12013838499) (lf 9076770979996205891734) (lf 2056315) (lf 12013838499)) (node (lf 62126769446953) (lf 140202833862815) (lf 3318163) (lf 62126769446953)) (node (lf 35738356244535) (lf 57731273498697) (lf 117660629778496) (lf 35738356244535))) (node (node (lf 963870386419851410) (lf 114912724066449) (lf 9445818463007429755056) (lf 963870386419851410)) (node (lf 100616656707747) (lf 6510288921) (lf 8389607532) (lf 100616656707747)) (node (lf 132504104607889) (lf 123710025113761) (lf 2080894) (lf 132504104607889)) (node (lf 140200551833775) (lf 132506789404841) (lf 126458065109076) (lf 140200551833775))))) (node (node (node (node (lf 1335429) (lf 4362584112) (lf 132506789159081) (lf 125358687682646)) (node (lf 48380659310612) (lf 123709085524113) (lf 1007715) (lf 48380659310612)) (node (lf 100617059360931) (lf 123709622509769) (lf 16980599021) (lf 100617059360931)) (node (lf 12550856883) (lf 9445746397716005191888) (lf 109961363914776) (lf 12550856883))) (node (node (lf 110511187370117) (lf 117111478853765) (lf 132507057873125) (lf 139654083887216)) (node (lf 102265185853586) (lf 1744981) (lf 2056419) (lf 102265185853586)) (node (lf 128104447385737) (lf 16846119067) (lf 9445881521099734106302) (lf 128104447385737)) (node (lf 105015777091763) (lf 59930162274341) (lf 125355600674856) (lf 105015777091763))) (node (node (lf 10805715081) (lf 468422745127460932) (lf 1957999) (lf 10805715081)) (node (lf 53330676293657) (lf 9003002017000365523092) (lf 8523800663) (lf 53330676293657)) (node (lf 1941645) (lf 139103053717709) (lf 1157564758318907584) (lf 1941645)) (node (lf 101717107875993) (lf 64878568865895) (lf 105565599039546) (lf 101717107875993))) (node (node (lf 116558232961156) (lf 14027432133) (lf 132507192107217) (lf 116558232961156)) (node (lf 1351717) (lf 5973401685) (lf 8523833403) (lf 1351717)) (node (lf 132503030849705) (lf 1843297) (lf 1490998) (lf 132503030849705)) (node (lf 106115691405487) (lf 7584161893) (lf 139650862661696) (lf 106115691405487)))) (node (node (node (lf 11074084997) (lf 17248559295) (lf 7449976939) (lf 139652339056726)) (node (lf 88520954929289) (lf 1008921229187940496) (lf 811059) (lf 88520954929289)) (node (lf 1035927981531652258) (lf 123709622493337) (lf 9445872513900345131228) (lf 1035927981531652258)) (node (lf 12550824083) (lf 9445746397715736690848) (lf 125354526933016) (lf 12550824083))) (node (node (lf 110512261177481) (lf 125908377182341) (lf 15906726117) (lf 110512261177481)) (node (lf 10805829783) (lf 396363501956268052) (lf 1859763) (lf 10805829783)) (node (lf 8560081976655523119240) (lf 8389369947) (lf 9408965512754617893054) (lf 8560081976655523119240)) (node (lf 105015642742935) (lf 130307766132963) (lf 139649252048936) (lf 105015642742935))) (node (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 140203907735783) (lf 7674638256168252833928)) (node (lf 106113677861009) (lf 531476438982516818) (lf 7986667575) (lf 106113677861009)) (node (lf 11745452199) (lf 69825498701911) (lf 3350935) (lf 11745452199)) (node (lf 549473243359494170) (lf 8781695141208057757862) (lf 123157785346106) (lf 549473243359494170))) (node (node (lf 100615985504407) (lf 15906480325) (lf 132507057856721) (lf 100615985504407)) (node (lf 125905424130211) (lf 5973401625) (lf 16980598971) (lf 125905424130211)) (node (lf 16174686377) (lf 436899747296051232) (lf 1736788) (lf 16174686377)) (node (lf 106115691372703) (lf 7584161833) (lf 126457259802696) (lf 106115691372703)))) (node (node (node (lf 13221601413) (lf 9445602264933327044768) (lf 9224444023324234498218) (lf 126459138850916)) (node (lf 6789122479188201341064) (lf 5839167571) (lf 2056437) (lf 6789122479188201341064)) (node (lf 97318121824421) (lf 977398781112287384) (lf 572024230805094462) (lf 97318121824421)) (node (lf 3355738132) (lf 7181492323) (lf 139648178307096) (lf 3355738132))) (node (node (lf 9731940485) (lf 127008023060679) (lf 16175177957) (lf 9731940485)) (node (lf 12819095703) (lf 121510330785941) (lf 16980549845) (lf 12819095703)) (node (lf 11745452195) (lf 8389369941) (lf 141304358904033) (lf 11745452195)) (node (lf 7010591510958326464662) (lf 8707908163813707907236) (lf 116560447045686) (lf 7010591510958326464662))) (node (node (lf 1220629) (lf 181426532859980) (lf 140203773452463) (lf 1220629)) (node (lf 864779649745617040) (lf 9076798002144061571270) (lf 16577781975) (lf 864779649745617040)) (node (lf 16040583343) (lf 140202833862875) (lf 3293515) (lf 16040583343)) (node (lf 2072763) (lf 1908841) (lf 139650460008506) (lf 2072763))) (node (node (lf 118209782145171) (lf 1712209) (lf 8892402629997261095088) (lf 118209782145171)) (node (lf 125905424130181) (lf 5973385241) (lf 2072701) (lf 125905424130181)) (node (lf 106114751733905) (lf 123710025212065) (lf 1884262) (lf 106114751733905)) (node (lf 140200551866551) (lf 128108608659657) (lf 117661971955796) (lf 140200551866551)))) (node (node (node (lf 84122371432581) (lf 117111747322053) (lf 68727060930661) (lf 131956831289446)) (node (lf 7969822190145161576584) (lf 14295916691) (lf 2056439) (lf 7969822190145161576584)) (node (lf 128104984289447) (lf 16846135515) (lf 140204578693311) (lf 128104984289447)) (node (lf 4161200178) (lf 15772475619) (lf 109962437656616) (lf 4161200178))) (node (node (lf 1433745) (lf 1646665) (lf 139104127590605) (lf 1433745)) (node (lf 1318945) (lf 9003002018649834406084) (lf 974951) (lf 1318945)) (node (lf 1450155) (lf 139103053766869) (lf 141304224686273) (lf 1450155)) (node (lf 9076653869361651826838) (lf 1892455) (lf 126456051843126) (lf 9076653869361651826838))) (node (node (lf 696341) (lf 15705260236) (lf 1144046262788341934) (lf 696341)) (node (lf 11476983971) (lf 9076798002144061472918) (lf 8523849851) (lf 11476983971)) (node (lf 167133284016168) (lf 140202699612375) (lf 3309933) (lf 167133284016168)) (node (lf 69823350956091) (lf 7584161895) (lf 125357211287616) (lf 69823350956091))) (node (node (lf 1253401) (lf 132506252353741) (lf 1007735) (lf 1253401)) (node (lf 127004935774371) (lf 5973286937) (lf 8389607516) (lf 127004935774371)) (node (lf 1466419) (lf 123709890961617) (lf 92369177608216) (lf 1466419)) (node (lf 140200551833759) (lf 128108608430249) (lf 131955623329876) (lf 140200551833759))))) (node (node (node (node (lf 10872832132) (lf 4362584096) (lf 1080992019110461640) (lf 126458199326806)) (node (lf 88520954929301) (lf 132505178546321) (lf 1007699) (lf 88520954929301)) (node (lf 127005875298467) (lf 123709622509721) (lf 17249050869) (lf 127005875298467)) (node (lf 12282388643) (lf 8302034753247350751392) (lf 116558433779736) (lf 12282388643))) (node (node (lf 110512261111941) (lf 125907571875973) (lf 139104396091627) (lf 139654889193596)) (node (lf 119859250970779) (lf 51132995510293) (lf 2056403) (lf 119859250970779)) (node (lf 128105521160329) (lf 9224371956933029675162) (lf 9445881521099733975230) (lf 128105521160329)) (node (lf 105015642841255) (lf 486445941139456068) (lf 126455112319016) (lf 105015642841255))) (node (node (lf 11879587985) (lf 128107668971721) (lf 69826572574823) (lf 11879587985)) (node (lf 106113677910169) (lf 9003002018649834291348) (lf 8523800631) (lf 106113677910169)) (node (lf 1062946280492531852) (lf 1135030266232520908) (lf 3285391) (lf 1062946280492531852)) (node (lf 106115288604825) (lf 131407143297191) (lf 109963645616186) (lf 106115288604825))) (node (node (lf 87421443301523) (lf 14832771277) (lf 141303419363561) (lf 87421443301523)) (node (lf 6778331173) (lf 48934106603545) (lf 17114833147) (lf 6778331173)) (node (lf 132504104607919) (lf 436900847076180048) (lf 1523770) (lf 132504104607919)) (node (lf 106115691405471) (lf 7047258185) (lf 116561655005256) (lf 106115691405471)))) (node (node (node (lf 13221568645) (lf 141300197744817) (lf 7315742819) (lf 125359358771296)) (node (lf 119307817394327) (lf 1080978823225868432) (lf 679987) (lf 119307817394327)) (node (lf 1384489) (lf 119311307448473) (lf 2089087) (lf 1384489)) (node (lf 3422855189) (lf 9445746396616225063072) (lf 126454038577176) (lf 3422855189))) (node (node (lf 110512261243017) (lf 954875284611965060) (lf 16980484331) (lf 110512261243017)) (node (lf 12819112095) (lf 414377900465750036) (lf 1728691) (lf 12819112095)) (node (lf 8560118005452542083208) (lf 68725987057749) (lf 141304359002353) (lf 8560118005452542083208)) (node (lf 135802505322663) (lf 134706081112293) (lf 102266795671606) (lf 135802505322663))) (node (node (lf 10134659219) (lf 8560262138234951729288) (lf 132507192058031) (lf 10134659219)) (node (lf 123705863905425) (lf 64877092331602) (lf 17114783975) (lf 123705863905425)) (node (lf 12819226795) (lf 69825364451415) (lf 3227973) (lf 12819226795)) (node (lf 12819325099) (lf 9076843046387410583718) (lf 125356808634426) (lf 12819325099))) (node (node (lf 118208171548823) (lf 13758931085) (lf 141303419314385) (lf 118208171548823)) (node (lf 15369281699) (lf 53332287332425) (lf 17114816747) (lf 15369281699)) (node (lf 12953460881) (lf 123710025212121) (lf 1753174) (lf 12953460881)) (node (lf 140200686117047) (lf 62129453998121) (lf 131954818023496) (lf 140200686117047)))) (node (node (node (lf 11074183301) (lf 1613893) (lf 1941613) (lf 131956697071716)) (node (lf 7969714099905612644488) (lf 6107619411) (lf 2007267) (lf 7969714099905612644488)) (node (lf 92919941079177) (lf 1794139) (lf 572024230804963390) (lf 92919941079177)) (node (lf 3355738132) (lf 15504023779) (lf 100066832859176) (lf 3355738132))) (node (node (lf 13758505101) (lf 14362935495) (lf 139104396091597) (lf 13758505101)) (node (lf 14966579351) (lf 121510599237829) (lf 16443547861) (lf 14966579351)) (node (lf 15771984035) (lf 8389369933) (lf 141304358904001) (lf 15771984035)) (node (lf 9076653869361651925158) (lf 9003056068993060733092) (lf 117659958689846) (lf 9076653869361651925158))) (node (node (lf 204821) (lf 1794253) (lf 1144046262788374758) (lf 204821)) (node (lf 11208532131) (lf 8191327264458147414166) (lf 16577781943) (lf 11208532131)) (node (lf 8781505959783715651750) (lf 140202833862871) (lf 3342667) (lf 8781505959783715651750)) (node (lf 2072769) (lf 62129454243941) (lf 109964048269376) (lf 2072769))) (node (node (lf 118209782210711) (lf 62128917192777) (lf 9445818464107209818288) (lf 118209782210711)) (node (lf 15369281669) (lf 6510288969) (lf 68727732019293) (lf 15369281669)) (node (lf 132504104607913) (lf 123710025179345) (lf 1966192) (lf 132504104607913)) (node (lf 140200551866543) (lf 128108608659625) (lf 123159530176596) (lf 140200551866543)))) (node (node (node (lf 92918464454789) (lf 125907840344261) (lf 68727060930637) (lf 138553901154406)) (node (lf 7969822190145161560200) (lf 14698602707) (lf 2023651) (lf 7969822190145161560200)) (node (lf 101716168335497) (lf 14967070931) (lf 140204310388927) (lf 101716168335497)) (node (lf 64875347238962) (lf 15504007331) (lf 116559507521576) (lf 64875347238962))) (node (node (lf 1433759) (lf 468422745127460932) (lf 16980484325) (lf 1433759)) (node (lf 4362346521) (lf 8117540287063797563540) (lf 974935) (lf 4362346521)) (node (lf 1400997) (lf 123709890928845) (lf 141304224555201) (lf 1400997)) (node (lf 9076653868811560468630) (lf 531485236149411938) (lf 131953610063926) (lf 9076653868811560468630))) (node (node (lf 117108257235091) (lf 7315529805) (lf 1144045712696983726) (lf 117108257235091)) (node (lf 12013854883) (lf 9076798001593970114710) (lf 8389615723) (lf 12013854883)) (node (lf 12953460911) (lf 140202699579551) (lf 3252619) (lf 12953460911)) (node (lf 69823350956087) (lf 62129454243913) (lf 126456722931776) (lf 69823350956087))) (node (node (lf 48380659310612) (lf 123709085556881) (lf 974947) (lf 48380659310612)) (node (lf 100617059377319) (lf 123709622509781) (lf 8389492828) (lf 100617059377319)) (node (lf 450611) (lf 123709890961569) (lf 100065759117336) (lf 450611)) (node (lf 7084410014100092207262) (lf 132506789388489) (lf 138552693194836) (lf 7084410014100092207262))))) (node (node (node (node (lf 9463472261) (lf 4362469408) (lf 1049465172316979368) (lf 131955757547606)) (node (lf 84122774184073) (lf 132506252353681) (lf 1007667) (lf 84122774184073)) (node (lf 127005875364007) (lf 119311441666201) (lf 17249050861) (lf 127005875364007)) (node (lf 12282388627) (lf 9445746397716005191840) (lf 117657945423896) (lf 12282388627))) (node (node (lf 92919001391241) (lf 125908377247941) (lf 16175177963) (lf 92919001391241)) (node (lf 119859250946194) (lf 414379549934633028) (lf 2056371) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 1810525) (lf 9445881521099197104318) (lf 6789194545579406164104)) (node (lf 105015642841239) (lf 486445941139456036) (lf 131952670539816) (lf 105015642841239))) (node (node (lf 14027071633) (lf 8560262142083443769540) (lf 132507192090855) (lf 14027071633)) (node (lf 123705863954585) (lf 1761367) (lf 7986798679) (lf 123705863954585)) (node (lf 12819243183) (lf 1135028616763703500) (lf 3227941) (lf 12819243183)) (node (lf 105565532897448) (lf 9076870068535266394310) (lf 116560715481146) (lf 105565532897448))) (node (node (lf 100615582834835) (lf 15906513101) (lf 132507192074449) (lf 100615582834835)) (node (lf 160535408869413) (lf 6510288983) (lf 16980599019) (lf 160535408869413)) (node (lf 12953460905) (lf 436900847076180000) (lf 1572928) (lf 12953460905)) (node (lf 140200686117051) (lf 7047258153) (lf 117661166649416) (lf 140200686117051)))) (node (node (node (lf 10000375941) (lf 12953526433) (lf 16040960235) (lf 126458870415456)) (node (lf 119307280507017) (lf 1080987069898653840) (lf 549504032302579762) (lf 119307280507017)) (node (lf 6979657764) (lf 123709622395033) (lf 69826438225983) (lf 6979657764)) (node (lf 409636) (lf 1859683) (lf 131951596797976) (lf 409636))) (node (node (lf 900803498022609028) (lf 1026932878649892996) (lf 139104396091621) (lf 900803498022609028)) (node (lf 14966595743) (lf 414379549934518292) (lf 9224480056518695862450) (lf 14966595743)) (node (lf 8560118009301034123400) (lf 6510321749) (lf 141304359002337) (lf 8560118009301034123400)) (node (lf 135802505322647) (lf 9003074085041039229124) (lf 105565330604086) (lf 135802505322647))) (node (node (lf 12013723795) (lf 8560262142083443769480) (lf 140203907735727) (lf 12013723795)) (node (lf 123708011454617) (lf 122610110881991) (lf 17114783959) (lf 123708011454617)) (node (lf 12819226791) (lf 1576312652513886294) (lf 3244363) (lf 12819226791)) (node (lf 1581243) (lf 9076870068535266164902) (lf 131953878499386) (lf 1581243))) (node (node (lf 118209782161559) (lf 15906611405) (lf 9445818464107210014928) (lf 118209782161559)) (node (lf 11342749829) (lf 6510288981) (lf 17114816731) (lf 11342749829)) (node (lf 16174817457) (lf 123710025212113) (lf 1835104) (lf 16174817457)) (node (lf 140200686117039) (lf 7047028777) (lf 138551887888456) (lf 140200686117039)))) (node (node (node (lf 13221666949) (lf 55531042054213) (lf 68727060930667) (lf 138553766936676)) (node (lf 7969822190145161576596) (lf 14430150867) (lf 2007251) (lf 7969822190145161576596)) (node (lf 128104447402149) (lf 6376104027) (lf 141304358985951) (lf 128104447402149)) (node (lf 294932) (lf 15772459235) (lf 102265856147496) (lf 294932))) (node (node (lf 112159850864772) (lf 15436677319) (lf 16980517101) (lf 112159850864772)) (node (lf 14966841503) (lf 119311307415701) (lf 2023543) (lf 14966841503)) (node (lf 129204361715875) (lf 123709890978005) (lf 141304358772929) (lf 129204361715875)) (node (lf 9076653869361651925142) (lf 9003074083391570215076) (lf 123157516910646) (lf 9076653869361651925142))) (node (node (lf 5704458261) (lf 1925325) (lf 1080995317913796782) (lf 5704458261)) (node (lf 11476967587) (lf 9076798002144061571222) (lf 16577650871) (lf 11476967587)) (node (lf 1450033) (lf 123710025162911) (lf 3277151) (lf 1450033)) (node (lf 1564735) (lf 7047274597) (lf 116561118134336) (lf 1564735))) (node (node (lf 963857191877664914) (lf 123709085556937) (lf 9445818464106941382832) (lf 963857191877664914)) (node (lf 96218610196643) (lf 53332287234073) (lf 68727664902236) (lf 96218610196643)) (node (lf 132503030800529) (lf 123710025179297) (lf 2064508) (lf 132503030800529)) (node (lf 140200551866527) (lf 132506789404873) (lf 125358553464916) (lf 140200551866527)))) (node (node (node (lf 110510650499205) (lf 112713432342661) (lf 68726792429645) (lf 139653412798566)) (node (lf 102815008776339) (lf 14430134419) (lf 2023635) (lf 102815008776339)) (node (lf 128104447402121) (lf 16846151899) (lf 140203773386943) (lf 128104447402121)) (node (lf 7919296562) (lf 15772442787) (lf 117659019165736) (lf 7919296562))) (node (node (lf 11678236816) (lf 57180510822468) (lf 15906676941) (lf 11678236816)) (node (lf 6509830169) (lf 9003002018649834406036) (lf 974903) (lf 6509830169)) (node (lf 1351821) (lf 139103322218709) (lf 141303419248833) (lf 1351821)) (node (lf 106115288719529) (lf 531485236149411938) (lf 138550679928886) (lf 106115288719529))) (node (node (lf 117108257235077) (lf 7315497029) (lf 62129722499121) (lf 117108257235077)) (node (lf 15235080355) (lf 1777753) (lf 8389615707) (lf 15235080355)) (node (lf 16174686383) (lf 1008928926708973726) (lf 1245208) (lf 16174686383)) (node (lf 69823216705591) (lf 7047274569) (lf 131954281152576) (lf 69823216705591))) (node (node (lf 5905784852) (lf 132505178579089) (lf 974931) (lf 5905784852)) (node (lf 127005338443943) (lf 119311441764553) (lf 17249050875) (lf 127005338443943)) (node (lf 483379) (lf 141302345441489) (lf 102264782405656) (lf 483379)) (node (lf 9371806279240076607646) (lf 132506789388457) (lf 139652204838996) (lf 9371806279240076607646))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcf432a40ff899a03fa376c2990e411a2e0df868a8cb312d4376414b829619623cdc1ed0a6a084a3ccc4450ca11e5e29b8355070d1e5619987428f27134c11983c68e0f08cc383479186661cd23c7c49d09220eda3c6c01d024d1b1622285128d23009c3624045808a1a42196c32d09f51e2e1cc80e08f130ccc265478789460f221e2c3c503791d9e199876683270e9c24581928f0b05c40af803e8f0704d40704781869214523b8c2e30ee11dfe26b8075036d1df618d83190a491dee03782d48ef30c9c352477789b613da3bac57b01ca162a3afc17f0ebd037e21983b281bb037c06e84ae8ee70bc42e24771864e1cd2230c52b0886118216dc43301e20eca16ac2d5093e0b6a3b7c4d304660b6a3b6c4bd097e16d23b5c43908e91da6193876780b61d023b2c29305c6016c154476382fa19323b0c0590e311d7e02c81908ebb038c0be818e8eb7106c27e475980b618e23abc06905ad1d5619387428ea706dc0da806b0d6d1d4607e81b48e9f09bc3a6c40f04b51d2e00a80628e1f12e4387474983d607a401f45eb8bd60fbc1ef85a48bd717ac2cd468982e61a220fdc1f903f600fa3a3c06f013514a6013804a8a4f14a424d8526877313ec24282a687670ee424a83b28deb0a4c16640ff81fe114c1e44025804a1bd23a2c48103211d0e26d84fa8e770e5439d47418da2064236dc491092a1b6a2a6c55d0a991cf620d873c8e7f00b4097473d865a13f239dc4cd08960f1a39cc4cd073a12ba39bc49b092210d42854697837e1a5a138c271006d1cd602d84cb89960642399c4e10e630cc427d45558aaa094a397c17d0e4d1cb60be819e8e57127c15d472186760c92347c1b9036e053c347471f83b20812162c3ff0c310af615e849705891c2e24d81b48557085c1554707805a0932308c32d0551178e20a83b68b83064c265c48d05510676265819c85ef05b40ae803e817f0bdc05f44ff89fe08a22d5c4e509ce1c2c2ff86370d7e13ac2e984a50926089c161817f0e4908a627282290e56164a114c4e50452178a264c0cf0e3d08a627284c904521862264c4e509ce1c2c2ff86370d7e129425184930876089c16183b700ba1bc2114c4e5045216ac27587230ba508a627284e709d6174c35f86110e1617fc31b817f0e4a129c252849b09260b0c114820503ae07642e081c3036a06dc26487068c23139438585ff0e5a164c27386bf0c6e02ec38f87210c211cb6272872b89d6174c394c17f0e4f01540c8472580a6064232ac4a509261952391c0e50c751c8606085e28e3f1294249830b0cab0e3413182ba8c3f01a402844c981f603e430f85c10992060432a471d820206d238dc0c1040d1c6614982a88e2f0fc41d8471584ea0daa389c0730371153e2a7825285db01bc16c42af80b60cbc1768217055d1c4603781b6817f02fc041470f8976187a386c05905551c2e27284eb0c86174a2f1c1d50bc5022e04581268e13100c23c470780ce00122a8c0f90369151612985450aa1036e0a580db02711c1617d807e8e0712c425183970c6a142a096c6eb01e604b41d883b504d60034116465f818e197a1f6c3ed0e0309d412046ff80de06e237ec39509a608cc1f983cc8df701640cb46f9819605cc0e282128def106c27c46f581e604b2379c0af008a00fa378c0f501da0012377c22705751bb61ca822107e60ed2375c4b501e608ac1da46e980da0b5a373c44707360f1a372c3510dc70a7416946e180d600fa36fc32709f5058e0b1803e8dbb108c1cb83ae8db704041e646d980be0b02354c4e50d5105960bc8165007d1b5e037823305b11b5611c83fb04691b4e26d84f880830a4c1654007825204ac0e18007008200ba362c1670d891b4624384fa8d9f0c9c16146cd84420eba365c4d1036d07de0fa81f7007d1b261aa84cf0a491b1e0ef85e28d8b03a4093469982fe06520f1c1e30d311b0e1a585148d8312a415f46bf89ce13a412d46bd83de07c401f46bb825e035409846b981f206e235bc0fd007d1ad6075812c8d6710f41d846b1897612f42d282330b3d1abe13582690a151ab6080812c8d57139428546a98896148a353c23309a60b62352c4e109f50f161e2852a8d4712d411083b48d4303e40c281b88d3f03e4093469d83da1344291469b87220f5c1d4469983ca00fa34bc0fd0d1b1a340f48695894206ea349c0f9030a06ca348c1470d1f02b401f468d83d206ca345c16101fa04ba344c161007d1a1e25a84a9073219fc1604685899e0b5a341c30d00ba0262340c32f05de0aba33fc05d000919f614d80508cf705d423846798b3617a41ff85ec8cef05d423b4675867e0afa339c29705b119c619780c106cd19be14d84ae8cdb0e541fa83c88cd70a5c16b466985d6179a333c29705a5199620a84f88cc7017414d82be8cc30ccc27d465f819a00fa2f5c3e10bd5197626483bf0916067a32dc415064e13f232cc0db0215195e24183be8cab07640ce46538192034401f465187220efa327c21505551936072818e8c9705fc0c84649866e191e19e825a8c8b1714321c17f0c5d19060be819c8c7f0304102463d886e142a31dc17f031d18e60be81908c6f0cec1a1825a8c6b0ce41a0825a8c670cfc2854631850e05dc23b462f80b60642316c3f9020204ba315c217054d18a611082ba8c4f189c30983db0c29189e1f183d70c35) (q (ReplayFast.packedGroup 6 0x87c13c825090c30aec00b82be8f8f0aec15f86af0f8d0c7e18f84ae90bf0bfc314485d802e1a9a3dbc7b70866188242dc47b0ded216611082bc8c570a4c315441d883a0cd427e4857890a1eca42ac06703711c4626b87108773085c1dc4853882a1b4a087c0e5021d068626b866683370684240819a90a31da42eb484f885610fc12d43d5894e0f52426c47704ce11c2211c4230761212e212825a8eaf0d5414f87569093121c0c74847838206da422c355060a0e1a41ac439084e096a414c4b50c860eba114c22909660cec28547d7838a009c04946d789ae1b5a33ac2970ce904b626387d6804b009409646d7860e1b5a3c6c1bf106905a60b4878c8ceb12cc33a43d58a6a0f523f9c4d110511fae26787ea85db135c1764717872a1c5a10ec39504391ef617187bc8c3f0a7c30f471389ae1c4a3f7c3f70fdd1efe21787f28f5b10a43df47a787361e9a032c05d00c9126e24d849d029a054c20943d987220f643d64843892212743d440ab815601e2420c043006120fe11082c0907b09cc1b5483b882a13f241cc3dd0faf1f5c1664837893a12441d847d182021354327478d81de1e32012c4010049193e1fa87d089130e3c244864f076920d634580fd02c220d40058128906b00ec017868a8eff1d243bf803e906712b4169480d888a2032418c3d9105f0e441e0482d801a049a415c2c1057e09a4117482981fa07e40da4827898e209624183c0904704a4005812e904303bc0984551830a154240fc4a90585156e2ad82cc8aab03cc09845498a9215521eac1ef089e148a1d3c41b07220f541d3479989821e62038c1870e9201c401f440f881e1172038c071036d207601681308ceb0bf433a481b86a613bc2924819830a04140dc48178062026a40ac0970012026a172c33305c9204e02d80550b09204626d87308e27061c389480f81e61a56075800483671a540d9480d89860d2c1de84830a210f3e26983fb04660f3a308c611090a0cb23afc4ef099e1d7a0ddc1c502e605843a4803f00d606ea405c0670d05202603784d7060219ca403c331100b01543a047ff899a1ffa26fc32b09bd1dae26a876a9007106c36948018da2063a3ffc45303de148a3fec05b032d1d1602d87448e6b0bbc19787348d5b070c35647fb80be00123fcc1c300d6026a3fbc1c30c5902ae04e80ab01311f763ee82be8c6712cc31945d3896e12f425f84b90b9216b42e983050202070c03783550feb06e425686848d5314b426686a88fe70fc43f8c39509620eba3f7c44707361e4a3f6c44707360f2239dc3f10e751f963f284f88e3308cc38c47eb86aa14cc29046cd896a1b323f4c44b099a148405b85228fcf156c164464182d611c20cec17d033913160c887e109f507760ee84c50c810ca619484df89be13ea3f2c48307491f8e02a81968fc3014c19382be89ef13dc1d247df81c6065a3eec053032d105e20b84dd09f1146603782ed05aa12b428c81b68f330f543cc44f7890613da3edc18509aa04140de436984ea0da23ecc29705751f5e24483bc8fab017c160800d0131088e11186d8829311e4237814908b902fe02a80be8fa702bc1b047d1872a0f323e7c4ad057d1f3618682c08f97053c0a8852282c705dc0b147c985760afc3e3c017045d1f1619b8353070d15762ae826902391dae0e08749036a06dc08386e08e33135c03786728d4f061413fc187000905c60b8827f0ed5198625a8221076a190e24a84a9058114560ee84c50a290a9e1d28489054d13d6039829f0d4d0b9617287188327190c2bf85c705e6064c33084850f8a13d402b82a88f8b0ccc27e46618c86171c33081928c871ca432185848ab712241e0442189aa0e7408283c883bf077c28942538842094c2ad47c385f61792365c1ed0d951ed60cf85628e1b0e541f983b08327064c38685968ebf0a74257470d8b3a1d7c2bd470383b6081237dc399076d064e0c985910bfa1d7c2e841938326164e2e387290b09064e0c986430afd140e3ba818e8327164c3af81930946124c28182f300b2064437d848d01c6039438685cd042a0eda0c9c1930b9e172c2e680e50df5172e258842f0a15064e17983eb00b207540c886fb0b86123407180e50f6a1c342e685cb042a12c40c98703076d1f06220825a8f7f10ec12d47b7886e1eda3dec4bd0081164e2c985648327105421e85cd01ca064a2c9c75f0b2607542c045938b26076c3de858f0a7218fc2c447bd8b26076c101c1590405164e2c985310a5e14b42c085890f77163c3dcc1590e351ede21e86148f6b030c0ac82068f6711142608510843b08741f983ae8f63103c22b46c389c61b0a3d7c14908ad1eb610b83a88d87130c36146c589821b123d5c4a905a51ea61da83b104d608b23d3c4cd08a20f1a3d2c60d07ce16823d1c4b70cd61db208ec493094a0afa04ac095023a025a360c4950d811e86013803e8cd31e8433485828f430ba417d85868f3f0b5416b84d3046d1e7625a8397095d18a625a86288c3f017430f418b84de09ac161401d803a012a04fc4b5076d01960c5829b00ca027c02846ed89fa13e4195833509ba153a2aec493094a0b022acc499095a0b0a1e5c3cb093a0f3a2a9c2f50e29152e27486ec8a93152c2a442538ab2094a2a3c55d0a8d094e2a982528ea7070c3a9472185c61c62348c1c50d21132619e84c88cab) (ReplayFast.packedGroup 6 0x17ec00686f70bed003623d84810bfa00140c88053012603d427c800d0bc5145e25e81070c1211ec39886008a0701bc18088150d4d13ce18085168927041c086888309021644279850307db220c2c4847b07da220c45784f10afe13bc276849289e7220c4578049097e15f408385910b1211ec34e858f0dee162c13c83ed865a161213cc395110612fc2be84bd0b0e11ec24084b7052e12d42578187030a0644002805304561b7c1614203802e0ed2083c1d50093220c024824b020e0c142af4107820e092c02488830b020c043a285d6820f15bc0248107116e092c1808203114615da101c5f510c617f2083c107049601242408203060206440c780e500b617da101c10d11061dd2083c24b009212fc44181070afa0c043a285b2820f12c41ca83a1115e13cc125804905be120425b810706020c1c1f68191031e038c10187b70e2e016c2fd42038902063c071819100b612c42fa85e5087a09d41db82150479041e2588883090216240c780e3087a1c5c3dd4049915e12fc25e8481116e012408385d90b5e0d540378685052e18bc2eb4107820e22240728570820f12fc45b8107009209e424082030b7e131427ac62f0b65131614b887c87df13b4277825a878b062429584510146096c3248324840712dc457827906aa01bc34282d5095a129444083c503ae080c2ba4279897a182425e848104f20ea631785f284f312f4240886d0eda22bc25b839510e608d444480e304f213b427783a884f312d41ca827907520a6436c88948753222c12d843f013d09e625a8395113210ac082809f045609e40024107809222dc45784b709ca14bc08383550a421144229865f0c6a2112083c4bd020e1d142f94107897a12044368049115e1394297843d0c650126024810710d2176a1aec4e5052e12cc160805f00ba00143538738820f1d140248107090221dc23d873110e9041e0838049116e12fc240835d06cf19342dc435d915e139408684b700de0d743d2860d0bea039414b84b307520b5c3ee821506b60d0c160825b00be0e6c44a435d80de120425b835d01820fbc17a819100a6063c1b380e50bed0d9e14b84b305ae0d2415f832706cd0fbe240864d0bd10d762408233101221fa083c6cf00931d14024401f80de08cc36b84f507e61bf43b787a7053a041c082835d000a00fc00f825a87db21c4296886a849712f42b64049916e22bc25f84bd096e01242ec85af0a2e175a024c8b7115e12fc23d8481096e1cec26285b30bea01bc02485fd0496125c36b82d70bca0d741f782f507da17ec22583f1031e13e4071841501be1e1410a824308e5092e25f85b3072a22bc12585e507da21941f885fa809317d427284b1049617941f680490bf50fb617a83ec849708cc36b83f30dfa1e9c082824a898b22dc25f84b7115e145c25a82970a3613142df451b897e12dc45785170b6e12d427287b90b7a0126225852d085e012228bc2970db212d41ca806f05ae1a9c25784ed0a2e146c3be87db0cfd1b6625a86d88e7722bc25e84bb0be622ec39d885f10e6182245dc159097a1c6c30047758eea222245cc813032122de441855e8d1b070445381070d1922d6178819109f60a9411f48b390c20012458c1c3020206ca457c4b90af11b6611586d8837704040dd477d896a0b0415f877d111522b61ae803e915704040dd812e915308ac07a809e914f032c062803e848709cc121464187f219023c9c4ef06b61482024c39507e21efc3c9846f08e21abc024828a8d6712c407886b28f43025c04e806d0f4122961aa878706720d04228825a914711ec19648a1894e12940db851b05ad227e080879d007e12ac22986d490d7139422583f1085e21ac237889d809211c244dc10507991e760fd87528d6b03e435a447d8f3a222a1d4c47d0751006e00d809c912f00a401f402587ea0092449c021102a02640228015024d1e1e272852f0a4115762258786809f0a5c25a86eb000a013c02684af0ebe1574276825a8f870bcc3e1478787f21e1a36ac3d10daa0f22448c2971122225a3f5c6f70c0e0fe422583ca8f0f1e1c3f5489189de1924448480f87ea0e541da80f3101e1a9c44947ab86060fec11987ab07992266228839b07a110a621483b68c0b12ec25e860490cb11ec240818f10ca13e2411c10110461a9a249c88b0925225e1fa83950dd6225635384ae91270a7c25746478c8e13b42288520910b13b4442489185fa222c3ec427d867a0e3413e803e8cab0bf432a488789620d04443488f83aa1892309c8690c2522361f783e70bd11b3e25e848110d9124e25284930c961a9402986ce849708cc1f98395053a0a7c002825b044a087413383b50016092a445c22704b51a7629a844b0d392226240818e910f10ec355488588a21a72441c4810e4d217e110839507e61efc36686070f5a0a5c19d885e8767089c21f83b29103112c3f5487f8c9a17da43ec4b5098919d62598355052e0bf419f86750d0a21ee43088788e7708d4302873b0c0d21e6026806090ef193430648758902193430b487388f60fcc1ca86650d9921c61f783eb0bd921be02a807c90db1934301486b83f61494291835d089e00fa434c4810c992196071886490cf0cfc3e344c588f612042624865882a0ec2431c47b0e6119be14b885e84f31a9c337421f872a10cc366418989e2062439c401f803e))) (q (q (ReplayFast.packedGroup 6 0x936016822108020932152c4030549093e01681c308021ad4127824d044a001435380670136011c34742d1865e0d92152c285049d09a632585648087135c0378099012e010c347404f84d2013a146c3310e8109f625a883e84f3122c1e0426983a603ea131c39107ae0f02125c48b031d07e61ef855a83b70f7c3f341cb8d6e06ca0adc54902b506f614884850f020b720d1c8110bf90626197876482ef0d2c3de40a982fe138c0ed87030c9602a40e5410780420012036c56700da15ba07fc7350ad501b6036857901f720442bb406d83a615e4027c0c10e06159200fc269003d009626a8818803f1efc217822d00321c5a006c39d1135001e00384bb001a183c38784b7110616343028305097e16ec037835505ae0a5c012400d800e181425d84bf0b76220c2c6806f0e1e11ec25b800d03da07044238499094e12b40c3818508a617e40278697003e124a027c4bb000e12fc2dd88830b1a1814037800d096e1c3c0f68847093212b40c381c1030a114c2fc84a7036611ec08487cb003f14c400f400d8976001c25b86051106163425f85bb001a00940e1806f0602202411b802d00931a0c04c805f0d4e1ae4002400d800e12ec2d28613000e12ec2ee800d004b1d142fc401f865a1872006c0070976003430d84bf0b76220c2c6860506020a5c40486d9096a08dc11083fd0d0e10cc1d7400d800e12ec3dc85a4800f12fc44184b7115e003400380250eda15f42ca8355060a092c3ab80490b7a007c0e28537019e1e5c1c58265051a00ec3d0804f0b661da445285be809f017c00280fb0d210126182835508960fe429988810aba18c429384a5029e1ba401f401f897e009424084f5004a12fc02485b9096e22bc3b688830afa00342ca824b000e0c1414b801f09ca14bc2598866809312fc01284b7115e1db4441857d001a165412585b107d2001c182835508f612041ca83f501fe197c02485bf009e16cc178819109f60c9c15282430709013e1ca83f501fe1db425b83050eae0d5414b84b50f46013c03680eb03120ed40fe822707de0f12024c3550a5e1e1c443884508a20d9a012c007115e12dc1ae810100920d54012806f03860c143fa4025896e22bc003835d009204042ae88830b1e220c012858b020e216c2c84107800e012445784810cea22e2012c883096e0d740808007009222bc1aa87ab0b060fa423d8481004a164408388b50b09041e080866d08a212d44484025820219b4228839506aa1eac272852f0cea12c44078525110e08b412d802503461d7a024c35d000e22bc25e8883096e161c08380490c0d041e080844b07f214cc36a863109561e72024c8af000e12f4441858706ba040425b804903e6174c08382350c9e180c0bb885b0c1105de25e8481075222bc003852f09ca12f425b835d0202220c2c3804903e6174c08382350c9e226418584b3067e18cc3e382990f81007e42d85be800f12fc003801f0b6e218c2df400784fa040413184b7000e01bc0e188b10e2606e40c28460800f09f40808263003e22bc441847b090212dc2c882790b161bdc2c7844b07f21fb41e783cb08420f2425184ab037a07ec0f981f902ee063c27c813901c610540038144837b14ac16881bc84f3007c44185910b120fb413c88a30b0909f6131801f001a22bc441847b096e15ec2d485a100de09f42cc81ed0382211c3ed8499095a061c229832d0b3909f613e81d70c7d09f600688830af611ec240827d0b360bd426285a307ca063c27c83a3047d131600688af110615ec25b84f311461672131c4bd001a167c080801f0c12220c2c388af08f612dc02481f30b92041c11a864f0fd6180a024c883097a01242c3401f897e007c13181d50b5d124e37c88ad0a49098e00f84bf096e22bc3b6800d0b2a124c2de88830afa092c2d885b704c605a42dc449389ca112c1fc852d0fd2058c4268793109611c2131c3e505ea220c25f857d0eda120413a82630b66085c11e426386020a5c25980c103221f842a9424b860e08cc01683fb0e0e1e9c127826304b60d6c3714169872a0fd4359401f83aa22dc45784b7049601bc00f835d0386040438981b9030a05a2230c1c3020222bc0b4c00502d207ea229c06f06021f54002435d801a158200fc8b7049601bc00688af11621aa42cc85a70b42007c2d183e304fa166c17a8275047a085410b859d06020d7213ec06f11620034358830710121dbc2ce834905de19c200fc00d115e1aa403788b10b4e139424084b7072a12c4279859d05de007c2cd83e904ea06440c7823d01c6085415283b706ca10541a48460803f0c1c00f4107805a0fec35680e30c75012625e800d0b3e04040e188af096e22c42a8806700d600140b4889e801b09f40838049115e003429b84bf110612dc3b6857d0b7e0d5418280cf0f2e1da42d987c50c8d09f60838049115e003429b84bd110612dc0f6881b08a6070413e806f0d920c14450427d809222bc0f68883097a00340838537096e206c22988850902096c1d480cf0a6e07b418584c90ffe14941ac827c88a714dc44281ed021a161c2c8825b06aa1b2429384f108a6194c32a85850ed2064a1b3c33904b5003608384bf0902124c00685b70b7e228c2d983670eda0c04262400d8926041c02488af08f612dc0f681c10a2e01bc42387db0d1a12ac24c84a7030e140c34e87450bfa) (ReplayFast.packedGroup 6 0x7042f1439386120e4a16dc3ff05b501b629d806c86c70d8c2a0431186c60c421a2c3630689150e1b1854285170d8c145428f86c60a3a144c36305110d7e1b1835e87170e2c2b74385870a15ba1c4c3890add0e1e1c3856e87070e0c2b7438d871a15ba066c0cd0add0346068856e818f031c2b740c9819215ba1a8c3510add0ce619c856e866f0cdc2b7437d86fa15ba067c0cf0add0dde1bb856e85fb0bf42b74305860a15ba181c3030add0c3e187856e86eb0dd42b7437b86f615ba1c0c3810add0a1e143856e86f30de42b7437f86fe15ba141c2830add0a06140856e86e70dcc2b7436f86de15ba1abc3570add0d661ac856e86a70d4c2b7435586aa15ba1b8c3710add09ee13d856e867b0cf42b74341868215ba13bc2770add14ce299856e86db0db42b7453f8a7e15ba185c30b0add0cfe19f856e8a7314e42b7452f8a5e15ba29bc5370add14f629e856e86130c242b7406d8a5a14e4036421d896210ec10e4393894a139c274839281cf039c0c7469182ea1a42261c39709851806110830d0d0d10a620d80e50851022e45380fd01161a5a2b9c5730c0113ce201881c81b7036c0a243a5830e215210cc3e309f2120c1d284fd083a1bb4199821888f7032c23d43fb87f600b427943d987ba209a126c221096a0f6412680eb01e608e4002829700ba0b0234ac39900091a460e2873e8d1b133422585228d0b0e54257468380d6169a33fc44b0a410e4e2598637072519d6013809a8ce3142410945a3861a168a336c8a7013501260248237101115ce2b980270e9119863a4821287ab07b41ea420d838a0834344848980d606ca0cac48b032a038c24441df888a001c0ef465f8386118232cc1cf0b9d1956353806f03822052329c2ff05a50f3622284c887770fe426a810107990a161dd82848b5b0eec3d745738b5a15ca328c3bb0f6115362a685728c9f1fdc2b946498dce15ca28cc5190ae5118623085728c8f1f442b9416982d215ca00fc01f0ae5124e2498572804b00942b941bb837615ca302c3bb0c09190641185728c6b19042b9463387761c3a318c8b10ae50036006857289e713cc2b9462f8daa15ca10fc21f0ae505261dd81488c5b1fbc2b946278e2e15ca30ec7bf0ae5186e3b58572843b08742b946138e1a15ca210c4210ae517ae1dd85ea8c231b6c2b9460f8cb215ca082c1050ae508ce1198572889b11342b9445188a215ca223c4470ae504060808572899b13342b944d389a615ca1fcc3f90ae50fee1fd8572880f0eec20344d589aa15ca1f9c3f30ae50fde1fb857282970eec0a541098776042222bc3bb08ad042e1dd810a87a30f442b943cd879a15ca1e3c3c70ae511561dd84548c1b0eec313444b889615ca22dc3bb08b50e6e1cd8572872b0e542b94239877608e222ec3bb08b910161dd8404846f0eec11b46018c5a15ca1f8c3f10ae510261dd84088bf305d41ff847885970ba416545f5890e1c9a2f1c02d00de103c34b88a6856b0ad415c809c81eb03d41db45dd8836174e19884fc8abb0bd4060855c8b9b03ac34f408d914e023434b424d861a09322a8c02d038a04c2207c3070e8d0a16142803b080611dc207855087ab06fc0ba85350f36134437c88a707aa13d22aac0210aa9154e07c85528b7b14b435545bb864e10543bb45b986661c821adc84f0df5012601683010386135c0378048853b0a7416986e506b601b22dbc00702fe138c24745ad87f2208c23042d9853e01a416c45a7902a205a2d2c4910e55168e1ec84010dd61a52261c2210fbe0eda16ec4c305b90b3614882cc83bf138c0ef45a18a460534209458d885a1f02167c2cf04690b2627c84fb04c20b241294589903e027a214c84909f1030e1ff84288103030c17c8080815702ac04c45818d3617321e0c4bd07be0f02218c43108f10fa621583e88abb0cc438a431791160c5a2a9c0eb02510b9602b82e48aa30a1438441fd82fa05fc2d640ad815a07f20c9c6df03251536357843b0fe107260e481b684db18e42df401384da004a2a4c1590ad5108e07287fc87270aec10dc21b04b50c5e21883ae8593102c1c983bc852b0c5c14a82c886cb0e5c211426b86ca08bc135814487b3088420086a307b2198228dc22b00be0af228cc39507e21c5c1d7800d0a2f0064002401b80be006a287c3df07ae17a2179c60900de164205ec2f3017a0202134c897049105660ac805b04d113ce26a84f289eb13443ce447f85de18420dec47f037913ce0df88aa85a313041684453852e114a264c4c71071131626b8518832704340c941bb89aa06ea152c0070e590a4e263829284470c34111402b80560a9225bc4c71061124e17f8718843f0fc410f448581961f5a1fac4d707e90f3e25883ce801b135400643eb87421eda1b2c26d06c905660e98484822315840ac83eb022112163ca85768903135c37f447b804e0272149c29305c20b22239c1db07be143c1e1446189aa1c72009c013045910a6219847887eb0a7c03982d687df20f423a43ed888611ca10cc54d0431007e2e5801f0f7d0fa61cb83b087b3017c34343cf872e10a21e5c1d30b590f261eb8650878b03c441b43b580ba1fea1d4c33b11150b4622282d0874710943e0439d894220ca1b3c7350b650d96009822e86bb20ac00c82c0865b0f6430c42d1877e120c3d9427584ea0b4216ec8570595)) (q (ReplayFast.packedGroup 6 0x47c08c87490ea60074002805d0bca210c05081890aad007610680fd114e070c019809b004e1d24016800f0a1a048c13280f9020e0ba410881db0a7e01941e683b50bf5003e286800f0066083407e8265114e03e408381230386007404d87f900ce01bc0d88689007e08e42f380050aa200ac127805f002e0f4c048c24901220a0a00ec1c3005a009c36485e6801f14340918033041a03f413288a701f2041c0e1823b001e026c40a8027023e1d243648753000a1274248805d0f5217cc3ca86090a7604e2007c12307be08ec25d8033041a03f41328053114e03e40e1807b00ce01ac03780870d1200fc002813100be005c00785f3003a0bc423684050c0e1e2422281f9077e1414283838f076d099645381c308f61b8404b420d820e070c10681270042009c3a48753093a06cc033806b007e001409980e0847f08fc2f7853b0a7a17b4173834b05b908fe174821103b614fc157421183b614f2101c203108506a61da83108273181c09c860a8067048c08381c30422082c3888033061a0c3c2a884f308020f4c0488531031606a430386030e7a18220d4c189031717ec2fb85dd0bf90246048860b030706242ff40918122181c09cc7990c0502461a582d1011f06242fd4033820e070c105871104220b7c01982a3062214dc044c5570a7a01960e18711024612ec15787950dea182a019c1c30422048c046808900ca019c035808f024e04c407e80f9080a00fc236852900660012032c089020e070c10587110422048c04880650622036e2ab853d035101960e1820b0d260ed4185820b038606cc08381b7093e124436586930d2e0844091808d05be024c2428021000a0194338853b0586183410a823f014317b42f487990be1019601f806501420b0c117826b04ae04e2050c03f014209c412b80da8123082c08381c3036e127c24886930d2e022438882110246141c0d4855708d20c440988021004e024401f818b045e0b0c00280a180a202841a24089841608440838123038602240988027011e1d4c41b8507086606a2044c1070386082c388808d02460ffc1328089036e06cc0d4878f023e14f404982b70621022613283ff020e070c10587110422023416f812300ce01ac0478089024e173407e81b104ea17942fd83110be614dc1ec81830bfd09d618584b504ea0ad41db82f30ce2128c1cb836308ae14aa179c31906bd09d62c4800483f312ec17981f90bdd09961ff81070386082c38882110246105428383ad075606a4035808f0112049c07e81b10ca20994185836304ea129427684ef0316096a13ac4af0a560a641af42658bfa17942fd85f307b213e20d4c71105be1b2c1b1830b0bfe17f42f285fb0be6136c0c1c4730d89041e09181c30956126425084a7030e060c0c2810702ce049c098808b01fa06a40d282130136024c42e826508020ffc1db84150ca2141c13a83fb09f213843fd85c684eb141c16f8275060a14dc0298789055f188431285ef079a182213ac50700a60b7c1b1852b069211fc31082750bdd099609181c307ba060c132805306fe11fc2b984030a76185c15785ee8ae707541b1437f83060614132818706fe07541fdc7fb0bf90f762ab830f08090dfe002805f102217fa132c1230a6a14dc29884050a820c340dd85c70e6617f20ddc05308fe069e0c48608820f061c0c28106825b0f74174812c8247070c08081bb0246049c01080270d4e186a091c1bb0386069c01381230c82186a0d3c0e90202070c0d384d50372019c37441a78dd6032c0e18187030a069c037837e834f06140c386eb0196070c13281a706ff0a240494265830e061428b86eb019606ec2b983fb038618c437c813f0a52099404e8289802a0012132c08906fe0c4414482650ab11bae30d8187030a1ba607780048dcf070c093808b004e1982372c4870e61162625a80f30456162212fc25f04ba08f2371c0cd018e00fa36dc29b000907ee24881f78a4214940fd81f702a602b236cc3b505811b5e1b083888dab095413d8389016e0d82367c30b067e198a366c1890bf905860b088a68aaf14fc06782128a8b15142ab467b8a7e19ea116c27b0459103601685f08817103420583bc8d93135c3a487510efd0e0629f838084a3100c14082508d7312cc19f850a825b111409643bd87be0ef235bc4db09f61cc419382870f020e2235ac3530cfd1ace1a0850a83b70ba41a581da8d6305ac38446af8f0a11d2356c0c901a200fa354c3230b951a6e143838a87030a1c1c086608ca7100c34d416382c611da130c2610ca51a8e19c86838682096a329c40b04a5134e01c868287ef01bc0e080cf0136195401487490e21091e14c83370c5108ce14b84d30466194c1fb82468cff133433f45c1867a0cdc12d45ab865e1702280c27b0719139e3a4884686470c8c2a485aa864713ac2b2817f09ce13a444584a5094612c4325818f00a6038c1618501076d0c7e1418248863b0c7418f432186420c8c257469f860a1dea316c28301a20e2a123c28106120d44119862d0436091a34ec0cf012d0e0e13d833d07050fce1f983950d99011e1c3804707051a6e14084788d2312e428844c1861e033c1c64473898211ca10cc41b0431076e26081da8bc7138437b42cb898e0b2a18bc255062d022e0e2808a8ae707142b9424d861a09322b7c4030d2111ee0e2847a8a83) (ReplayFast.packedGroup 6 0x2740478067002200ce151874a805702240e181070d1204bc091800f006600ac1878130805702240e181150122019c0838697007e0234344812f00220a8c0078311048a00aa019c1150122070c033808903660044151856f062200ca048c6e9001d02260448067001e03e437440898112078403280530022003c071876703aa1a642e8408980ca070c04886cb01110246007801501f209fa044c1c30e22003c07e88a70226084c04d82df002202440458088812315cc29d857900830cbc3a181a68023070c008868b114e03540508091000a061c03380650136014c06d80410365036e00780e303c21a642e34041801e044c0e186cb02461c4410985f30082022c06d40418bfe01042fd853b0345028606a800f01de028206ac00f0386035408f86ba820f07ac24440a1820e0012008c00f0386004407780a110160462047c1c3011d03ce0e886990b0102860088403080217ec2fb800f01c6048c1d381d50bf9004600781170242048c0e180a1023604e408c80f3002a0044202806507aa01bc2ff85f303b6033c2ab809d0e920e0429441398246070c0c380670e261a5c0d986cb0be6229c0eb81e10bfe026c2e381db09c600cc36285fa826303c4202411b8122041c08cc005022b03a400740a1801e17940838115000a03cc0504115801e03ac050410780ce017403240a1824608dc40485e7001e04840e1840507aa17c40838491093e0284032835d035e02341858213102208fa050c01500ba0282083c00f022e070c1d28091014303a4002409181de003a047c6970cd901960e18697114e024a019c74902e6003c34b88a703860e04015c13f0a51005e00781c3022a009c3a481b2801f01940e18107024612ec09880a1001e150438885ed03ae0f6c0c1400f8262048c25d8065005600cc04881c3011e024c029809b05be058407c800f002e041c30383b507b611142f9818303ae084c0db811b092204e40ca83be814304c409184bb00ca00ac0e180910066023c049816101f2005c007810704760f7c0508607076a060c0eb8213036e04e408d81188143048c1ef813100ca00cc04881c3011e024c029809b05be041c02484d7060a1c440eb80a10976060c2fd40a1847608dc0504131824600ac01980910386023c04980530136005c0984065805600cc04881c3011e024c029809b002e048c03281318c16012418285ff08fe223a032c1c30246003c019816101f20244047809b012605d4279821303c204c41ff8237035a075c02982df03120ed40328311014217920c4c1c30246005c00780330122023c04d802b02ea084c3a4863303ae0c1435b81d50c11019611b805305be0ed418880650bee028619781bd055101961c881bd055616dc2e3402b806602440e1808f0126026c16f8161001e005c083812300ca022c18580a1041204c401581890be2188c25b82c4831300ac0e18033012201940458189031617b20c4c08f0386003c0198123020e005c0b080910126026c16f806501160c2c050874903ae131c0c484b703aa1adc2f7418b824612dc01585750313023c0e1800f0066048c083801702c20244049809b05be0194045830b01420824098874903ae131c1ff86b703aa185a015c1c300660244032808b011e003c0918107002e0584049809b05be0c2c050820902620f4c0eb84c7030600ac2f84183888a195c36240a1842606dc0ba811b0232060c05085e9079a1862050c4b70141060e2f684b70c290466248849d0405023e0b08033001e070c01381190cc1022e016830f013501960918091001e00cc00b81c300ca022c016809b061a060c1098175011d060e0eb874903c2082414286230d86173a045c2c7012200cc0e1808b03061d2401383110135060e04881610066003c0e186f90426072c08c83110ff1022e04581608123058407e800f0121058600781c30dce047e34482090911022e0078033038603f407c83b501160084049809180d606ac37c803e81170b1c032808b0066003c09181c303b600142f6806702ea1214330408b8066005c00781c30c4605d4373821301f21d240d58027090a06a404d40658066005c00781230386022c373821301f21d240d580650909022e01980170246070c344820900d61a4c0d98119012601961da804187b620340c1403382c2022a00bc00f020e13d40f686f8801f048c0838033041a03f445380650472099407c800f002e01043054065838601bc33a86c88083014c0e186cb0a6e14c426280670c12001423f805f0be5005e0078033041a03f41328053114e03e4083804100ca019c00b80050be2017c29b85310bca11fc2f740178066083407e8265020e229c007804100ca021c0e1806b0d1204c41e9803f0362019c09182c7047203e412784f3002e14dc29883b50376062a00bc2c70472001402f801680cb070c365840d01350106091802b85d20f7c00ec4bb0ab5003e09184bb0066083407e82650386003c00e806b010e1a2409883d300560ba42ad402b841a03f400e803304ca019c07c800500be00cc10680fd04ca007404381c300d61a2409883d3114e00fc0d880670246003c16382390a1a03e401585e5000a093c2798017802e0242015c4bb00a601ec171804102ee1c841a4853d064e0e1414185b903f10076007850d024600cc10680fd04ca229c07c81070386026c40a802d004e)))) (q (q (q (ReplayFast.packedGroup 6 0xd4020803b071a0e2418582fd06920b3c1b086d5016a015c1dd81c880af15e402b85150ac5015e2e185d90b5e026c0ce40458a720e8c023833f0d7213ac091827b007611d422680450272157a022c30b036500ee01585790a7200ec354833f0a9100ee022803b0a72096c21a8041008f00ac2a4857880830e4c35c403b8a7208dc015804504b61a8c39b8435008e15ac25986b9094a010413d8149080e05ac23a845d007600f402b404185fa03ac3398501010a010202bc4b303aa00ac29c822d0616034c36b4047805605642bc4045805615e429c842504ae048c2a440358932129c285402b83aa139429c802b086e09940238341041a09ec39b8501006a0a3c02b83550886112c371855f02c201140b0812f072218141de4057889e04fc23a4047815a011c12d4035886e00ac27285390069011e21b802b09ca14e41a98339006b0e1c02381fb0b7900ae21b853909ca00ac1b685cb06ea0d5413280350abe0c4c0b08045808a02f42b540458bae01640cb80e50d62166201ac02b0a720dd41ac803508961aba01ac1d30a7200ac1b684e504ca172c1ba837706a60d641aa80ad0ad60114301825b02321724227817f031e00fc07280350b3e1e14294404589ca09942b5802b061e0d241498644805702b42728539005609ec143837b008a015c2908463089e16f401f849701620c9412d40578a72124402b404589ca1494293849108c61aaa015c539015a01141c4802b0d05011627280450a721494248837d00af10dc35540458a7202b4022813b0d460e2405d80cd00ae06542eb40578abe0b7c02b807c8277011429c80ad027602f42af80cd0d460e2209dc0ad0a7210dc0c4856a808b139429c80ad0d460e240fb80450a3a10dc23a40ad89ca14e422484250316148424e849108261aac056837b027611d2097c12f0ba902b622485390316149c05682710d7902b62728539031619fc224842504ca149c290849d082607342b5811909361344056838b050215a4170827307be09020c5c425089214e41ac86af06b21094272853906de0a1c2de803f092a12442d0411982320d4c1ac85390316096c21a824e831714e42728359084a0aa42de84950922104c291814d03150aa6212853906b20dbc35741198a721394290875902310a3e29c8435068211d42808737027e1bca145c8510bc10a26033811284fb0a5c17f827c850b088406d824485071de4075427f82ca155a101c6b50af1054625a82210b46017414d87cc8257054409541338296080a081c1d3027103e608181330f1500e60e98274806300c401c80f884eb1c8c2b2427181a21a6a135c53d0d71099629786b884ab10cc313424f84f61aba123c16b0ca505de29f8176848b03b41ad408f85fa023c1c68243842a090a11fc27b086108ee0ba83ff037e1e340324231839e04e2116c2bb10c208bc12a827b07061f4c1c640df8866037c1d78829002a1a1a026c00100620132114c0110b69062628682290312096a111c591017a17f20cac4e5032904be2c180bd0bc9042e085812e826b0e7c09a841284230ffc1b2420d896210ec1a086aa82c305842fb4203806e05120fcc6db105505860b085da83b7213c1d841d985e20ee209bc39f0f0503de1cf80f7026e0382062c1c5007a03143d041d186020a5c33188b2839712fc0cc81810f69026e0ec86c6809b026c026809c837b18240ea85d8836f213c0db41bb896a12a41118600836f12d404f88a901da1b6c36c41b38dc614020d8c3e10cb906be397855e835b1b6c0c384ae834b081c0ab81a48357110c0d141a98a660d5433f41a7861218a20d2c3270a120fba0d1c4bb079105561408154832b10dc35c418b807e0a1c357418989660d0c2de418387fe0f1200fc61d09621aa41d4801e82ef0a04260417384de096a0b0c0bd0b15042e35d810a82ab1b8c1c54147864e13da00fc323003d04fe0a3852282731ca42b24131839e07542e841238d7e1ae2090c2fd0ccd047e2cf857b1012167208dc58505fa161a08cc4d1099e16d208bc2810459045644e828a8227025c420809881f30a6c14b807881e7106c1f187e481df1b8c1c240eb852e0bf415f40db8612091a06cc4990f9d035e03686a881ab0bc43c8408b8646022a050c2fb10dd024629f8652811f0bf43ec408d8a661a32045c4b10d090226185869c80cb14fc356821280930bf4339404190c221e415f4019803220b2019c16b09e500ae1a9833907110046019802b03ae18fc0084033805615b426b806f03860c1401986a7090203f408080410d1e00fc04580b7046e1dea020c027019a026a019c56d060a00ac26b806f0386205444980cd034a1a3a015c56d09ae01bc0e18711095a00ac18286a705ae20541ab80cd039500ae2b6806f0c62012407f4017800e098a008c0030acd003e01088208017070c0b585528007003c074800f0006005c033800b0009000e00781c30112000c03784d70e2601943508288800700ac001808f00ce0242001c08d0056048c11c80890386041c344812f00220a8c007800301ae03640758041080600cc132847b03d21fcc0aa845504ae08c414782488067003c008802b011e019c01940418112070c0838689025e003c0758123080a0f54008808d01c6028430586030bce016c020821701e5028605081db065902860bb85f0811b070c007802b019e) (ReplayFast.packedGroup 6 0xac07280e10b7e068c07a80cd0c761592070c7630ae103260a38571085215d407a857104ea0c2c3b185630352038406680c9041a1b8c11c8103044a170407e41478ae2108c2b5412786661d6a07ec0f50a020e341c3828704820564064803e819b069409340c9834a07d4157407783da08ec0df80030352032435680fd0d2e06d406681870312034c03b41178382155a081c281061e06a40d281f3024e099411682250482020410d826881c301bc0ce40c7894e07242d6846080d305d41fc823b00d1028e1c380c701450316040818880870e24021847480d3083423b884d050e01a2059c1c904c9026e0f681a904ad025e158822b0d4e11f2048c39701da22a40d686f080d3076c04980b100d101e60bc81fb042501a610681fb04ad018e0f6823b042501362bb81d30152159200dc0cf0a7e026c0ba8003038a084c00d85f907fe0a1c1bd867b0aaa024c0f1815303fe02cc04b804d022e0b6a026c4b505721a1c1d7401b8056185c04d80910bde0c9c00d82df06160c142fe862b0c11006e01580030b7e033c29f81c502ea084c04d8091009a006c0f280b30ba2025c0c08724809b033c29f81c502ea084c04d8091009a02dc05980c5102a1e7c14b829f00c501360158617000616fc25f80cf0a7e07140ba821301360244026836f050e00fc04981e302a6053c0a685d108e200040c084e307f20e4411b848f05aa0e74148806905a6001424e80e901c1013613f8165019e14fc04d838b08ea034c0a981cf03fd006e067853f02ca084c015807904f6013400d85be80f3026c1c5847506320a24105404d8332033c14381030b4e013403c410382ca026c29f80cf04260a1c01f814d029e09ec0cc8001006e1d740a240438b76010a02bc17b00ad026e0218415064e1ddc0814043805603d40a38163045a05cc18c833702aa010c32d8222808703d40b1822d028e05cc18c8155066e0c6c01582810516010c0c4809b07160b7c0d885b30e5e16120d8c3270ed218243b0859082e71d3c0b1c0f504de058c05881b082c7058c19b81730ee215aa0b9c415064e00ac27e860882c7109c0b940438d5a07bc021414788661054193802b03c2080c0a385e901aa17da0a3c0f504de051c28783e5111a083405881630b35051e2b4802b064e10540f08203028e085c2b54147882a051a101c5ef0c2e17f41f282f1042e0a9a0f0c337106906c606981b304e1060e06981b30241049e0d482b6808714fc1b980430d59042e3e182f10b0502762d481b10b7d009e0a982930216009c049c1f103de00fa010c403050214fc33b4001800200840938015013a024c182807882c70fe40ed827104ae0dbc05b8162814b02c4101825a808708b4127401b8a7e033c01581ed0e9207ac143838b06320a2432a8043068e0acc18580cf0a7e07b43a481eb03c20a1c00d80a507160a240c1850305da120430f8237020a00120f4c74903d20824143829308ed06260d481ed04c902c60e681c904b5007e0158323003e10bc1f88189088e02c215dc5df005617820cec29705fa06cc069819d0f3d0ade0f98256856b109c35742af845a095a0d1c44303460832155c50d0a8507fe28681fe8553143422d42938a1a1172147c50d08b10a262868360850b14ac2bc42718a4215e2132c5250af1095e2918578849f149c2bc424186b215e211dc5370af108ce228857883eb07d42bc41f183e215e20f7c1ef0af1079e0f3857883db07b42bc422d889e15e2112c4490af1083622585788417147c2bc41f383e615e20fdc5350af107de296857883b713342bc41cd89de15e20e4c4ed0af106ce2678578835313442bc41a589e215e20cec2ff0cd505f60d2802a81cf05f40734051830e01420a4c0010291028610580a081bf12d406f4195800608ea0c7c4bd0815063626383bc80b30c8c02c4155861e05520c5c0ed03b5020e17d8082831312c42a640f981da03e2005c3ff001502460ba809083070c3c1fb40c382d6030a03ec39700f905fe2198182820f0704083416189661b3a0afc2fb0ad1056624f849106de0dd43e44151837605420a5c0110c8e0b1c11a414980ba0a2201dc03b00fd02061a985788077020405e856b05be0bec17c803b0ad101d626b807506ae0b5a040c0810ae1040e01585768103040c040403b896a036c427803b067a096c02a84c2810302042bb413f8206157a09dc52f0af104be25a8257062d048e15285628233052c0a2411582d60fe400740f58a6615e2046c4b501b60c2411083fd0dba096c18b84a9008d020605e8007010201fc17582fb0ad2023420d857504c603d2046c081011a15d42fa86f6811b005c03f82eb09f2136426d84e10af206a404685c903ae07cc0cd85b481eb15ac119856c80ff1c9c3f1818d00fd034e1aa8578819b129c38540b1822a11ba056c29906160cdc15f40a18e920824143847881370c0c1a8838a810b0cec06b407d885622a2028c073052e0c8418e8051056e0fd202cc7ad0d71015e0df86c8808f12d419e86ee808b1ca42e24041844a03d201dc4b50c520a14254829b1152001201ac5b30b6a0b942be402b805615e401a84b30a9100d601a833909d214e431e40358a7207541d180470082011401a803b0abe02ec0ab82070142175201dc035008a057c3714035805607541d18539008e1ae427584d909460cfc091873704f6)) (q (ReplayFast.packedGroup 6 0x31401c407f827e157c01d856700fe05fc0f680bf006608ec072810909aa04e4068803f0102038c08781590db618ec35384af034a159203fc17f00fe157c0a381670076022413585668113051c09c816709aa00fc04480d703aa0aac285408982ce051c01f833b06860004040809104b501fe03f855e80a3135401f8139029a0224028823480ff01fc01d80fd0bc101fe04b815f00fd025e0a680a5016a025a05fc127100e02fc2f7403989aa04e400280f9020a00e2028c05101a106060ea8566809f013c2ba417f835e158a0a0c09f016a096a093c14d0282049a04bc25b1022036a000c0970001007e00f800082f71a54000409181220002097c12f0001011e023800080b30164000407d80fa0002042c08500010236046800080830104000414b829600020bcc211000105460a8800081bf037c0004177847e00020b9c27d000105c60ca800081f303e400040f181e200020b4c1bb0001059e21e800082cb05a4000416382fe00020acc8a90001055e1d9800082ab06dc000415383160002076c0ed0001053e0d3800081af035c000400b80160002045c08b000105361f980008293095400041478646000206dc0db0001005e00b8260828b093400040e7802e039a0a1c21d000104e61ca8000826f184c00041278c1e0002092c859000104561f88000821f09140004109909e0002083c0170591030e061800082030fa400040f585b60002079c51b000103861e7800081a3222c00040c98cde0002063c3eb000103163788000817b005c129409f813e000205bc0170cf102d62158000815f0ff400040a5887e000204dc22700010256115800081130ebc000408787620002040c3b7000101de1cc800080d30e5c000406788660002027c3ff00010136258800080970884000403f896a000201ec4d305ed00e609b828f07a100de00084d5072a12d41f8812f043e10cc11a88a90a321a9c324805d00ce19f4190825a806708ec0e680c4802f0e84000c0330002013c00b402580060704180849300de052401284528067159c0ea801701f60002016c4430d5d003600181d50b51000600b8549000215c41f3810e800f01740338088800300040068571000e005c0268566801b00042b8800703aa15da003c803002d00062b080070002005c0ee8562800300042b34007800e0c2c2ba816b03860034201802d0066202c0258250801b001c00882c703860c2c2ba816b046a00dc1fc84d50c9e040408a8611001a19040dc808703f100de2b883d7002e12e441740078002157c01d8566800315d4000801b0a7e071400b816b019e084c0eb80070616136c27d83270f020e1a00dc2310abd00062ba802b002e013415d85a902de14fc01c830b019e0714001801b01920e1c109838d02ee02dc143803f029e05340008037045e0af402e800501d204a42358144807300ac021402186921a4200cc019007200f404d8069049d005e03b8017004201e60e787330ac901de2bb81d5002d01a625381cd0e220d7a01cc22d003307040f681a9114e01e4079803e802f00e42b88069003215d421b81f7002e038200cc56700d200e4010857100ee04fc06080ff040e08140ab81d703a6159432580530102025431b85630386197c080855900321a9a04ac1db096613fc12c842d073608cc0728135050a14240e8834906be08a431780af016a0b9c080809506d20c342d84081800e0f8c41740778ace008403480c103a61c7c2b240698aee159c01c80210ae201a408685d30832107c38d832902b501a62b380210ae2157410c404b8d76145a01cc561009600e42b8406585de016c2d5404b8ac215dc01085710dca1932010c02103aa0292010c0a5047602f401081ed037e01dc03181750d12090412780c703110086034804b014a02f4010823b02ce073c10980cf00c901a601081d7033616fa032c1390b21012e05280bd00420714021c2310b21008602180bd014a08ec068857502ea00840328213007a08b41278379047605d423a824f01020ad40254021817a03442ba8043014a083c010404b8872096a010c0a5047615c40e780690042034c0d5824e8043029411d802101ea093a010c0a500d215c40e2804b004204e42c384b70b05012e12080a502ea08ec01f8287009603d60d1857080971abc23b8143024a012a068c0a50ae2073c083404381ea029404980d1017a07c4344823b02120a1c0218389044a17040814109814a079c2ba81070ae103d61058081014a079c2b880f50aea041e2f1856481eb07c4049823b050e03d2081c7670ad50086116802081fb1ca409840f582e20ad412d40f380d6041c0848185108d03960ed81c90466095a064c33d0a0102f62b080a50ae2073c13a40b9848202e2052c0bd014a04fc051c4ff02761ae4220842d03a6028a052c5670076157c0038577017a0c2c064857101ca15d407a816b04c603840818267084e0292072c0f30dee1d6c10a8487064e1c9415e40a384b60204051854a817b03242b3856b017a157c07e856b01ca1d6402d864b0795040e10683f908ed03962b880c90ad6039407a81030ae903f600882e3097a03f2081c1270aed03962b580e50aed03f637a801081cb0ccc0ec875b0aea20ec123856881470cfc1858161014503861068634819303242b040cd83a6165a064c567019200ec2af40c98ae2159c06481110aea) (ReplayFast.packedGroup 6 0xb7c2ba8067001e0066003800d0aea00a411b806705be00fc17382f5016e179c2cd802502c60b640024015802a0cc406083290e62081c1b584dd0ba609740ad4017800e0f7c033804f02d603d40788215010e08f41c7827307da063200ac0030b3200340018007028a17541ef804f007e03c40ab810104b60c54198873109fa137412f80bc801f02543218158801b157c01d80098ace000e00c80030036008c09140038032000c0068015000e003c222810d0976002411b820103aa17bc04e81cf0ba2138c0968511037a0d2434f400f83aa1884003816f03aa12ec00b85bf039e045c2e884e3001d005e0e58130802b00340018019000e005c1f0803300960ba400a40178aea001c26d84bb02de048c0078116801b00340ea8042801b001c00183e1001200341638669002b0074003401389be041a006c0190096001c00c8009046e048c00682df02be19a402084d7007e0a5c0d08049008e0d44039825b039e01f42bf8061050500360918003003200cc006858f00aa1c12006c0070012136c25d82370a7e073c3ca84df002a1b4c0068743002e046c2c2851106920682006c4db00aa2014041832701760032007c0670a7e075c0f587490a260a1c016400d800e0f840c9803f011d000e00c80130042001c0ea800f001a001c22280090006166c17484c88007002400182e90ad1000e003800309b6111400487b3069a105c20e854f0a8e039c26485b0801f07542ba800f0b52001c0048575001e166c17485eb0976136c0e785970d4a0a54083400f800e05bc033853f009e030c00181c501e2003c0bb8287026604a2010c0130042001c00482c70cd2073c1e680450b05008600380190012004c16386690aea015c010859b0e861b4c0c7832b066a02f2010c16f00ce006429f8009009e03d406180f1004211c41438027006200d2013c007007e02540bc802f02560a4a009c0190026009c00381d50096003600685bf03be04c2031c13501ee0aa2025c00709b61114348874306560cd41a784170a89009e01381cf0029009e0ea802700f2010a020c15f02161612013c1d50026010c0038019001208dc00384db052e0bf401f84450d2213ec1a4832705aa21ec07540218a7e00240b8800703d2109c0504013800e00642ba853f0056019c0b78021019e004c304859f0ece013c0788003038a17cc23880410425004e00380cf00f615d429f802b001208dc18280130b521d9c08f81228027001c0b78067001208dc027816301e2000c0e28471001e0b6400982130252009c002803f052e104406e4021800e15d40b780190a7e002411b802102be19a42c1857b05e2013c0b180f10b0a05dc01f812102f20d4412d4021800e15d400c80090042179c025859e80af001c2ba802b001217bc2d4804b87be015a010c007003215d40158009046e012c1ef80570b5215ec26d80d50e861b4c39784df0b3a165400b82fd0042068202bc53f01ea090c061404b8a7e00242c1859b00aa030c31c8191050e015c2d84041804e00fc0bc4019803200cc00383db05ea1c02019c0090ad100660ea803300ca048c00c86210e66196200cc00703da070400181fb0031004e0038009038a15d4027817501e203d4033812900260462019c1d501f5009603b80ed010d00260ea8008802b161c39485c8801315dc00a80088047033c0e081ed035200cc03181cf02ba05b417b8071004900560818023061e012c06d816902a90026004876700e9002600380410472008c18480db009601a40048327067a1d04400805301c6190c0a04009804608ec18480db0096053c2d281250952129414d80610012005418f8249013e024c13b874d04ad01a601184db0dbe136c184804b029e0494254829b00c20054332809e8083008c0208755019101061848297008e036c11d80d3036618b412d80930165008e02080230c121b34020806502d2012c01f81cf0ba2192c31d805301c61f3404f8299021100a6186804b0051010603280ff02d2012c19884fd082a027c07188008047008c2bb4029815e037a011c06500820c1c03481c10052135c03780cb0d1e1a9c011809900a611fc2b54069800e12ec19886d1033e0d9a032c043100e157a020c173007b014c14640298382135c037840f060e00a432a84e6807301a412d4025814e01ac05c4007800e15ac01e807f028e01340b3804100b6009401c813b03a6142c193864b0ee6132a012c0070ad6016c09c802500c901060b38007028e013426a8139028604dc02080ed0d4e001404582a104b61524119813d082501fe003856b0ece15da03cc79500eb073c2c94051828e013422086b2807b158c3ac80070ad500e600385488063204c31c40258d02038c10a8080803f03cc01f82bf015600c40894007800e00942b3816502ce053400f81110ae9007e036801e806f16640548596804b0754003c039000e048c01e8575004a00da01ec1db007e04e41068115025e019c0a48421078e02c40ac809100a2001201cc123000e01fc0e081ed00720c2c11d80cf042601fc0e08025024e00f201cc0790aed009603f81510295001e2bb807f0246001c40880250aea025c0a580378222159a012c07f0616135401f8115006e019c0a4806f052e01d407682d70f0a07441b8836f08f1001e2bb8853024601fc01f8025006e053411a813902b207043538811000e))) (q (q (ReplayFast.packedGroup 4 0x3642c6816101e600140a380e900c500062b0800d000e00541ed84bb001e00fc056830b028a0a942b4801b067a007c12d85bf00220ba409682cd039206a400082c0803f0034003800f064e05142b482370eaa13ec0c18483078208a200dc007001a05142b4800f007e02b4185866301e603ac15e82bf01b20014114821501a20a4407482e9047a0b2c07b8273069203ba00ac561001a003c2ba803f015a013c00a401980560cfc00e80f3057e1b0420481530db5005e006800f061600fc33180eb003d0056006800f061600fc06f80f102f20342007c0150042003a00ac00d000e00242ba800f07c212ec00a8029018e030400d801701ae05f422183c2801f1584003800d001e051400d800d000e05141ed87010ad1005e00a8576801f000c2ba8015018e008c060801701ae074c0368085064e0d0c007836b02fa09cc0618037044a096a007c00d0032003a00bc007001a000c2ba8029046e0054063803f0b5217bc027816301ea03c417a8087013600e400b860906020a72011c003002a06042f0401d801a0c340924015807a005400e80218f72002200ec02105ce0bd400e85688043005400483310182174c38d845f06d50076006817302a2167a00cc05f0031005601e801480370bd42b44015800e12ec00a83e1104a1cc200ac015001f) (ReplayFast.packedGroup 3 0x16a40c884870025000e00685750002017402982a300060fec005826c80070034027800100ba017c0bd8053007e064424384f9032e105407180868003001c006800f061600fc0568001021a0064000810d001204440018577000e0c9c00083e10976209427d4003801a003c2ba808d0002043401f80ad0616198c079811d057a0364360800501a2000c0068427001e0c2c01f80f902a604d4371846508ce0e32001c003038e005a000c00d000e003c01f80ad06160004015833f00b215d400e80eb0d8204ec2c68445002a10242cd859f010e0634071824a802b001c006800f067e00fc056830b057a034401580590276)) (q (ReplayFast.packedGroup 2 0xa003c5770ece000a000c0010a91001600080fe800715ac000c00100a6000c00383e10009000e00080530006192c066800d000e05140008053001e000c01585750ad2064424581d3014607f4222818d0021000e00380030002014c1ed8005832212ec13c4003800e000402984bb001e15d404680030bd6) (ReplayFast.packedGroup 1 0x1c0028001027601440a3804d02ce142c19383390012000c0c880e304b6123407082150015000e3fe800280170ab4001400980b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  intro h3 h14 h22 h26 h28 h58 h60 h64 h94 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1606,Z2689,Z4140⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z2054,(R u57 Z2922 57),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z952,Z2253,Z3192,Z952⟩,⟨(R u57 Z1248 57),Z2479,Z3945,(R u57 Z1248 57)⟩⟩,⟨⟨Z181,Z1752,(R Z2776 u22 22),Z4163⟩,⟨Z638,(R u121 Z2109 121),(R u121 Z2938 121),Z638⟩,⟨Z1009,(R u101 Z2320 101),Z3258,Z1009⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2541,Z3992,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1843 u4 4) u35 35) u164 164),(R u86 Z2799 86),(R u71 Z361 71)⟩,⟨(R u14 Z774 14),Z2167,(R u57 Z3010 57),(R u14 Z774 14)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z2369,(R Z3311 u124 124),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z1426,(R (R (R Z2618 u19 19) u35 35) u179 179),Z4049,Z1426⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R u37 Z1913 37),(R (R Z2880 u64 64) u184 184),(R (R Z487 u78 78) u90 90)⟩,⟨Z859,Z2225,(R u57 Z3112 57),Z859⟩,⟨Z1213,(R Z2434 u103 103),(R u3 Z3899 3),Z1213⟩,⟨Z1580,(R u60 Z2656 60),Z4077,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z1634 94),(R Z2698 u124 124),Z4145⟩,⟨Z576,(R Z2058 u103 103),(R u57 Z2926 57),Z576⟩,⟨(R Z966 u67 67),Z2260,(R u94 Z3200 94),(R Z966 u67 67)⟩,⟨(R u121 Z1279 121),Z2485,Z3953,(R u121 Z1279 121)⟩⟩,⟨⟨Z185,Z1756,Z2784,Z185⟩,⟨(R u14 Z653 14),(R (R Z2140 u58 58) u170 170),(R u121 Z2942 121),(R u14 Z653 14)⟩,⟨Z1018,Z2332,Z3262,Z1018⟩,⟨Z1381,(R (R Z2565 u58 58) u178 178),Z3997,Z1381⟩⟩,⟨⟨(R u71 Z370 71),Z1866,Z2834,(R u71 Z370 71)⟩,⟨Z794,(R (R Z2191 u35 35) u171 171),(R u57 Z3014 57),Z794⟩,⟨(R u71 Z1165 71),Z2382,Z3551,(R u71 Z1165 71)⟩,⟨(R (R Z1446 u90 90) u124 124),Z2642,Z4057,(R (R Z1446 u90 90) u124 124)⟩⟩,⟨⟨Z523,(R u101 Z1936 101),Z2896,Z523⟩,⟨(R u86 Z891 86),(R u60 Z2231 60),(R u121 Z3137 121),(R u86 Z891 86)⟩,⟨(R u86 Z1220 86),(R (R Z2460 u64 64) u176 176),(R u3 Z3915 3),(R u86 Z1220 86)⟩,⟨Z1584,(R u60 Z2664 60),Z4108,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u94 Z1647 94),(R u101 Z2740 101),Z4152⟩,⟨Z587,Z2064,(R u121 Z2930 121),Z587⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R Z2270 u124 124),(R (R Z3232 u64 64) u191 191),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3958,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1763 u97 97),Z2791,(R Z190 u67 67)⟩,⟨(R u71 Z745 71),Z2148,(R u121 Z2977 121),(R u71 Z745 71)⟩,⟨Z1022,(R u14 Z2345 14),Z3294,Z1022⟩,⟨Z1387,Z2589,Z4038,Z1387⟩⟩,⟨⟨Z436,Z1870,Z2843,Z436⟩,⟨Z804,Z2214,(R u121 Z3038 121),Z804⟩,⟨(R u71 Z1174 71),Z2409,Z3666,(R u71 Z1174 71)⟩,⟨(R u94 Z1530 94),Z2646,Z4063,(R u94 Z1530 94)⟩⟩,⟨⟨Z531,(R u101 Z1940 101),Z2907,Z531⟩,⟨(R u86 Z903 86),(R u60 Z2237 60),(R u121 Z3144 121),(R u86 Z903 86)⟩,⟨(R u86 Z1224 86),Z2464,(R u3 Z3927 3),(R u86 Z1224 86)⟩,⟨Z1589,Z2674,Z4113,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1734 u2 2) u33 33),Z2758,Z4157⟩,⟨Z596,(R u121 Z2096 121),(R u121 Z2934 121),Z596⟩,⟨Z1002,(R u101 Z2304 101),Z3247,Z1002⟩,⟨Z1341,(R u121 Z2523 121),Z3984,Z1341⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u86 Z2795 86),(R u71 Z320 71)⟩,⟨Z754,Z2161,(R u60 (R u57 Z3000 57) 60),Z754⟩,⟨(R Z1075 u69 69),Z2358,Z3304,(R Z1075 u69 69)⟩,⟨Z1391,Z2593,Z4044,Z1391⟩⟩,⟨⟨(R u26 Z456 26),(R u101 Z1901 101),(R Z2856 u103 103),(R u26 Z456 26)⟩,⟨(R u65 Z845 65),Z2220,Z3105,(R u65 Z845 65)⟩,⟨Z1200,Z2418,Z3756,Z1200⟩,⟨Z1554,Z2650,Z4071,Z1554⟩⟩,⟨⟨(R Z545 u67 67),Z2050,Z2911,(R Z545 u67 67)⟩,⟨Z945,(R u60 Z2242 60),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z945⟩,⟨Z1228,Z2470,(R u3 Z3937 3),Z1228⟩,⟨Z1597,Z2680,Z4135,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2692,Z4141⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z2055,(R u57 Z2923 57),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨Z954,Z2254,(R u94 Z3193 94),Z954⟩,⟨(R u121 Z1274 121),Z2482,Z3948,(R u121 Z1274 121)⟩⟩,⟨⟨Z182,Z1753,Z2780,Z4164⟩,⟨(R (R Z646 u69 69) u78 78),Z2117,(R u121 Z2939 121),(R (R Z646 u69 69) u78 78)⟩,⟨Z1012,(R u101 Z2322 101),Z3259,Z1012⟩,⟨Z1368,Z2560,Z3993,Z1368⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1844 u4 4) u164 164),Z2806,(R u71 Z365 71)⟩,⟨Z777,Z2168,(R u57 Z3011 57),Z777⟩,⟨(R u94 (R u86 Z1122 86) 94),Z2372,(R Z3315 u124 124),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z1428,(R (R (R Z2619 u19 19) u35 35) u179 179),Z4050,Z1428⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R u101 Z1932 101),Z2888,(R (R Z491 u78 78) u90 90)⟩,⟨Z864,(R u60 Z2226 60),(R u57 Z3118 57),Z864⟩,⟨Z1215,Z2435,(R u3 Z3905 3),Z1215⟩,⟨Z1581,(R u60 Z2658 60),Z4078,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1636 94),(R u37 Z2703 37),Z4146⟩,⟨Z577,(R Z2059 u103 103),(R u57 Z2927 57),Z577⟩,⟨(R Z969 u67 67),Z2262,Z3205,(R Z969 u67 67)⟩,⟨(R u121 Z1280 121),Z2486,Z3954,(R u121 Z1280 121)⟩⟩,⟨⟨Z186,Z1758,(R u86 Z2786 86),Z186⟩,⟨(R u71 Z736 71),(R (R Z2141 u58 58) u170 170),(R u121 Z2943 121),(R u71 Z736 71)⟩,⟨Z1019,(R u14 Z2339 14),Z3263,Z1019⟩,⟨Z1384,Z2568,Z3998,Z1384⟩⟩,⟨⟨Z386,Z1867,Z2837,Z386⟩,⟨Z801,(R (R Z2193 u11 11) u171 171),(R u57 Z3015 57),Z801⟩,⟨(R u71 Z1167 71),Z2388,Z3613,(R u71 Z1167 71)⟩,⟨(R (R Z1470 u30 30) u157 157),Z2643,Z4058,(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z525,(R u101 Z1937 101),Z2897,Z525⟩,⟨Z894,(R u60 Z2233 60),(R u121 Z3138 121),Z894⟩,⟨(R u86 Z1221 86),(R (R Z2461 u64 64) u176 176),(R u3 Z3921 3),(R u86 Z1221 86)⟩,⟨Z1585,(R u60 Z2665 60),Z4109,Z1585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1657,Z2748,Z4153⟩,⟨Z593,(R u57 Z2067 57),(R u121 Z2931 121),Z593⟩,⟨Z997,(R Z2273 u124 124),(R (R Z3233 u64 64) u191 191),Z997⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2499 57),Z3959,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u86 Z285 86),Z1799,(R u86 Z2792 86),(R u86 Z285 86)⟩,⟨(R u71 Z748 71),Z2150,(R u121 Z2978 121),(R u71 Z748 71)⟩,⟨(R u86 Z1050 86),(R u14 Z2348 14),Z3298,(R u86 Z1050 86)⟩,⟨Z1388,Z2590,Z4041,Z1388⟩⟩,⟨⟨Z440,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2850,Z440⟩,⟨(R Z805 u78 78),Z2217,(R u121 Z3039 121),(R Z805 u78 78)⟩,⟨(R u71 Z1175 71),Z2411,Z3668,(R u71 Z1175 71)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z2647,Z4064,(R u94 (R u86 Z1535 86) 94)⟩⟩,⟨⟨Z535,Z2011,Z2908,Z535⟩,⟨Z906,(R u60 Z2239 60),Z3158,Z906⟩,⟨Z1225,Z2465,(R u3 Z3929 3),Z1225⟩,⟨Z1592,Z2676,Z4132,Z1592⟩⟩⟩,⟨⟨⟨Z178,Z1749,Z2764,Z4158⟩,⟨Z597,(R u121 Z2100 121),(R u121 Z2935 121),Z597⟩,⟨Z1003,(R u101 Z2310 101),Z3253,Z1003⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R u121 Z2525 121),Z3987,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z321 71),Z1818,Z2796,(R u71 Z321 71)⟩,⟨Z758,Z2164,(R u60 (R u57 Z3001 57) 60),Z758⟩,⟨(R u94 (R u86 Z1104 86) 94),Z2361,Z3305,(R u94 (R u86 Z1104 86) 94)⟩,⟨Z1392,Z2594,Z4045,Z1392⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2857 u103 103),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u65 Z849 65),Z2221,(R u57 Z3106 57),(R u65 Z849 65)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),Z2420,Z3816,(R (R (R Z1205 u8 8) u22 22) u23 23)⟩,⟨Z1557,(R u60 Z2652 60),Z4073,Z1557⟩⟩,⟨⟨Z546,Z2051,(R u57 Z2919 57),Z546⟩,⟨Z947,(R u60 Z2243 60),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z947⟩,⟨Z1235,Z2472,Z3940,Z1235⟩,⟨Z1598,Z2683,Z4136,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2694 u124 124),Z4142⟩,⟨Z573,Z2056,(R u57 Z2924 57),Z573⟩,⟨Z958,Z2256,(R u94 Z3197 94),Z958⟩,⟨(R u121 Z1276 121),Z2483,Z3951,(R u121 Z1276 121)⟩⟩,⟨⟨Z183,Z1754,Z2781,Z4167⟩,⟨(R (R Z649 u69 69) u78 78),Z2135,(R u121 Z2940 121),(R (R Z649 u69 69) u78 78)⟩,⟨Z1016,Z2325,Z3260,Z1016⟩,⟨Z1378,(R (R Z2562 u58 58) u178 178),Z3994,Z1378⟩⟩,⟨⟨(R u71 Z368 71),Z1861,Z2811,(R u71 Z368 71)⟩,⟨Z790,Z2169,(R u57 Z3012 57),Z790⟩,⟨(R u86 Z1125 86),(R Z2379 u78 78),Z3324,(R u86 Z1125 86)⟩,⟨Z1437,Z2639,Z4053,Z1437⟩⟩,⟨⟨Z520,(R u101 Z1933 101),Z2890,Z520⟩,⟨(R u26 Z879 26),Z2227,(R u121 Z3132 121),(R u26 Z879 26)⟩,⟨Z1217,(R (R Z2456 u64 64) u176 176),(R u3 Z3907 3),Z1217⟩,⟨Z1582,(R u60 Z2661 60),Z4105,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1641,(R u37 Z2706 37),Z4147⟩,⟨Z579,(R Z2060 u103 103),(R u57 Z2928 57),Z579⟩,⟨Z970,Z2264,Z3211,Z970⟩,⟨(R u26 Z1296 26),Z2487,Z3955,(R u26 Z1296 26)⟩⟩,⟨⟨Z187,(R Z1760 u97 97),(R u86 Z2788 86),Z187⟩,⟨(R u71 Z739 71),(R (R Z2142 u58 58) u170 170),(R u121 Z2944 121),(R u71 Z739 71)⟩,⟨Z1020,Z2341,Z3292,Z1020⟩,⟨Z1385,Z2578,Z4034,Z1385⟩⟩,⟨⟨(R u65 Z415 65),Z1868,Z2839,(R u65 Z415 65)⟩,⟨Z802,(R (R (R Z2194 u11 11) u35 35) u171 171),(R u121 Z3036 121),Z802⟩,⟨(R u71 Z1169 71),Z2394,Z3635,(R u71 Z1169 71)⟩,⟨(R u94 Z1475 94),Z2644,Z4059,(R u94 Z1475 94)⟩⟩,⟨⟨Z526,(R u101 Z1938 101),Z2902,Z526⟩,⟨(R u86 Z897 86),Z2234,(R u121 Z3142 121),(R u86 Z897 86)⟩,⟨(R u86 Z1222 86),Z2462,(R u3 Z3923 3),(R u86 Z1222 86)⟩,⟨Z1586,Z2666,Z4110,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1712,Z2753,Z4154⟩,⟨Z594,(R u57 Z2076 57),(R u121 Z2932 121),Z594⟩,⟨Z999,Z2276,(R (R Z3234 u64 64) u191 191),Z999⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3982,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u86 Z289 86),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2793,(R u86 Z289 86)⟩,⟨(R u71 Z749 71),Z2154,(R u121 Z2980 121),(R u71 Z749 71)⟩,⟨(R u86 Z1056 86),(R u14 Z2349 14),Z3299,(R u86 Z1056 86)⟩,⟨Z1389,Z2591,Z4042,Z1389⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R u101 Z1891 101),(R Z2853 u103 103),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u65 Z840 65),Z2218,(R u121 Z3040 121),(R u65 Z840 65)⟩,⟨Z1177,Z2414,Z3670,Z1177⟩,⟨(R u94 (R u86 Z1541 86) 94),Z2648,Z4067,(R u94 (R u86 Z1541 86) 94)⟩⟩,⟨⟨Z538,Z2028,Z2909,Z538⟩,⟨(R u86 Z909 86),(R u60 Z2240 60),Z3166,(R u86 Z909 86)⟩,⟨Z1226,Z2466,(R u3 Z3931 3),Z1226⟩,⟨Z1594,Z2677,Z4133,Z1594⟩⟩⟩,⟨⟨⟨Z179,Z1750,Z2767,Z4160⟩,⟨Z598,(R u121 Z2102 121),(R u121 Z2936 121),Z598⟩,⟨Z1004,(R u101 Z2313 101),Z3255,Z1004⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R u121 Z2529 121),Z3990,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1839 u35 35) u164 164),(R u86 Z2797 86),(R u71 Z330 71)⟩,⟨(R u14 Z770 14),Z2165,(R u60 (R u57 Z3002 57) 60),(R u14 Z770 14)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z2366,Z3306,(R u94 (R u86 Z1107 86) 94)⟩,⟨Z1393,(R (R Z2615 u35 35) u179 179),Z4046,Z1393⟩⟩,⟨⟨Z470,(R u37 Z1908 37),(R Z2858 u103 103),Z470⟩,⟨(R u65 Z851 65),Z2222,(R u57 Z3110 57),(R u65 Z851 65)⟩,⟨(R u86 Z1210 86),Z2427,Z3854,(R u86 Z1210 86)⟩,⟨Z1560,Z2653,Z4074,Z1560⟩⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u140 140),Z2052,(R u57 Z2920 57),(R (R (R Z569 u11 11) u28 28) u140 140)⟩,⟨Z948,Z2250,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z948⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2474,Z3943,(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1600,Z2685,Z4138,Z1600⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2697 u124 124),Z4143⟩,⟨Z574,Z2057,(R u57 Z2925 57),Z574⟩,⟨Z961,Z2258,(R u94 Z3199 94),Z961⟩,⟨(R u121 Z1277 121),Z2484,Z3952,(R u121 Z1277 121)⟩⟩,⟨⟨Z184,Z1755,(R u86 Z2783 86),Z184⟩,⟨(R (R Z650 u69 69) u78 78),(R (R Z2138 u58 58) u170 170),(R u121 Z2941 121),(R (R Z650 u69 69) u78 78)⟩,⟨Z1017,Z2329,Z3261,Z1017⟩,⟨Z1379,(R (R Z2563 u58 58) u178 178),Z3995,Z1379⟩⟩,⟨⟨(R u71 Z369 71),Z1865,Z2833,(R u71 Z369 71)⟩,⟨Z791,Z2170,(R u57 Z3013 57),Z791⟩,⟨(R u71 Z1163 71),(R Z2380 u78 78),Z3491,(R u71 Z1163 71)⟩,⟨(R (R Z1442 u90 90) u124 124),Z2641,Z4056,(R (R Z1442 u90 90) u124 124)⟩⟩,⟨⟨Z522,(R u101 Z1934 101),Z2891,Z522⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),(R u60 Z2229 60),(R u121 Z3136 121),(R (R (R Z887 u2 2) u17 17) u22 22)⟩,⟨(R u86 Z1219 86),(R (R Z2458 u64 64) u176 176),(R u3 Z3909 3),(R u86 Z1219 86)⟩,⟨Z1583,(R u60 Z2662 60),Z4106,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 Z1644 94),(R u101 Z2729 101),Z4148⟩,⟨Z581,(R Z2061 u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185),Z581⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2267,Z3231,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2488,Z3956,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1761 u97 97),Z2790,(R Z189 u67 67)⟩,⟨(R u71 Z740 71),(R (R Z2143 u58 58) u170 170),(R u121 Z2945 121),(R u71 Z740 71)⟩,⟨Z1021,(R u14 Z2342 14),Z3293,Z1021⟩,⟨Z1386,Z2588,Z4035,Z1386⟩⟩,⟨⟨(R u65 Z427 65),Z1869,Z2841,(R u65 Z427 65)⟩,⟨Z803,Z2201,(R u121 Z3037 121),Z803⟩,⟨(R u71 Z1172 71),(R (R Z2404 u15 15) u39 39),Z3665,(R u71 Z1172 71)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z2645,Z4061,(R u94 (R u86 Z1528 86) 94)⟩⟩,⟨⟨Z529,(R u101 Z1939 101),Z2906,Z529⟩,⟨(R u86 Z902 86),(R u60 Z2235 60),(R u121 Z3143 121),(R u86 Z902 86)⟩,⟨(R u86 Z1223 86),Z2463,(R u3 Z3925 3),(R u86 Z1223 86)⟩,⟨Z1588,(R u60 Z2667 60),Z4112,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1726,Z2755,Z4156⟩,⟨Z595,(R u121 Z2093 121),(R u121 Z2933 121),Z595⟩,⟨Z1000,(R u37 Z2278 37),Z3240,Z1000⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2519 121),Z3983,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u86 Z2794 86),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z751 71),Z2158,Z2999,(R u71 Z751 71)⟩,⟨Z1062,Z2356,Z3300,Z1062⟩,⟨Z1390,Z2592,Z4043,Z1390⟩⟩,⟨⟨(R u14 Z453 14),(R u101 Z1892 101),(R Z2855 u103 103),(R u14 Z453 14)⟩,⟨(R u65 Z843 65),Z2219,(R u121 Z3041 121),(R u65 Z843 65)⟩,⟨Z1182,Z2415,Z3754,Z1182⟩,⟨Z1553,(R u60 Z2649 60),Z4070,Z1553⟩⟩,⟨⟨(R Z541 u67 67),Z2048,Z2910,(R Z541 u67 67)⟩,⟨Z944,Z2241,(R (R (R Z3179 u58 58) u64 64) u190 190),Z944⟩,⟨Z1227,Z2468,(R u3 Z3935 3),Z1227⟩,⟨Z1595,Z2679,Z4134,Z1595⟩⟩⟩,⟨⟨⟨Z180,Z1751,Z2770,Z4161⟩,⟨Z637,(R u121 Z2106 121),(R u121 Z2937 121),Z637⟩,⟨Z1006,(R u101 Z2316 101),Z3257,Z1006⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u121 Z2532 121),Z3991,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1842 u4 4) u35 35) u164 164),(R u86 Z2798 86),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u14 Z771 14),Z2166,(R u60 (R u57 Z3003 57) 60),(R u14 Z771 14)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z2367,Z3310,(R u94 (R u86 Z1119 86) 94)⟩,⟨Z1425,(R (R Z2616 u19 19) u179 179),Z4048,Z1425⟩⟩,⟨⟨Z481,(R u37 Z1911 37),Z2875,Z481⟩,⟨(R u65 Z853 65),Z2223,(R u57 Z3111 57),(R u65 Z853 65)⟩,⟨(R u86 Z1212 86),(R Z2430 u103 103),(R u3 Z3895 3),(R u86 Z1212 86)⟩,⟨Z1566,(R u60 Z2655 60),Z4075,Z1566⟩⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z2053,(R u57 Z2921 57),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z950,Z2251,(R u94 Z3188 94),Z950⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2478,Z3944,(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1605,Z2686,Z4139,Z1605⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
