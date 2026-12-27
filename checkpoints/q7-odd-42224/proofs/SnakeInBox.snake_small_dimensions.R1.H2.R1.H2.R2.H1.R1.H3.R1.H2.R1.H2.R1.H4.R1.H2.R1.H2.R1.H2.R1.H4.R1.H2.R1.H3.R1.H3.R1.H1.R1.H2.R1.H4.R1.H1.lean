import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2477342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 17046683727) (lf 55528088969251) (lf 55528088969251)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 112711552868493) (lf 10469212167) (lf 112711552868493) (lf 112711552868493)) (lf 129204227498147) (lf 114912724066449) (lf 7047028777)) (node (node (lf 954848892909928580) (lf 125354795368476) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550856883) (lf 53332287348809) (lf 7449747505)) (node (node (lf 414348759850450956) (lf 139650191573046) (lf 414348759850450956) (lf 414348759850450956)) (lf 106115691372719) (lf 121510733455517) (lf 8255135803))) (node (node (node (lf 4630683653) (lf 3326223) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 139653010145376) (lf 125905424130181) (lf 125905424130181)) (lf 1695949) (lf 468429893160960036)) (node (node (lf 5435957257) (lf 1105999) (lf 5435957257) (lf 5435957257)) (lf 11879686315) (lf 14430134419) (lf 15906726115)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 119311441764505) (lf 549504032302579762)) (node (node (lf 10671579287) (lf 13423345736) (lf 10671579287) (lf 10671579287)) (lf 17248559295) (lf 1826911) (lf 17249050875))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 5167947789) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 121510330785941) (lf 8389501005)) (node (node (lf 119307280507017) (lf 125355869110316) (lf 119307280507017) (lf 119307280507017)) (lf 434201) (lf 4501428942933745877018) (lf 9224480056518695862450)) (node (node (lf 88521357631641) (lf 14362894422) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 140202699612319) (lf 4722938507099913306174))) (node (node (node (lf 110511187370117) (lf 3178833) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289445) (lf 778319) (lf 9076870067985174806694)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 4353827965996922093590) (lf 7449960551)) (node (node (lf 102815008792731) (lf 15435874356) (lf 102815008792731) (lf 102815008792731)) (lf 16980123805) (lf 51133398294557) (lf 17114783959)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 125907840311429) (lf 141302345490653) (lf 1056895)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 24741763391493) (lf 125358553464916) (lf 24741763391493) (lf 24741763391493)) (lf 3837319128084159954952) (lf 106993846205060452603936802)) (node (node (lf 9961593105864873607174) (lf 11543830572) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 941365585509941392) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 94569274638376) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 5973401625) (lf 576521232422928432)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (lf 140200686117023) (lf 139103322218701) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 138553901154406) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1794255) (lf 125909316706469)) (node (node (lf 9731940489) (lf 14362001415) (lf 9731940489) (lf 9731940489)) (lf 8707655931444491223180) (lf 51132995624981) (lf 16040943787)) (node (node (lf 7896026205551422750854) (lf 139649252048936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855784546461073558) (lf 123709622493385) (lf 2007251)) (node (node (lf 14966579351) (lf 14362869846) (lf 14966579351) (lf 14966579351)) (lf 17248559265) (lf 53332690001951) (lf 17249050869))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 14832771277) (lf 4353927054535982596134)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 119311307415701) (lf 59930162339885)) (node (node (lf 720660063086346376) (lf 12214255668) (lf 720660063086346376) (lf 720660063086346376)) (lf 549473243359494170) (lf 14832853147) (lf 2023543)) (node (node (lf 123708011454623) (lf 15302418532) (lf 123708011454623) (lf 123708011454623)) (lf 55531042021381) (lf 9371954918370892693662) (lf 140204578824415))) (node (node (node (lf 110512261177481) (lf 3277151) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957412) (lf 1827023) (lf 57731273498697)) (node (node (lf 46731190509573) (lf 10469408796) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 122609976533143) (lf 8523735087)) (node (node (lf 837756402579759250) (lf 12886392886) (lf 837756402579759250) (lf 837756402579759250)) (lf 138550948757660) (lf 53332555767837) (lf 16577650871)) (node (node (lf 6644129827) (lf 14227767375) (lf 6644129827) (lf 6644129827)) (lf 8412634141899923931268) (lf 141302345474265) (lf 8658067553)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 123159664394326) (lf 55528357404677) (lf 55528357404677)) (lf 8560262142083443769540) (lf 15772475619)) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 6107603027) (lf 1925227)) (node (node (lf 84022336846697872777953286) (lf 12886278184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140413874196) (lf 5973385289) (lf 974931)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 140200551866543) (lf 121510330736797) (lf 16846250171))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 1925339) (lf 128108474179749)) (node (node (lf 11879456905) (lf 15301640199) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 414379549934632980) (lf 8389501035)) (node (node (lf 1677893641) (lf 12886310956) (lf 1677893641) (lf 1677893641)) (lf 1107989974220062870) (lf 1008925627905638600) (lf 2023635)) (node (node (lf 53328528793629) (lf 16913006716) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 105784551419033653416149022) (lf 16980484317))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 15906480325) (lf 131407277777063)) (node (node (lf 14161240211) (lf 13087473688) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 9003002018649834406036) (lf 139104127639725)) (node (node (lf 972865490711117960) (lf 1597492) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953542829) (lf 14698569883) (lf 974903)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 117111747322053) (lf 53332689952801) (lf 9445881521099733975230))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 5436448841) (lf 7047274569)) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 9076770979996205891734) (lf 131407411994799)) (node (node (lf 981886983952621714) (lf 12214460470) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 68725718556749) (lf 8523849851)) (node (node (lf 15235063971) (lf 15033172047) (lf 15235063971) (lf 15235063971)) (lf 98530627489893313900199942) (lf 9445746397716005191888) (lf 141304359002305)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 139652339056726) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 1695919) (lf 1572999) (lf 1695919) (lf 1695919)) (lf 486415151055323172) (lf 14430150867) (lf 7449960491)) (node (node (lf 100615985504407) (lf 11274936360) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 6510288921) (lf 1007667)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751483038) (lf 9298167940976811344028) (lf 70377133785196))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 6241787981) (lf 9003074085041039229092)) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 121510599237843) (lf 68726792478765)) (node (node (lf 84122774184073) (lf 13892943916) (lf 84122774184073) (lf 84122774184073)) (lf 450601) (lf 6376104027) (lf 2056371)) (node (node (lf 53328528777233) (lf 1597519) (lf 53328528777233) (lf 53328528777233)) (lf 1728707) (lf 140202833862875) (lf 69826438225983))) (node (node (node (lf 84122371432581) (lf 3244363) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 15906480269) (lf 9076870068535266394278)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 1761367) (lf 139104127393965)) (node (node (lf 50031738724379) (lf 14227767348) (lf 50031738724379) (lf 50031738724379)) (lf 16980074669) (lf 53332555817045) (lf 7986798679)) (node (node (lf 123708011454617) (lf 13893173320) (lf 123708011454617) (lf 123708011454617)) (lf 117111478853765) (lf 4722803383716452892704) (lf 2105473))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 5436416017) (lf 7047258185)) (node (node (lf 117108257235077) (lf 13892812828) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 53332287348821) (lf 1076488969238724782)) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (lf 69823216672799) (lf 105181121517887267174711324) (lf 8523833451)) (node (node (lf 12013887651) (lf 15435874383) (lf 12013887651) (lf 12013887651)) (lf 7896134315035445444742) (lf 9445746397715736690848) (lf 141304291885248))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 17047347326) (lf 29140078338083) (lf 29140078338083)) (lf 3837319128084159971396) (lf 6778806307)) (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (lf 102816082649251) (lf 123709085556881) (lf 7047028777)) (node (node (lf 954848893111279748) (lf 126454307012636) (lf 954848893111279748) (lf 954848893111279748)) (lf 12282388643) (lf 6510288983) (lf 576521232691560528)) (node (node (lf 10805813397) (lf 12886425658) (lf 10805813397) (lf 10805813397)) (lf 106115691372703) (lf 123709890928845) (lf 17114833147))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (lf 1679555) (lf 486445941139210276)) (node (node (lf 3288604689) (lf 1695879) (lf 3288604689) (lf 3288604689)) (lf 11611234469) (lf 14698569875) (lf 16846266603)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 123709622509769) (lf 2023669)) (node (node (lf 12819095707) (lf 1572943) (lf 12819095707) (lf 12819095707)) (lf 141300197744817) (lf 53332690034775) (lf 139105067180253))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 7315628109) (lf 1892455)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 117112149942421) (lf 8389500973)) (node (node (lf 88520954912905) (lf 126455380754476) (lf 88520954912905) (lf 88520954912905)) (lf 335897) (lf 14967087323) (lf 16980549861)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 55531042054213) (lf 140202699579551) (lf 4722938504900890050622))) (node (node (node (lf 110512261111941) (lf 3244369) (lf 110512261111941) (lf 110512261111941)) (lf 128104447385737) (lf 909391) (lf 1908841)) (node (node (lf 46731190542357) (lf 138548666662936) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 4353854988144777674774) (lf 8523735147)) (node (node (lf 102814874558611) (lf 16912449588) (lf 102814874558611) (lf 102814874558611)) (lf 16979959965) (lf 68725718605853) (lf 17114783927)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 125908377182341) (lf 123710025212065) (lf 8658083937)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (lf 128107132035269) (lf 15504023779)) (node (node (lf 1187975) (lf 425991) (lf 1187975) (lf 1187975)) (lf 1053944579064430763) (lf 1008921229322190992) (lf 128108474212521)) (node (node (lf 47832447000599) (lf 11274715176) (lf 47832447000599) (lf 47832447000599)) (lf 837769598262853778) (lf 53332287332425) (lf 576520132911300656)) (node (node (lf 2214846487) (lf 12482895930) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 123709890863261) (lf 17114816747))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284316102788) (lf 139653412798566) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1925327) (lf 134706081112293)) (node (node (lf 10805715085) (lf 14362402902) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 46734814781461) (lf 9224444023324234498218)) (node (node (lf 1253401) (lf 11543150636) (lf 1253401) (lf 1253401)) (lf 1107989974220161190) (lf 123709622493337) (lf 2007219)) (node (node (lf 14966841503) (lf 15033958496) (lf 14966841503) (lf 14966841503)) (lf 1153027620231053472) (lf 69825498701855) (lf 17249050861))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 15906513101) (lf 4353900032388126785574)) (node (node (lf 12013723795) (lf 102264782405656) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 121510330671253) (lf 68726792233005)) (node (node (lf 972865490711134356) (lf 12482723892) (lf 972865490711134356) (lf 972865490711134356)) (lf 549471593488007194) (lf 14967070931) (lf 1040503)) (node (node (lf 88521223381137) (lf 15435874371) (lf 88521223381137) (lf 88521223381137)) (lf 97926090784102505085681668) (lf 9371950412022486253726) (lf 140204578693311))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 1044928033423917192) (lf 1958095) (lf 860263)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 9076798002144061571270) (lf 69826438324327)) (node (node (lf 981871590655615122) (lf 12214362166) (lf 981871590655615122) (lf 981871590655615122)) (lf 138551351410844) (lf 68725987057741) (lf 1056857)) (node (node (lf 11208532131) (lf 14228774996) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 141302345474257) (lf 8658067553)))) (node (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 125358687682646) (lf 55528894275589) (lf 55528894275589)) (lf 7969930299079227113608) (lf 15504007331)) (node (node (lf 1433735) (lf 12482723847) (lf 1433735) (lf 1433735)) (lf 59926403964965) (lf 5704933395) (lf 7315742819)) (node (node (lf 87421443301523) (lf 11274838056) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 5973385241) (lf 974899)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 140200551866527) (lf 139103053717661) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3227943) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 1053962173398220994) (lf 130307497435301)) (node (node (lf 14026940553) (lf 15301927012) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 396363501956268052) (lf 7315742765)) (node (node (lf 2214797321) (lf 13087637548) (lf 2214797321) (lf 2214797321)) (lf 9076653868811560468630) (lf 1008925627905540248) (lf 2023603)) (node (node (lf 53328528793625) (lf 17047224446) (lf 53328528793625) (lf 53328528793625)) (lf 811075) (lf 105785658228184424664121374) (lf 9445872513900345131228))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 13758931085) (lf 128108608413863)) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 9002984002601856041108) (lf 139104127590605)) (node (node (lf 1269787) (lf 13422362676) (lf 1269787) (lf 1269787)) (lf 12953542813) (lf 16846119067) (lf 8523800679)) (node (node (lf 123708011454621) (lf 17046683715) (lf 123708011454621) (lf 123708011454621)) (lf 125907840344261) (lf 53332555735073) (lf 9445881521099197104318))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 32438747504683) (lf 6510223437) (lf 860261)) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (lf 864788446912544912) (lf 9076798002144061472918) (lf 140203773485231)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 51132995575837) (lf 8389615723)) (node (node (lf 11476983971) (lf 15034081376) (lf 11476983971) (lf 11476983971)) (lf 98531217785703672605851654) (lf 8302034753247350751392) (lf 141304358772929)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 927837191354318982) (lf 1105987) (lf 927837191354318982) (lf 927837191354318982)) (lf 3984712917445207425036) (lf 14698586323) (lf 7181459499)) (node (node (lf 118208171548823) (lf 13892911144) (lf 118208171548823) (lf 118208171548823)) (lf 4353710854812276670486) (lf 5973286937) (lf 811091)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 9298167940976811278492) (lf 70377133785180))) (node (node (node (lf 73735) (lf 3326251) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 7315529805) (lf 8707908163813707907236)) (node (node (lf 7674638256168252833928) (lf 16912539772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 119311307530437) (lf 8389501029)) (node (node (lf 119307280507029) (lf 116559775957036) (lf 119307280507029) (lf 119307280507029)) (lf 450585) (lf 6241869851) (lf 1859795)) (node (node (lf 53328528744465) (lf 1695939) (lf 53328528744465) (lf 53328528744465)) (lf 1859779) (lf 140202833862871) (lf 4722938507100450308190))) (node (node (node (lf 92918464454789) (lf 3260747) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289447) (lf 8707854109071898083468) (lf 8781695141208057757862)) (node (node (lf 29139004465171) (lf 117657945423896) (lf 29139004465171) (lf 29139004465171)) (lf 3288703017) (lf 52232775721043) (lf 1067481769849749676)) (node (node (lf 10404224882845128286226) (lf 14362001460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980074653) (lf 68725987057755) (lf 7986798647)) (node (node (lf 123708011454609) (lf 116561655005256) (lf 123708011454609) (lf 123708011454609)) (lf 125907571875973) (lf 4722803382616941264928) (lf 8658083965))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318601250) (lf 6510223377) (lf 7047258153)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 48934106603593) (lf 1144045712696787118)) (node (node (lf 18143888187405) (lf 125356540198966) (lf 18143888187405) (lf 18143888187405)) (lf 11732412989545260630046) (lf 123709890978005) (lf 8523833435)) (node (node (lf 8338730055520019054755) (lf 15436734566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486430125394151096454) (lf 9445746396616225063072) (lf 141304291655872))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 117661971955796) (lf 55528357404707) (lf 55528357404707)) (lf 3837319124235667931144) (lf 7181492323)) (node (node (lf 918820095555379332) (lf 11274616839) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361715875) (lf 123709085524113) (lf 128108608659657)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 53332287348761) (lf 576521232691560496)) (node (node (lf 14832345237) (lf 12482797626) (lf 14832345237) (lf 14832345237)) (lf 140200686117047) (lf 139103322218709) (lf 16980599019))) (node (node (node (lf 2508919334607006007301) (lf 3195163) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 774711505958748292) (lf 138553766936676) (lf 774711505958748292) (lf 774711505958748292)) (lf 1794253) (lf 130307766132963)) (node (node (lf 5436088337) (lf 14227767303) (lf 5436088337) (lf 5436088337)) (lf 11611185293) (lf 8043744303020015894674) (lf 15906726059)) (node (node (lf 6715326495144419672198) (lf 126455112319016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 135802505322647) (lf 123709622509721) (lf 2056437)) (node (node (lf 14966579355) (lf 1695936) (lf 14966579355) (lf 14966579355)) (lf 12953460897) (lf 69825498701915) (lf 16980599021))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 3984911095072614285324) (lf 61029808365639)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 121510599237829) (lf 7315497005)) (node (node (lf 119307817394325) (lf 138550008840236) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 14832853203) (lf 16980549845)) (node (node (lf 106113677910169) (lf 15033983072) (lf 106113677910169) (lf 106113677910169)) (lf 46734143692805) (lf 8265145767599913156766) (lf 141304358887615))) (node (node (node (lf 92919001391241) (lf 3178845) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289417) (lf 1712335) (lf 7047274597)) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 119311441748167) (lf 8523735143)) (node (node (lf 102815008776339) (lf 17046683700) (lf 102815008776339) (lf 102815008776339)) (lf 105565599924380) (lf 53332555767885) (lf 16577781975)) (node (node (lf 2885984291) (lf 138551887888456) (lf 2885984291) (lf 2885984291)) (lf 8412670172896167502018) (lf 123710025179345) (lf 8658083937)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 138552693194836) (lf 29140078338053) (lf 29140078338053)) (lf 114912455598217) (lf 15772459235)) (node (node (lf 1302673) (lf 1105972) (lf 1302673) (lf 1302673)) (lf 1053944578930204834) (lf 1728595) (lf 128108541542600)) (node (node (lf 47832446984211) (lf 100066832859176) (lf 47832446984211) (lf 47832446984211)) (lf 3557187605) (lf 6510288981) (lf 1007735)) (node (node (lf 4228128799) (lf 13893058618) (lf 4228128799) (lf 4228128799)) (lf 105015911309471) (lf 139103322218653) (lf 17114816731))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 1794243) (lf 130307766132933)) (node (node (lf 14026940557) (lf 15033171975) (lf 14026940557) (lf 14026940557)) (lf 3288719403) (lf 51132995510293) (lf 1941613)) (node (node (lf 2214797335) (lf 100067101294636) (lf 2214797335) (lf 2214797335)) (lf 1107989974220161174) (lf 119311307448473) (lf 2056439)) (node (node (lf 8191210140627843104918) (lf 15302393956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 69825364451415) (lf 17249050845))) (node (node (node (lf 40134925950981) (lf 3211591) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 14027432077) (lf 4353927054535982366758)) (node (node (lf 14161207443) (lf 12886147096) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 9003002018649834406084) (lf 139104127639781)) (node (node (lf 972861642219094152) (lf 1572916) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325099) (lf 16846151899) (lf 974951)) (node (node (lf 106113677893785) (lf 15436636262) (lf 106113677893785) (lf 106113677893785)) (lf 97926681079912863791333380) (lf 1843297) (lf 9445881521099734106334))) (node (node (node (lf 7379382255801213173892) (lf 3342687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044931881915957384) (lf 1712209) (lf 7047274569)) (node (node (lf 46732801122309) (lf 102265050841116) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 8191327264458147414166) (lf 110621361574202983892762670)) (node (node (lf 981886983952629915) (lf 13087719478) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 53332555702301) (lf 860249)) (node (node (lf 11476967587) (lf 14362001487) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 141302345474209) (lf 1056865)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8560226109437932765320) (lf 15772442787)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 6107619411) (lf 7315742763)) (node (node (lf 100615582834835) (lf 13087604776) (lf 100615582834835) (lf 100615582834835)) (lf 4228309015) (lf 6510288969) (lf 1007715)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 9298167940976811344076) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 1679437) (lf 134705543946405)) (node (node (lf 11879587985) (lf 15435874311) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 414377900465750036) (lf 68726792478821)) (node (node (lf 3246771085906328846344) (lf 109962706092076) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 3691421721) (lf 1008925627771322520) (lf 2056419)) (node (node (lf 18143888220177) (lf 13422362691) (lf 18143888220177) (lf 18143888220177)) (lf 1614019) (lf 105785658223678075989245982) (lf 2089087))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 15906611405) (lf 131407143297191)) (node (node (lf 1220629) (lf 10201194520) (lf 1220629) (lf 1220629)) (lf 3288719405) (lf 9003002017000365523092) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 647220) (lf 32437673631771) (lf 32437673631771)) (lf 16980123835) (lf 9224371956933029675162) (lf 8523800663)) (node (node (lf 106113677861009) (lf 17047249022) (lf 106113677861009) (lf 106113677861009)) (lf 112713432342661) (lf 4722803383716721393744) (lf 9445881518900173848766))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 6510223433) (lf 7047258185)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (lf 1466419) (lf 9076798001593970114710) (lf 140203773452463)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (lf 69823216705567) (lf 68725718556701) (lf 8389615707)) (node (node (lf 12013854883) (lf 15301640271) (lf 12013854883) (lf 12013854883)) (lf 98531217821735768159698950) (lf 9445746397716005191840) (lf 141304224555201)))) (node (node (node (node (lf 4630585349) (lf 3260687) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 126458870415456) (lf 95119098552453) (lf 95119098552453)) (lf 745549) (lf 486445941139456068)) (node (node (lf 1187857) (lf 1597575) (lf 1187857) (lf 1187857)) (lf 486413501586505740) (lf 14295916691) (lf 4501501009324950700074)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841255) (lf 123709622509781) (lf 811059)) (node (node (lf 12819112095) (lf 1572931) (lf 12819112095) (lf 12819112095)) (lf 12953575601) (lf 9298154428528259072156) (lf 68727664902236))) (node (node (node (lf 188423) (lf 3211569) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 6241755205) (lf 9003056068993060733092)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 119311307530389) (lf 7315693645)) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (lf 3557105689) (lf 8255168603) (lf 1859763)) (node (node (lf 10625473221738958618640) (lf 14228676692) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1613893) (lf 140202833862815) (lf 4722938507100450308158))) (node (node (node (lf 110510650499205) (lf 3293515) (lf 110510650499205) (lf 110510650499205)) (lf 128104447402121) (lf 663631) (lf 9076843046387410583718)) (node (node (lf 46731190509587) (lf 123155503644696) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 4353854988144777773126) (lf 1135037413930401964)) (node (node (lf 10404369013426501148690) (lf 15033172020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953428125) (lf 53332555816989) (lf 7986667575)) (node (node (lf 8264866511433774596240) (lf 117661166649416) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 123710025212121) (lf 8658083965))) (node (node (node (lf 95117487743109) (lf 10200743943) (lf 95117487743109) (lf 95117487743109)) (lf 96218878664867) (lf 101553310987325458780586000) (lf 860233)) (node (node (lf 702645114753925252) (lf 117658213859356) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959840803) (lf 5973401685) (lf 1144045712428351662)) (node (node (lf 414348759850500116) (lf 126456051843126) (lf 414348759850500116) (lf 414348759850500116)) (lf 106115691405495) (lf 139103322218715) (lf 8523833403)) (node (node (lf 1351717) (lf 16912449615) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 1859683) (lf 3162371))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 123159530176596) (lf 55528894275619) (lf 55528894275619)) (lf 3837319128084159971336) (lf 6913024035)) (node (node (lf 918828892453707908) (lf 11275395112) (lf 918828892453707908) (lf 918828892453707908)) (lf 837765199746654370) (lf 1008921229322191048) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 5973401673) (lf 495455339618631728)) (node (node (lf 8117288054694580748428) (lf 13087752250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200686117039) (lf 123709890928797) (lf 16980599003))) (node (node (node (lf 10000343173) (lf 3244315) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284316102818) (lf 139653278580836) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1925325) (lf 130307497681093)) (node (node (lf 5436219409) (lf 14228185172) (lf 5436219409) (lf 5436219409)) (lf 15906218149) (lf 1744981) (lf 16846282987)) (node (node (lf 7895918115861830975622) (lf 138549740404776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 135801968320663) (lf 119311441666201) (lf 2007267)) (node (node (lf 12819095703) (lf 14228652116) (lf 12819095703) (lf 12819095703)) (lf 17248559281) (lf 69825498701911) (lf 16980599005))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 14027432133) (lf 4353927054535982596166)) (node (node (lf 14161191059) (lf 10200973336) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 121510599237781) (lf 68726792429613)) (node (node (lf 119307280490633) (lf 139649520484396) (lf 119307280490633) (lf 119307280490633)) (lf 549473243359494186) (lf 16846135515) (lf 16443547861)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 9371954918371161129118) (lf 141304358756543))) (node (node (node (lf 110511187435657) (lf 3211615) (lf 110511187435657) (lf 110511187435657)) (lf 792726454291169416) (lf 1695943) (lf 7047274597)) (node (node (lf 29139004465157) (lf 92369446043676) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 122610110881943) (lf 7449927727)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 138551351525532) (lf 68725987057749) (lf 16577781943)) (node (node (lf 6644080675) (lf 139651399532616) (lf 6644080675) (lf 6644080675)) (lf 7822338331541218279556) (lf 123709890961617) (lf 1056893)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 139652204838996) (lf 55528894341157) (lf 55528894341157)) (lf 128107668971721) (lf 15369789603)) (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 5839167571) (lf 128108541313192)) (node (node (lf 47832447049751) (lf 102265856147496) (lf 47832447049751) (lf 47832447049751)) (lf 3557072917) (lf 53332287332377) (lf 974947)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 140200551866551) (lf 139103053717709) (lf 17114816699))) (node (node (node (lf 11074117765) (lf 3162407) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1925315) (lf 130307766132901)) (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 414379549934633028) (lf 7315742821)) (node (node (lf 2214797333) (lf 102266124582956) (lf 2214797333) (lf 2214797333)) (lf 1107986125593821334) (lf 123709622395033) (lf 2023651)) (node (node (lf 1318945) (lf 15436611686) (lf 1318945) (lf 1318945)) (lf 581699) (lf 69825364418591) (lf 16980549853))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707295297670) (lf 14832738501) (lf 131407277777095)) (node (node (lf 12013756563) (lf 10201096216) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 8117540287063797563540) (lf 130307900350637)) (node (node (lf 972865490711134344) (lf 548916) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224227823600260169882) (lf 14967070875) (lf 974935)) (node (node (lf 123705863938201) (lf 16912449603) (lf 123705863938201) (lf 123705863938201)) (lf 97926681115943859833552900) (lf 53332690051153) (lf 9445881521099734106302))) (node (node (node (lf 7379454313395251101828) (lf 3342691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044931881915941000) (lf 53331750395977) (lf 7047274537)) (node (node (lf 86321931657363) (lf 12886179868) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 9076798002144061571222) (lf 140203773485287)) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576148511) (lf 68725987057693) (lf 2056315)) (node (node (lf 12013838499) (lf 14362992726) (lf 12013838499) (lf 12013838499)) (lf 56630687899719) (lf 141302345441489) (lf 141304359002337)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 138552827412566) (lf 95119098552483) (lf 95119098552483)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 1695903) (lf 1572871) (lf 1695903) (lf 1695903)) (lf 216197523944275980) (lf 5839151123) (lf 7449960547)) (node (node (lf 118207768879251) (lf 109962437656616) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 53332287234073) (lf 1007699)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 8265136760400524181660) (lf 576529479968325724))) (node (node (node (lf 13221798021) (lf 3326247) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 5436448837) (lf 9003074085041039229124)) (node (node (lf 14027071633) (lf 15436144742) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 414379549934518292) (lf 59930565189677)) (node (node (lf 88520954929301) (lf 11543371820) (lf 88520954929301) (lf 88520954929301)) (lf 450613) (lf 1794139) (lf 2056403)) (node (node (lf 53328528777241) (lf 13423370312) (lf 53328528777241) (lf 53328528777241)) (lf 1630403) (lf 123710025195735) (lf 69827243663423))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402149) (lf 14832738445) (lf 9076870068535266394310)) (node (node (lf 15944596496403) (lf 13892780056) (lf 15944596496403) (lf 15944596496403)) (lf 3288719401) (lf 9003002018649834291348) (lf 130307497500845)) (node (node (lf 32437539397651) (lf 1695796) (lf 32437539397651) (lf 32437539397651)) (lf 12550774941) (lf 1810525) (lf 8523800631)) (node (node (lf 123705863905425) (lf 13422420040) (lf 123705863905425) (lf 123705863905425)) (lf 125908377215173) (lf 4722803383716721393696) (lf 9408965512754617893054))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 53331750363153) (lf 7047258153)) (node (node (lf 117108525703317) (lf 10469629980) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 1777753) (lf 1144045712696983758)) (node (node (lf 51129505521691) (lf 117659958689846) (lf 51129505521691) (lf 51129505521691)) (lf 69823216672815) (lf 68725718491165) (lf 8389615675)) (node (node (lf 15235080355) (lf 15302516836) (lf 15235080355) (lf 15235080355)) (lf 127008023060679) (lf 9445746397716005126304) (lf 141304291885280)))) (node (node (node (node (lf 2483200005) (lf 3293455) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 12175328519692063703106) (lf 486445941139456036)) (node (node (lf 2214731785) (lf 13422878792) (lf 2214731785) (lf 2214731785)) (lf 486415151055273996) (lf 14698602707) (lf 16040960235)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 119311441764553) (lf 679987)) (node (node (lf 14966595743) (lf 1597632) (lf 14966595743) (lf 14966595743)) (lf 12953575585) (lf 9298167940976408625308) (lf 70377133670492))) (node (node (node (lf 319495) (lf 3326257) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 7315497029) (lf 9003074083391570215076)) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 121510330785989) (lf 7315693613)) (node (node (lf 119307817394327) (lf 123156845821996) (lf 119307817394327) (lf 119307817394327)) (lf 434217) (lf 6376087579) (lf 1728691)) (node (node (lf 10625756950164884619280) (lf 14362001475) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 46734412161093) (lf 140202699612375) (lf 4722938507100450177086))) (node (node (node (lf 92919001325701) (lf 3342667) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 647239) (lf 9076870068535266164902)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 3288670225) (lf 4353854988144777773078) (lf 1957999)) (node (node (lf 87421711769747) (lf 15301640244) (lf 87421711769747) (lf 87421711769747)) (lf 16980123821) (lf 68725718605909) (lf 17114783975)) (node (node (lf 8265006124671624773776) (lf 123158724870216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111747289221) (lf 123710025212113) (lf 70927023841377))) (node (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 123709085556937) (lf 860201)) (node (node (lf 954848893111279762) (lf 123155772080156) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 48934106603545) (lf 7449976913)) (node (node (lf 414347110381682700) (lf 138550679928886) (lf 414347110381682700) (lf 414347110381682700)) (lf 140200686117051) (lf 139103053766869) (lf 8255266875)) (node (node (lf 24741763391523) (lf 16913129596) (lf 24741763391523) (lf 24741763391523)) (lf 1646665) (lf 6913040483) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2477342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec62bf855495530cbc19682cb15512ebe39d866097131cfc26944d78fda2e22267c4cf0e52135a5d6c72d06552eae0358416846319b41e28ba90c96191c11886e1148d2ea63028607148d2e9e2b384b0974b1c5c2584ba387862dfa5d0c47508112e7e11d8a72973b0fbc3254b9b85da0b9404d4b97836e176a40cc81901112e061f78aef8bfe191a525c78312ca1e0c5af8a0f172e23944ea8789133622fc52580d501f203c4577801696471e0c5af8a0f0a5a2c8a577c2f90ede1ce439a872d06220cfc19b81fd1252260411d832b03f60db45c04a4b8f062d7c5078b9711ca1c943c289d514062bbc52589b30e6e134426a852d077a0f744f38a270cfa0d7c4a38ac7841e2b1a5ccc36d07552e5e3c1834112c92e560d28170857b0af41454b9384860caa5bac66716e92e462b484b0971f1c6c30f4b8d891e12c25c5c4530c7d2e2623a85da970f04841974b858ea226025c1c859083d2e06138834696ff17fc30e4b7d823a13c25bdc3c30cea188a5bcc0eb16ef15a45b94b758bfe1afc30f4b738a160f0c25b4b71877a12da5b7c74d14552db639a87250d1618e25b5c11d06592da6343863896bf1e0c4b28b5f14321e0c50188bf13aa1e1c39c87370e5a0cfc19b83411252260447289b3023a2ac4197832d04860e0c04d81d500ca053c29285270b8e0fec27a4b6782a609c41a54b5f8f062d7c075890706c226ca5afc7830f12266c4ea8a0315de0be45af86d30db2289c4a38b65841e0c425afc48f09fa2d7c2594b63827a099a5afc7830f12266c17c848f0e9e2d7a5b0c52f15e12d7e1de876f0e6a1c94390831103fa186431f8a2696471e0c4ea8a0315de1e1439b872516452d7611d832a90b70f7431f4807883e201c42d4b5b8e6e1c941e8851f09992d6616281f3051d2d5e1ed863c96ab1c5430f4b2d8c161a1c5964b53966e088413586390c7a114401583e694bf071c52f4b51823a0cbc0a5814f169f009c5354b4d823a0cba5a5c60b0eca0fdc342865c96931a1c1344b3b8eaa1dc457d48558c3e1c543cc48158e820d3c24d81a102d501e6239847b083e01e442a8879102908ae2bf8b3a844f089c004822a968f030c2a4816a968b075417783aa90832074439884096871aec3cc4b41844209aa59fc19f016a026a59ec3dd09992cee24d84d49673182c1eb86850c792cde3a3822107c618f259ac7430f06182c37786cd0cb21f3c3558639047a09041bf821f050d2cce24f84ea9663046404d4b2f89361332596c2190c712cae30686369653090c32e4b2781f2134a592c06107b2105a591ca4b07a21332590c0b50586026a3ffc7ff10aa107a58fc11d07ee13c258ec6e50b4e1f0258dc5ff0c3d2c6623d870a962f0ff434483f8962b1dc43cc4b13834a153c2e34b11891e137a3e1c4050142100a3e0c7c30e1a1f02587c77d068d2c3638987190f7d2c061748b0096172a1c48f4b09859609b2583c3d70c6d2c163728702950b0bd4188416382c62a1242bc857083d0e4e3b1832c87230e441c9809a960716ec3b087d094d70c0c5354b01842e099a57fc0f70b261d1424c84d09017202c42f4afd85f20c4257dc5a70f7d2be6171809a95ef0e3c1964af5847e0e2c1944af38e7613420e7c1cd039e26aa578c47f0bf52bbe3c2878708652bb63f689aa95d70e1c1c4809a95d309b40f5826e95cf1fac2b385da95cb0df41964ae384760cba570c23f01352b2e0778aca95bf08641354add8c1618da56dc6d50c7106060c086ad0aae1eca56cc763072e0cb256bc451089e1eca56ac24304d52b4e3c187b295a31e3c1a74acf87ee1d942784acd8ee21b1c3cc4acb8476005a564c7770f35195632a87d6958f1afc3114ac58e8e2b0e1eb863c958308ec181832e957f0cdc4b44abd8476099a55dc3850ec61f3a55cc7630fed2ade00b8ab5876a0edc20b4ab3866e25e2558c23f154f2a9c1c08aaf8e660cc2556c23b06060ca2555c2c11553067404d4aa787020ca2552c2e7047e09b2551c7e90ade1b1c3cf4aa185ce026a54fc26f04da07ac1144a9d8bfe199c3104a9b8936134254cc419082e111c1f54a898e8e1cec3078a8909a52a5e3b084ee952b1d143c18a4495270fdc32e482590f62092548c6bf151f19cc3114a8d8a5a03c40a64a8b8ad2143425b49bd937a005a544c0f1002d2a1e24784fd09652a1624e80d2930f261c44a801695071fbc4d54a818a5e07640a74a7f8fea17ea53ec6150e8129ee0d2816a94f30dc43df4a778dce1b8453ac089083e206443d885694e70cac19781a7024d12ee39d84bb0c7929c62c284d094df12642784a6d8c161a1c32c4a6b860a005a534c50913b9299e24c84ea94cb1ab43cc4a6381e212742684a618aea1e6a52fc1d7013529760e2809a94b7155c3cb4a5990a62086044880b1041295e0e281d5013529560e481db0135294e1de84b294a3128c3a0417d830205f403a815702aa293e0018089100221ec40c4a4d800620164028802949715fc2c7843294930e141c78364948f000c20f880310ee2162522c5850f65290e218859c94831ddc3cc4a3f8f161e3421941c383a2070c04d4a3d878612ba217c42f002d08ce11986e70c9128ee239856d0bb528e62ae85a30bad28de51b85030a2a277251bca110a0e277a51ac5030a32236a519ca050a06281a518c3d7099928be339866b1445) (ReplayFast.packedGroup 6 0x157c03f80ed01be12a43908ba9135e1d9c121832b14d60874041407f8d5a21cc4c1877705f22afc44c899f00fa2bf40fe808314d614ec03f806504f22b2c1334083810603d413c453b83fa1ab444c89a515c21cbc391872d17aa0ef430d863f135909e60c38b67055107963bb879b0ae21e6417c89a3133a225c1b68349068e14ec34a841f03ca216407680df095221dc390880303d2000a0f2c36d0eee0be444c89a51346267414883470f322bf413886ad0d2a07f40f282a9083e01fc42f8bf9108626cc41d87bd056a09e2605c87317e3260c40289aa97d323bc5a3c5751591195632a833290e71f9c55f830111322694439833f12220d5c477857518be2d1c0eb8a5f07162b825a3c9a511320d5c47785750602267c4d5850d183e2b84196832b015602bc08a81370476005c10e8be9007121ce55f8301113226941ab88ef0aea03ac62f833f1222307c1968ae1023a01944d48c61171921be2478ba6904f1fa4402460980061824404884310dd202e14081fa900b159c56445498006201441344f384f2107c405883a80fb2fc403e8341118a2fc461b807d126221cc3ca84a70b3224e44998369060213cc3ed854889e7155c5f88c3700fa24c45a384f3181e24c449c888905de2b843b18c0a981f0cfc4844b4790e61e5425385990aae2d1c3ec87f3181730744a34b4790e6129c3ca8b47068223125a3cc0b181e0eaa2c5c5a109d515264a3858b168d13ce1c28bd9128d01f661b8c2500fa13cc174854918b917a627e851311b516763b481230659152627982ed05ca1e54253859d0b32155c6058c6718b2026c08c8351187217a42f0814b035a1524061816e9873129c3ca859909e60b94605855705da31642ce8c6701360d4408c8c630ec616f456c87390fa113ce3f384f28a8f151c2a187d089e713cc3da8351187113ce2798c5d18ca1e5425385990aae0d4463487f30ec60eac2f18bfb97f61f4411f8c6b8e720caa634cac9133513ce3ca84a70b32302c63283ab06a21f642794c67801a0114002804302020522632c37d070a318e3f38c3880fb01f4629c341119901f61b3807d0aae30dc6128c5f18a622643ca84a70b3a0bac3f38c5795c20c04624407d80fa0d9e19f891080fb155c61b8c2518be314c44c899f0f2a129c2ce85990682233403e8a5f03ae08fc570833114d604f410e826680fb155c61b8c2518be314c44c8795094e167403e8ae106020d9a03ecc370f2a129c612859918a6155c03e8c5698bf1d8c62f407d860222644cf8c630ec61e3c196832b022a08ec00b807d147e17ac2ef87d098c7155c62f4c6189ee13f40a7811d1351307e1c78c1e98a73184629898298c330dc2ab838f18bf2f644d94c2586ba309262ec341067e230a62dc11d09d931661be83830b3e2f5e4c68bd698af167c4c14c5580d605425a8c7490e9e2d4429289a898a71f9c2ab8ac898a31f9c627c7710f2d31361c2833098831f9c6204c4b829e019c6004c499592260a61fc0f500be052261bcbf1186e30fa439c5570fce21ca61bc7e7186d07d60fb81f50e81311e1bf87d2986f155c55f833706a230da622c5af0b5a29d2255c4ab095d310e36f87029053144428689de837b02240de881710f220a2620cac9119530fe19b892c987b1bbc3e74c3b88d211942fc4a81808a010c54044f38fe630e2276c4ed0e6213ca61cc557159230744cd459d884210a42ce487395920d4c49748419082022240ec873103930de5648966986b11242454b858e962e12619c50d0a262372618c50d09fa2842617c3ed082930b63a7875112ed30ae4c9899b0b4e2642614c7710f7d309e19b834111910fae1da83ea984b155c3f38ac906ae260a611c7e718431aec3cf4c1f936630763b8879a89571c6c25586209837045c277463b843e182c31d4c19823a13ba60bc10516212b86196832b02322b8260ac1150291304e600832a982308fc1954c0f86fa0da2606c11501de0522605c1cd03b21662604c0330201301e08e806b15013016335867d13c5300e1b686df0f7915162a2854309d52dbe3a58b6e98030e0c1c0809a97ff0cdc19f890c97db1cdc3e64b47870a1fcc0ec83ab0ec61f443e785df0bba16f41618bed016205440a7818501820da45218b4702020c041a7800905112ff62f185bd07562a861778aa097f71d8c3e987d108d61ce4353832b04861be25fcc395072e026a5fbc4850bf12fd60358bf3823a053a5a8c899133e1d3c3a689a9135e090c5a84bf18aae2faa5f7c3ef17c92fb62fc84690b7a026c0228043029d2fae3f38bda947f019405d47d5841e237a3e9c7d50e5a1f4a2c5c78f147e162c1b44a43884e290a5f4c3bd17cf1e6c38b84ae8c831904393863a97cb123c2704be38fd22f6a5f0c4750e152f7e12086f50cb12f7630586568b3f1f9c56445998b3e10942cc4b4180c62d025edc6c30f3d2f663b887db0f352f5e44a809a97ab2a1c25989a9091a1da43a04bd38e86088431c427f84fe07ea5e8c06904d92ca6391872716512f3e24a85a309b92f363b887df0f7d1ff643c87fd0005212643b884897831aec5e04bcb835e176a5e4c243178f01ac1364bc5877a12ba5e1c10509c1204643b88109783159c3cf4bbf89e213cc24f85c6810b115c0424bbd8eee2eee2b7879a9773217c20f4bb78e6213325dac59309a12ece24c851f09a1)) (q (ReplayFast.packedGroup 6 0x307e27684ef0092127c25080150771301e00a801311a12ff600a8013130d25b600a801310f5013600a896c804b03a403a83c5009a08240124bf590d216c25efc273149d2f5622f8a5907e92f3631e863908a20f9a5d8c6bf0e152ea604682f0967f1d7c3778656966b1c9439b84d095e71c9c5794b1b93e6146446b4af593e6140c4f74a6995ea29a44694af58a0e146c46d4ad18a3214544694a318e8e18343a049d586020e3c56849d186120c1c21649cd8e8e28c24e4c45508a213524e2c05b017527063008720937b180c39049bb8e8e18fa0b2c309093a044c0b280d293731e7c3cc85630aee1dcc5c149b782a205242908128933f1cac39f84d48cb7196c397865e92db004c44f49518b4e2f323adc3b509a908c63ad82308bc3178459f49338d0e2cd226bc51509ad005e4578016922b22ec4cf48d190fe2342479c89112d922ce44c8950914f2234499489f914e26f2444c8ab1229220e45b88f290f7220c43d4879916621e243bc8bf10ed21ae443886a90bb222442e4857913e215a451c787163522762338af48867228c21948439142210a1dbc049076d0ff623383fc87f3119c1fc43fb88ce0fea428c8a310a10fd622f83f487e7117c1f943f188be0fc21fac3af07e90fce1d783f287e30ebc1f84433913a10ca00ac0150865002e00584328027004c2194017938a005a4cfc9d1002d2346468801692db25b400b4951933e005a499c951002d24564e0801691e7273400b487b91e6005a43cc9c9002d21de4ea801690d7245400b485d9266005a42bc9b7002d21464dd8016908726e400b442d885a005a1dbc3b7002d0ee61dc80168847108c00b43b5876a005a1ddc3bb002d000e4218002907f210c41f4837908620da409c8431025107e435841e811321ac044484f90d62142419c8771065208e43b8822909721dc427484790f6215a400c87b100120be43d8846902f21e440b481f90f220ba40dc8791095107e42e841e8113207c0444817902e0222404c81b0111000e404800296a71a7c37d4231877e08c259fc46917f901e622e80789673002c5a94b358ebe2cd2592c4fd17192ad63f38b4295130eec5444a99956a2a6258ec7e5163908ce3ad823296431d7c5ef463b8d0e18ea58dc49b17612c5e2968b249627199c58d4af5876e2c5a555c30115e908d601f8234822300f40884237807e08da1e6c3ad07991bb623186ec8b6b11842da45b188c216c22d9c4610b650f3e1d683ce87970eb41e540578076015a02ac03b00a90fd602083f487e701041f943f180820fc223ec45d08f929ae2328c3494670e3c53548f788d62c82478c747167122062348b3e84571d1411543e7876a0f9a037c04300dd01b6021806c89131194244448b88ca122a243c465090d049e0228126825301140944125808a0492126c04704991be623586f88497011c125424f808e093a42ccc311465171e23485c6894b0ee425243e5876a0f921f4c3b507d11bde23586f68df711ac37d46fd88d61bf22e5c4690b95171623485c48b9311a42e443fd876e0ff21fcc3b707f10fee1db83fa907711a4589421588d2119442c40ed88da1c2203fc07f15562f541a080ed042a23045a388ca842b13f4286851109ee0cfc41d88810aea23c448d8915123e248448b811d18960852478c4fd0a2213dc4788c0f183a23da5a7c485013523de50c8bf513cd23c627b8c3117ea20a2440c8e711ea23fc60388fc90770cdc4758b4712cd20b637286938bfe1922076c0ed0aea03ac0f3cba50f3503b619f8341066e23b446088eb15921ddc17c88e711ee23c444088f30522159c2af857111fe303c483874b1686240410f8c1f042a23f4247872103ce03b406f8ba91206090c5a441e78eee0be457e848f0e961c8458a81e70d2620b441d886b10b908562928769023a053c0a58b4f0659079e2478a870e42008c0f38214983f1d2c47c836d1802019413382431006240a607c38518171fcc1d54bf18fe62fa62dd85f497ab0d4403f4b678aea30725a8c76507ee195a57cc10b09bd2b2e1fb8baa903b20740444aab86ba01fa535c7630f1e1f5a41dc55f10752106249872086f721041bd48738e5e1c8c31f48019002000a42fc05b04cd21662f989f2907715c420f48038dca1ef23fcc06516011a561d987208c3729044c9453b8ace1e5a13cc5cd0fed01fe3f3807f157e22644d28279016a113429d88ef0aea0d0462f88cd067e24441718ae114be0c045f8453b80fe09e405a8899134a0d0419f88cd1222070457c444d816a2aaa13cc07f157e22644d28279089a23bc2ba834118be233419f891105d6315a226c27900fe2afc44c89a5133e0d0419f88cd12220b8c175809b023230fc5568a6b002e0ca4077825902910a862b3879a84f309e44778575189201fc1608abf113226941c6809b05d60d9a13cc07f05822afc44c89a5133e01f43ca835713061ddc13c89ab06820cfc466891105d62d0c5fc809b135a1fe40d581a3043e17d42fb852f0912112c223844d0c82061c12d82a101de03d453580170953183c0fd427986ae209c4c141e58e3a187a03fc07f18a5020e090832c80ff1f9c439898300fe209c0e78be880ff2afc19f891100fe1444630806b134101fe439898317d20cfc488887313061ddc17c8abf1132268c4ce899f112e01f46058b510f361e642b886ad03ca) (ReplayFast.packedGroup 6 0x263c4c8806b023a368a6ddcdb5132636de2b78c218fd230826d1cda3029e07546004db59b5a260c19b834112ce232c6da89990fce07646db8db3181e266c6dcc771156936de27b852f0a5626244c783c30aea2f9a6dac9830682232c19b89671b5a05cc30b8db70fea07644c688951b66303c1d58c01070636d26dbc34111961494297852b132226246cc898e9b6b01940a8814f0646030408e8267006604043a285850bf617d424284830b960fa45974db3931a225417782e71802026c08c8d9f155a052c02f8259130e03141944da58ebe36926c0c5631b0136c61078daf86be24ba6d6c33f121d36ae2ae85a50ba92cc63b38b308ffb1ff46d4c8450795369e35f892e9b4b1bd41c387ce9b4701ac296811d029a2a345568da181f2261a6cfc119029d066e0a8819b029929163a28a44855f0acc15786489b3b0cbc39f8a969b37081c5264d9981d6365e1e18a869b2b182c6c9c7430c6d34be2a185471a5e1f32687c01d079d2c1e1fb8d0e81431d1c583409f8142027c2ec4d9199da13726c7c1af0755363649786c71329362e1f784e29b13219c2d94d8781ee133a6c2c73109a5360e2ad8d818eea1e6a6bfc79b0f32110c2ad8b829afb16a42d18a749af704141974d798e2a18726bbc55709a135d605b84129ae71f7458a4d718b5a1d5437287ba9adf0ef426a4d6d8d621dcc3cc4d6b8dd21b8c53a4d69804e00cc1354d6788ea356a6b2c4750cda040a6b1c7c5059e0e626b0c22d0c99357e1df84029abb19b437387089ab719b41f784068f8f04745be84ed0e7e1f1c1964aef8cca1d4c3728aee905b19944164b818eaa1b945c04d598aae1e6a6abc3030ece091c1994d5589421da4090830509e20cbc12183fa9aa7183c31e86390da60f9a6a8c4750bb1049627884eb035203040924d4f90061c543234bbf89da13c45df873f03561672698cd310c6d35360a880c1025135163bc8d449a97123c26e4c8f8d5e323a6a4c4990999351e37288030f821de46244d458ef629d26a1c5a718922f546a0c3c1080534fe38d86469a7b18443a04d3b81f2134c015814c9a7315fc2684d378ef61eea69ac3d9164d309623d8c249a671cbc39686370c722b5c698c03707cd1a0623a86810e1134be1c386f8960b1c5c68341038fca2c1207fc0ff000e040a696c2cf0df134ae1f180330c8134a6305865c9a4f1cfc2684d258a5a134a691c34f06a605aa690c2cb059a1f3a68fc84d07e1347616281f30511346e37f840295cb0c045724d1987e2212c5c14a598c92191c1178a5907e1345e2668d1589a2344e01a83e89a23032c0944b4f8bea17ec2de8b4e98f715ec2dc85f496633004195832d04922cc235bc6b718f5125e24a8497148d343e3b4811d14dd343618183050769293e0848107149d203e1e5882f101d342e3a383d70c7a1c9c39d84d29a13169c2ea46f38de61f3a683c7550b4e1eea63fc75509ba31fc3dd4d058a1612dc64383bf14e9340e166824a9a03187438d84ae99ff1b0c3cc4cfd86ba23fa67dc12109422b3a27fc4ff171929de385870508f611cc53b4cf986e231ca67bc57517b133d606a8a8683cf15d40f34cf3892612ca63dc60118f533c662e88c68317062c0ca85d690830bfc4204cef8c021872676c71b0c9533ae5c18603149933a62b38c5099cf1d9c30982470cb13396495835d11d1338e1b887bc99c322f44e98a7499bf0b4c3824393870a0e4a66ec5710d821e5a66dc45d08c2175266cc45d08c61c0a100c6030401335e30586850c71335606a8a5299a732cc6674cd18ec61f42667c8c3199b0d044854ccb8dc2191a664c60f0c7d21c643886ec998f27fc00a800b00262452662c5a10f7d330e1af893a809b27ac0264c078f0e1e1446b800b180d33061de863e997f1e143c38c34997b08b43244cbb8e9e2c4265cc7850f0e30da65bc751129132d61bc837710310806100861e99670d0c19f88c6980f235c3c28787180d32c60dc85da98cb1c2c632847b10312a0e54187f10fea2882541ca83136532be22e84630e1132b621c8437096d0f3642483cc99570ee41dd8740937b0bf44de83cc995328043f889a2994f11cc2b285d4994b12c421e84b28a8312440ac856119361502651cc9b0b6132861d883ad0965327e4b287f1129932764a687f512b9326e24885390961326624885590b4a1502642c77d032a32120c7c18d031e1efa64bc46308c21eea34ac3b10d2932563be85ab1909324e1b088e898cb1c2c382847318c932463be83730dd21ef2646c91b1919323e35e8b82991b002c00a801310d5322e37287530f75322635786010c3d321e2488559096132161ba87be99070f4c3428636809b002c0264c8182ae0d2a61ac9a5186925b6005896c98ff0fb436f865698fb1b4c3668c3792ae30da63dc20b0c3d31e634f86f898ef03040934c7592e60054005801311e52e4628780e317210336066874098e71df462f4c718efa200a637c6570cba0b3437d4c6d85861be2634c3c30c413196371884698c7182c38587090d5a1b7c31b8657077a31861f6840298bf1d5457d48038ea6200a62cc80910960fca62bc5ff0c952ff60058bfc9897068c0d58554989316942d58a74975f2ebc27a4c3f8ad2175a16cc2d900e60a7a61cc493096130de00a80130016229a61ac0150026002c4594c318d7e2dea612c47314e9))) (q (q (ReplayFast.packedGroup 6 0x4cc0dd812d11d204c46b2836107f3258c3618ce482630ffc445894f12aa1ed44b082430ece0d4c4a5813112be1d1c343860b07f201b45a9865882631df433e84750e961f946488409080e0f045ea85a71a0e137c24a8d6a809f19f428c888b129e2554098843d12be013c28bc6bb0d7e110e7198962887b25841ff874707f21ab421e43f98ece090c44686870c1634a45968b3907f22e1c453443d8cfa1464445894f12aa013e22183ed08ea1f9420384030bb61764381804f087a16942d58d6a888725843b382430cfa11d44ab888d1116253c4aa87e51a52257c2ec87030b561b7c37186e90cc2350c39e809d182504c633e84750dca1d2c3f285db0bb2040c38484430b4a16ac09889630d8615bc67241319116253c4aa835506be252c4958c9105ba1acc53a412f88ea253428c87e5025e2b9c2ed89630ad2324a097c4750fca146433e874b1c5e0d0c666894d0b9a0ffc09584a70a6a145c4ad81310206222c4a78955036606dc099812f037623a42048c8706a60efc4a58c9114ea1acc67245178a321f943a585a7162204b46a8413192c21d9c121847507fe22344a7895509b235546fd83ed07ea2134694895f0786145c20485650ab204c442386af112934a63438d289bf7101c201804b0786257c3438dfa8a2f145c70f85da94a717f438d8a530c7938f639f832109e938ee39e8e3680db2a9411f82e700da00a41344a739c1e29ca71cc04907f101b6047806d154938de600859d013538d66dd806d04d50e2e180823f07160caa65eccbd065538ce1af892a9c630cac39f84ea80b70bbc02d826e9c5f0d0419d89489c5b155c2b78e2b89aa03cc4744e298cda1b943f28dae96ef038c5bb4e278c2608f432c4c578cd2315a5cfc011173d0326064811f0b921552712c4a1024213d223bc4770bb12e7633485ff1739069e19781a70655388e0d584f49c4300d41f34e1f825e2dca70ec10517c9386e3708e1984ee1a726f7c4271bdd385e01582669c2b1afc1078b129c2723f41ae893c9c23134c268844f07d1383e0228047065d38360db856f0bb50bce1348dbb05e5382e11f8395065538263ac87150c95381e134802904d92e7e1818b9e96bb0c0c5ae4e058e761352701c49d01821352700c6370c821cd439d873d03e2088465584d501820cb2676cced09c137fe03183db082937363618b14819303246e64dfd85de30026f0cde1065609b40348c009bf736cc1354df98dca341a6fbc0631beb08841374df38ee2200a6f8c4f90ace169c3b887970baa1bfc6834def8862165a6f6c6e50eaa37526f5c36d163937a618183051165379e1fb84169bcb1c7c1884de386e231c26f0c043008e09b26efc6bb1625313e35d8c4e9bbb1d4c4164dd3860a30046e9809a9bb711ac23487cc9bb3026c57583ab033e1f426ebc2fb06e20c6a6eac5ff0cca19226e9c11f065937461d883ad0969373e034826e9b9b06840934dcb81ee14b42674a718a3a29c26e4c5b90f1a1f426e3c303048e0cba6e2c06f029d370e0a58027029d370632983fa83cb07941884dbf8aea13fa6dec303076d36ee13480b104d536d607580e111b12eee3b88bba970f0c145c34db38c16088410c83b70cb936c633a8708955f289c4f38a0f16f225924b6c8f912d90ca655783289b5f0fbc3aa85a70c8e1c543dd4da38fda1f84510465f8eca1a241fb865e99d71fa45d387170541334616382cb03f52fb6233846908d61d845f684f4971711645c54c2f802a30ba061c4a301861552626c013001603f2617c013001610cc1858caa985703ac5924a57974a1e5a35ac7730d6a1e6244ac4b311271c6c30e40719b6a264c3f680708e0311d42ea40719b5a260c1a088cb1b7626646da899300e215a44c7833712ce1c04449889506221c7452b48939b6a264c2b6855d1b7626644c180db01ce0c3c4494a5d8c0233aa380c6790cce26243808996930b1cdc26a4893912626144c5867319122e0c526860314af187c35f8dae912b36ec4cc8db113050cc617782e71802026c08c83308e03090c4c688950d1201ac2968aa504da0bbc52e8db28a930454546415d823a1da42908a6e817f01ac34640719b5a260c19b834112ce232c05f867300e102fe3a4874d0e9e1d2c4cb89911336090c08e8c4c80e3260c6d68db513260cdc4b383411196263444a80bf00e204743b48ab1155a0cb4182898700be295c6de4071930636b46da8993066e259c1a088cb1b4602fc6dd899900e206bc2eb85a118561fc43c18cd080e3260c6d68db513260cdc4b38341119602fc4c6889500e2057416982e905ce24bc04d86bf0e1611d410781191312187c035871d0292081e06a831082bb26444c18dad1b6a264c19b89670682232c6d18dbb13320eac1af87f1125e30ac10785d50d7e11d430f8b130c4611b44c4871b132e0ef403584dd0d1230ba038c991130636b46da8993066e259c1a088cb1b4602fc6dd899905de2d143f8835f133630ac49785d50d7e083c236861f147e1c540388d070e020a7a05fc9831b5a36d44c9833712ce0d044658da3131a2254449898506da30041c282ef03aa01944cd8dbd132230ac62f85d7161a175438b877b036211b426f8a3f020a01c40a480d5062205fc1038213017e15240ae4dbd823a05240a780d50a4e14844c48b73131d368e4c6889509ee145428685031312) (ReplayFast.packedGroup 6 0x1e7a73ac77719fd39ce1a889389ce31f9c3cc4e6f8fce33fa736c7e70f35374619f895688570ef431144298d8215dc3cf4421885610a42108bfd08d211ac6e8837f0fad39ae3f387990d8624e41ae89a4975f119c234846b175d39a63f08c729cab119c2348e549ccf06e42ec4e6586aa27fa731c1b70bad3986233846918b5397e234846b0f061d8c3eb4e5d8e2e322a125c35d127107ce0f9824a9cb704142714e59822a0cba58dc76916d52bd657a8b1a9caf119c234851d1c9d395608e84f49bb715bc5ec4af588ce11a427b8af497db119c234846b0e921d2c3a687510e9e280c4fd897313de1f4c6ed8bed0e6a0c8c3304e538786188a728c46908d6394257acc5b15e930ee0ec8c3a9ca30e143e94e4f8ed2299a6edc7631bb539360e985f6988f11a42358c46975f1d945d74e4b8fea074c2c685f69c9324e470a89f69c8f1fc43e94e458432085c36d4e43834e0e2c04d4e4188ea1c0a71fc07d134d38f63b38247065538ee3aa895a8b172bbc64583ed0b1538ce19f894c84ff08f413f485b84361b5c42d4e2d8d9e1b5c00a4e259006258270fc6bb0c453866196872b0e721ecc4b14e0b891e169c3aa84dc85371234258407980f20a6a700c3e3133d37fe33c8dfd8786144444a4dfb84ea29326fbc7bf05761eea6f9c5bb1837128460d4de1834e0cac0fd82c70731204e40988528f2316ec29285f484ff0c1c309821704fd1a963c886a5069d376652587450afe1eca6ebc0650291074604781d09a5f1e34697412f875e04ba627c7dd189d354e3a18d52963f1da458f4a71893229c26e8c78f0f161e345fe465b88ce11ac32d4d478ace1f7c60e4d059ba23412632c7e518c9074602481d0995f1f946a34a77995e29da118c3ad046135f66ed8dd89a5f10c46974d6b88c635aa612c45d184931162308d7c949f00f45274b4f88c231123c0cc3b169d15063c0854098931184624453b8fd214ea2e7c7590b9d04be230812e9ba700346e9486f89f221ba3fec3ad0ff9354e0048d529ae31dec6b84d338e4634ca24bc3b1092d33865008ce096731fa41504aa99c1e2aa22e4c5c916712c7e2938b1e9b9f1f746f94db38d0e36ca5c0c665170124ce3f8893281930bac06441b38e8e06ca5d1c7331c7919a63348ba29b831a2c6ff4da98d1637da6aac7571bad29c63a28a709a871d8c7054b7d8ed22df264cc77b1931320e3058c82997713f465d4bd580822f525c3c769170d34fe3b48e249a330d0c6664b3f8c222cfa5fec98d17f90596078816499cb011c6e0489d809222721fec04907f90fee02483fa98d31244249800318d1332e0f9824c98d3214c5dc83f11995304e2ff866918d12f4e391872f17992e7e075831096a71e043904b4b815e01ba5a0c3d709a52cae3f5879e958711d43368402952702340328129029d296e4a98e2912b5290e223848883a31be41fd84850bf217c40e88a4283430d3c0d08d2290bf19b41f785cf9a7e138228bc72f0e4618e2027c341009d10f61d583550fed078e12187671a5106ee1778dce82670bbc42f413186fa0c0419540c9843a217a044c6890ece090c1fb81310cba0bbc1738e3a809f0d0c6668e2f129a013c4a980890192145c4af413184861a2421e8a92825f169c2d28d1881931ab4098895902661d2c28c87e50f6a04ac34581e312c219ac0dd822d0476192432685fd0e2a1c6c1f68d070f762e444ad85a111d21da4712812f17a6229a044c95302661d2c28c888b129e25543f287b5025602244af81e312c219ac064895903761c0c382822d08e611ec32487150c0a1eec3de82b1189106ee3a581bb0ed2256c2d38b11020a37ac19440c98256032409841bb8b921a2c4ab888d0b9e06ec45382ef05ce374a2e7cb5d043236ec60045c98d162d020f1c68b12ae223412187670c162d2c32c8b9f03760bbc1738c010df6374c195869f1b661cac31c41bb8d16255c6fb81e31bc102264a9813312ae222c4a789550fca19cc0dd89590e0a0b4c044896104861d9c3448de11c0e0c0c0f1c305114d02263f286730e961c0c23d84730e0a0c4c2ff8dd50c8e2c4c157822d03c6351c11a836d106a0ca44278089020a0fc42d58b10887b1cf439782430d123782099c957111a1b9409989610e5e1cf41218689087906ee3f2874b0ce6129c4a9894f12aa1c0c23981bb0f761c543bc877b0c3e18743ff80231b5106ee2e885cf037504ce36f86e512c2090c3b386890cb1032635687e50e8e1a2c1eb80c912c61dc40998ac3166e0864453849d1c5a1e5a21ec32b1bfa3782099c7710fca1cec099851f14b62732064cc7d093615fc4e6851f07ae08ac3c386d30d161d1c44685cd0f6a1eac1aa894b0efa04cc5618b370432229c18280c301921d042e48767011a0e0c0cf83fd09160eac1948259082904ce4ad87e50c1637e44b041318a3222343f2813111d206dc099874506aa0d7c4a5892b087a257c34583d7036602843978735165615fc2c78c3696571d14700853587421eca21ec77d0e96222c4a789550fca19cc28b81bb0aba15b464a8c9118ca0b746b58a750c0238621fcc68b0c6d06ee3f285d70b42169c4ad87690a3e299c1f683f715de25820d9c3d70d162caa099c7e51776258a098c36112c62c54097c17307f104b607d80f3114d013e4a6851906863334717812b025e256402781b3036e)) (q (ReplayFast.packedGroup 6 0x370c0a6844d1d0f00cc1334e858f0a1e1c7264e8381de22ca5f6cbed0ea61d5450a406d84862e1c0448687123636cc0368dbb0e562baa635c243070a31ac3e84e5f8f061fbc3e6489d8cc2227432c4e438cfa100a71ac0d5099d381e0068005001e22ca626c6cd0c7d26363a6874f14290f561218385065201140918aa106561ce43958b5d07aa12643f8836106be38d43e883ab03ba16fc27380af12ae099c2c7800b045124ce39e82430cba381c6de47c989321a1c3058747166e26344bf88910fe21e0c1b089331c861d0463a85bf114627443e4498d84860e14735832a8f931f440d18e5e8cbf1e2c51843d58486126428f898d19f60fdc344865f189a13ac32e8b3f0b7e1f2439e861319560f540054e7f8d0e182c59b8e6b0e8139f62c78e5486670e3c18083329ce719f433989e09cd7090c6de8d2888d3129c23284689ccb08fc04d4dbd860a36f271ac78b1c6939862c1852915e1397e06781689c6f1d0c2c48e369caf002c00980151111196e2c284990a3a1d0432d8d489cab004c0058015002d394600582249c9b0f8c1ee8e4b8866392600980150769391e00980150016220a721c7470b1e38de3698ad29c6b1bbc55d4e2d8c1e1d0257bc3dd0dae1902538c30115ed060e3f787450b76126428e858514e22a5c4b985f50182060c07e4de7818203f26e9c24714e537461ec84ce9a671d344d74d138e9e26a2658c74b13653136022804909e1070e0e1878098771c3461d4c47808a011c1944c3b8fd62d0a5f6cbed145530be305821f0c79307e0828c01845a2fe61b6832897db1d6450c4bbf819e15520e8c0490b762c0c3e681d114052ebe2c78c34973718b43d947f789321fda04bc0971c85022604b80889543025c5504b6b812e38b2198c09706612cc604b8c4c9653025c6174af5812e374a575c0971c6d2b8604b8bbe9553025c598400b812e002a009c0970025297e04b8b9a94ab025c60f4015812e005251ec0971801113604b844c9407025c5fc4391812e0e424ffc09715d527ee04b8ae093ef025c55449f3812e297a4f7c09714a9026e04b809a8387025c0e149eb8e22159c51e43d580c60f546f349d98d76187a1efc3df099d26966d98b48931b1a241fb8b2892371a1c48d4973899a00d42684957899a134456b8d128d5f1abc53a491b8c1636cc2e48e3491f3003400280fc91af15343a047f78a3e273234ec6770c3d196e26880351a1911ae1eb84ce8873175c21c85d888d3283448285910b02331a232c5930afe163c4b64421820a0396180832e812f025c07289ff17da1d2c50187f11349025e04b89a487370fbc561424b8ed20c045b542158dc61a7204bc215012e280c1c28e7c813311ec6584097842a0db448d8099012e1ed43f0824b13de10844c6839b18e227ec1218baf023a39fa125c7e1042a0db448d824b08d625cc1be898d18e227ec3b3865b0fee1a244fb89d912ae03944ff846908ca392c47c87f50682366446b8c4713d51ec607584b088d703944ff8097042a1ed404c831306aa0e6a125c7e1042a0db407289ff13e631cc12542159cfe11ac501821501ca27fc4ab8e7d0ed21d9c4f789fb15ea0d7c3fa87b11c912bd6372866b0fc227cc57a85a71a0e1c5438b864909be24e6116810506511ec648d87230e5e03944ff8c3b03b2398429784f70a560eac2ab87b11a6627ac130863f091e2f12235c0e513fe11a42358e4690a3000c42944678fc231c210ac2151cf910860728e6484970d544c6421581ca27fc72f8a03042a27ec372866b0fc2092c11686490c9a1c546458e7f042a27ec07289ff1cbe280c21089ef0b4e0fbc4f989d90fea14bc61d442188ce11a408e8ba30659092e07289ff1cbe280c48d821513f61b945ae846708ca0ca419581050e7e0c144288957049627dc6e089d90682235c72a89ef0a0e217a125c0e513fe38541af8938842b246c233846b04860cac39e866081cb03943f389a5042a03946e889a4842b1ddc12540e581ca27cc3f389a511f215bc5de898d0f3e1b0c73940e5842a27ac0728a03134a1fcc21088d7188f14ac61d442181ca280c4d28e51067625ca10ac0e51406269421080e5140626943b089ef091e13f410a898d188e1fcc4f98ba706a623e407589568843085421047f79236119c2358e56842b1ddc3f38b4711f21e6c0728a03134a119423485570ace27cc3f98e4c81cb039473589ea81cb26943da879501ca1fdc73f81d90b9a1f9c29582149d031f9c5a34e7f92ae0d0446b4e6b97b215d447c87711cd5092e12587989caf182c3438656842b39ec10a4df18aae2f625eec2e900fd03964ab8bdd0fce2694232846900fa395c4f78df113e617dc73081d311ae23e40728dbe9cc3119423481d90bed395e5ee87e7134a0cdc1a0897311ae1da4730811d0a4a2b944f9880513192f764f5895717ba0cdc4b94dd186a626325eecdd113de36e44fb89a508ce11a43b48e5717ba299c4f9851f1bb6276447c84751cfe27ec081824b8d86092a6e8c7711ba227ec73f8ab513ed39fe48d86870cb639f64b9833712ad37466e889d90dca1dc43f3846508d2341c4f985290be239ee2ab8c1c9ba31b94335874b0ee21f9c28383ef10be19344018105045a0c641b6832912e5246e6e8891a97bb119c23586630cd62f744fd465b9ba2246c121865a9cf30fbc26e4e778d82) (ReplayFast.packedGroup 6 0x17c03283b91c46026a635c0d5053613d24dfc2c519950ec61d783b1137e169c26e4c2b8ad230aa62ccd070c8a1c8261dc3ef11e900f601e804109c530b60218e8e970b169c65d4b739362351c4d34b0389ee213c4a689b313561f8c58188ef16e61082571c56901d62e32210c9a90b4e090c3b38ae30e2e1df426f842113052dce1218767023a1484293832f134e26842e48b218ad203ac5b989ac960726ac4d987e3109e2c844d48b0313061df45714b039366213c59082430ece0c04195836d135226ac3f1835b16052c861218767023a14842938b871d660cbc40989a7134222cc2e4800501ea017c4d68149089a099c0fe821d186224c258fc9a11c7219e469489ac96072cec4d84aed81ea229a571c5a704861d9c62f87bb06da1b7c195873d1139213e1b3894c88ef06e423b46818dbe1a0241ac84f106927ae22f8c58915300f40208be511511d2607b87489077171c27a48138ece371a255c3c309562dca3fcc7e50e011c3e09f870e8f9303bc07a89148f8703bc07a88888e9303bc07a889e82c70c0408a81628e1f072c4fb470d89420484069883b1a7d19563c28d3c854300446e941d180da38ec4b2406d8e920d043a6875100da26345b788e112fa04741508a1d0b76149427683fb0e1a07443f986548e1b16ec08e852509de1cdc27680490fde397c58182cf1d2a280a150c06d131a1d343a8897d0682238408e8b6f0e1a1d2432a8385065a311c39587390e7e0c141818e6b14161c3c55882a1167d1c3e3a6806d0ea225f41a088e1131a047432a874916de0e14196872b0e7e0c141818e6b14161ce4194870d049a3484150c7d90fe20a84514465580da34ca1eac11d0a4205741fd806b151a053407c8dbd15c6220a036c75106821d245c2833f00da0f5461688c9121a22442dd8525102637cc32a87f303b22fc42fc84490912023c5a28ea106fe1c3c4ba807d12fe1ebc74e470f830a161407c836911e608f43fc46558ea225a41eac06d170a1d241ea82430caa16ec387811d0a4a3672387c749170a01b41ea86550b76314c3f98c6a8cab0f540368b850e9e0d043a488db1a260e143f98eb3168a311c08c8e9a87ab01b419f8b850e9e0d043a488c3123e04742dd852509da2a5c39f87370caa0e14488406d8ea201b4387897b12f20f5461d897e8e1f1d4403683d512fe25e43f4870f1d7225d2387c75100da2e14616834111920cfc48689790e1e2244343860b16423aa41ea897f0fd21c342908499164e1d1c75080f111e62994596470f8ea225a4036c3d5067e2e141a0870f00da3aec576811d070a3acc49387e9124101b638783d5170a0d0438687490f86090c3e483850652311c08e806d11c62d0c46f47c98f86090c38783d50e92314c08e8b87065e1cac39f83030b922c7c73589ab136226b44d089eb134d1f0e38783d5067e2e141a0870d0e92230c4938921023a24441c2832d1aae1cac39f83051cd60a8448e4713880a1f0c02a470f87aa0cfc5c2874f0e1a1d2450b8ebd123e090c6898385065617245a18a1287ab1d441ea8749170a30b41a088c9067e2434409896f0cfa22443c187950e1e25a43f88da5167e0e244ff8aa100ca0d7c1b0892d11d61c4c4bd86bf041e187a389c751067e24343a48b85185a1c4c34387c904de25d40fe8b9e967f2d14599ceaf0fa1204e29383f700d61a245658b3f0832111c63a85bf16650f565c2833f06820f547518aed1d6a0e1408e8eb30fda24821eacb850f060cfc3a7874907aa204c3f883851576369436f8c4706be3aa41d582d31d620bc4058891f124204741968d570652053c0a4873d0e560c1443586510a4e00d401989170c7a11d46d8892290270f5419f8b850e9e1d341a087491a260474760836704862e1c197872b0e7e0c0c58f85c91cd639cc4d389ab116626844d6850d000a00641e18a03013a11d44094e6b823a14840ae8d3b076d1726395873d048617247354ec187aa344c08e833f1d6624421eacb85067e1d3c1a0874911b6230c4668385188e0d7c0368089118a237c1ea88d30d7e083c5bd88d89d7f163c6584813880610241fa881300a93af650887e9142d3aee46e87e911c53ae638682a09d6f00d431e4eb58e9e1fb45084ea38fda2372658c00b002a3a8a52ac8ef13060d5c49849f38b76397c37785bb0fde2a5c276849f009227cc3c8858900162952593c747164d2e163a7874b06822e1447288bf1432047465889b3154f3aa41248aa699631d2c1a088e50e9e28645c2811d117e1d24658833f1252090c7588eb3170e0cbc51e830300ca375c74388769d17090c7458d291b7a0cba759c24306512c9e1f18b269d63090c1984c3d8f1630f2757c5c301353ab6121833104d93aae1f1822313753aa60ea81c501353a9e08e8ae49d4b045c0a64adb8e86087c56d4aff8a422bfa751c01311a13a860a581510236019404d4e9f8016004c00a88789d3b1e0c2dd8e5f0afa16243778b288f971ce439b832d0f9613ba74dc2431d26026c39e8e998dea227274bc5931b0d074608e85250b7613b427784990e6e074274ac9f317ed3a4e7078a0313f52b7e11d8ade83bf023c0ef49eb8a1627aa748ce9109f2142c4ee4e91940a14044ed405980b20542746c0671d193a3e033809a9d1b072c0a84e8b80be090c194832f126635a422681488b931a1c2e44e8980be)))) (q (q (q (ReplayFast.packedGroup 6 0x3a7259fc761167d37861818de093e714944f9465b8e8a196a4abc74512ad3b063f0880282c31d4c0b04d4f8ea6353a52ec3b314b93a260028e889cff1d9c73f4e6b893239aa745c6871d15025e707809690bf1d6442f4e1b8efe386a3e3c7690f8d332e0028cca9607003c5814eb18ece3ac2150c303054124ce39989328f971d8c3e54acb8a4e2b2a1eac76907a9047e182811e97ef075c5fb4ea38eb23b224f5c04113d534d62968d34973b1d645ce4b078a3e2c1a25dc7470975172639985c8985f1a1c6174e3d860638f259dc7df1675375e0ea8dd690b7183c42d4e738ed23b0271bc5cd1d45362e2c28d8a989b1d0c6264d038fde38da199c763066529c63b18a70987b1d7c61e42c588a6340a0f9c2c503e52f263318a2f179239ca56dc60b15b505fe2b9807702fd3b8670e895a9dbf1d9c1954edd8ed22d3276dc6d70d9e30da76cc833046925b63c2878712d93b5e1d683b30c393b5643685b091271c6c324415f8d8624d208fc11f02be034a25ac89309693b4e2388b4e9da33acc226814e9d9f01940a84aed81de2bb25fbc52f17ed3b362b983c7095d3b2e1d783b30c8d3b2624784fb1cf13b1e2af879a8f731ec433883ef0f721932762c6c31ae53b0e1058b7497271d9c5c9403180620f9a760c4a1024213ba75ec2b70c913aee36c8c349d730d6c4774eb590920f2a757c60d0c713a8e28c8c3311b13a6e07c8a889a9f1b946a74c4d8c1a313274ac9691d1f0cdc4a64d398e8a126c69c4df39be623f268acd151a9103964a6833701c93a0e33986208957143433c84aa99e7037c6794e7d88c611843e040e581ca25a272ec221043223ca0fbc0f103ed396e2d385010ff11a564e787710d29355e30983071aad19061ed864082c31b940b04d5f97aa357a33ac6750786100a71dcd6b1a8a1ef261cc0df187137ae08d84ec94a30c245284db187da192a54cca99006e105a6c5c57f1cf934f60d78d509a0700c41f4485190a20fca5ddc65d0cae07ac6814421814634f2072c0e513650706708803709a505863248715191503964d5884f02c2039444c87e3038226c43f18bbb135e1dc43f1884f02c2362c3b48e5a88332a3407c83b681cb213c0b088990fc603940e0ce831352140c21040e5929a1f8c4278161135e03944d485a70a061ec44d081c111de106439187311856269c69a8db100d62a344598deb155910663f185a70a061ec44d08ae3134e10646d8c105182f397426f441980d62b040a68a8d03ef03e445941c18fc6169c28187b1134207dc39187310832269c60b87e30b4e140c3d889a100d6053c0e581c11bd6344a0fbc06b03ee041465d84df134e1234570c74508311ec633883ef0f6107de71d8ac1029a03d445940e5935e05843b4811d1b622b8472d83fb11de01ac0a781af01ca1ca43a284ef134e16842868c3e81cb1da408e816100d6053c072822d15c20fb40fb8399873226b256ac2430ece1a1c6d98ad49d07090c3b3811d15c22e1c7598ac11d120eda72dcdb101de396a732c06b176b0f5c3458416883303dc5da43998bfe077e333864a81cb03940ef8328849701ac3458adf0832105c1ed8ab71a1a04540a780b713ed07de035811d029e0e6473281df089a092c6d48a8d03ed3996035811d029e0cb4194873f180208fc27788811b51092e345806b023a053c1808789049627dc22680b71b5209bc20d81010c52031c3a04e5b823a36c45708ac101ea0eda1ccc045008e02440498c4701ca0e6271dc11501de0532711ce2910ad1ec672d87b09bf315a42ea4df3920638a447a4ae1823a2b825d7c57f175d374e0c984de9b8f15442524db18ed204745708d9d029a36c41fd4bbb977623ba0fbc7890e8a0c043b4811d093203947078cab03ee355a6d8c0611b7936763b4811d029a052c05789f69b23169c26f4d8b9bf226a26abc7890e8a1d0269ec0a70bb12d063a38b4098e7351c4d84c018e7e36f45be416182c226ca581c21704ce0b8c175809a8e1b38544a341df833a077c1cc46eb847e099a1c6c77d0f7905860b089aa82c72004418823482c3213c58184f7129a22640b085a10b4e26a43b4811d0a42149c56089a707f613d469f873f091a0ee4386838c82c32c0c4d784f702c2041408e89a902c6269c2968d8b1341058e65d89a882c31f8c4a68b03135e13dc0b088ef02c626a437589a70a5a268433883ef0f63137438b871b0f7e300432546eb935213dc57141638a42058c4d3416191321f8c58189af109e13dc37589a70a4214b40b089a91342260c33883ef18e60db4194822d1b211bae4a68b03135e213c2538163135214c40358b1d06da2ab4194823f1132332c45980ef0f61058e3f18b03135e225c4d1884f09ee1da42938ac11342058c1b6824b188e0ca41968983047e0c143be8c9506e622cc3dd86eb199623bc2b480eb08ee3412665c05f01ea1ec669081490382026a0b1cb030a4e0fec3b4884f09ee1efc665877d1306058c1c6c8ef0ad21ec20b1c7690602383c555824b071a026c5608d210e1a3a0a0b0c0f71a422aac0b18161071a026a0b0c3011a422ab462383291a260cb40e081610e5a05241a7835700be10bc68e4d3387de10123adc3b90eb5348603281cb02911c3607a870c9a27311c73283289997123438b870f998a13d2386c11d0ed2383c196832f0e1e1c3411d82cb0292) (ReplayFast.packedGroup 6 0x19020ffc1ff0412291a10ac77d04ee08525cac54f17292bc603682f90efa1c8202dc22100b52a3e250811709e12a062b78be291f30e1408a832c8f031df41a48b0f02aa055c5ef46f39b86371236cc9ef0f011b460118eb48d4b1e2c3e883330bbe1e02327c723176d10361ec83d11c910cce3c586f283873a6c3458e65166e08641db41439496050c20685290b0a1d142688731099e0f4439f8f130fde291434f87cf1a721b640e18e2f0c9e253419988c68c9f0cdc4b48333184d070e5248e0f072a070a206ca4b0b9a10345418a44881b14a42c28143099e1d142688a4b07a21cfc78983d70d5a1b441de8947144e25941d2c20f151d050e2c2852914961d1406a8c7b028625941d287f5148a060c1aa835f0866266c4a386cd05f22d945134227844e07ac44e43a5949631ec0a189b287231b4c21941838b0a1d142948ad715e211fc2668d491dbd050e2c287450a521fbc52286d9030603dc53183a506ca10342198ad715e211fc7188d4903ae050c209841b00920ff432783910f9d10363f786a5038e075c0b5840c8d4b17ec2fa848514f6103620688990721103634f87cf0e661a921d2c5850a521d143f78a4503b23984219869f066714a40ec858517e21fbc2fa85bd0e8a298c55d81290bf61214540814f13fe103471887ce830716143a287ef0a523cbc1b08333030610cc61e8387073e23e43c0418386c2060c2c287450fde14a456b8af108fe38c426683a503b6127407e8005004e35f42098da507f930f63f78a450db21a7c61e8abb1c5e231446388df1c2a2382795c69f08651b663f785850e8a1b6436884329d773aec4984c7b8b9a2a0c2c28529093627343a28973086210945258a450db60d641b1835f136616e463d88a3018603f40e38168886710cc00a800b00260ed41dc84cc9e271d1469c84d11e171cc478144418d920a7c2208622982f1d5460b4bc38e7e12345e1832e9de71b9c117864c99c71df467144e589ca38e275dc6d11d753ae675c898285bf1ddc4c142d785be0b5c53a48639092218a76fc5f1033e3c4a75fc5a709c537261808ede8f7f1d8c785419186ea0d240c887be9a5b3b9426a465b8cb634b46e44e5f81da105271ec74309ee144477388d8852b0a543844e058afe3afa65fc79f0ad62e0a370c6e11de5196e2dc8e5e86d738144dd434d8e861cd439b8785197e2ebc36984d503e218fa199c3d70b0a14a452289cd099e1b34369849b16610b1e1a682c7050d07c64a683671e5625340fe8f2d043207ac10b81ed03e207bc7988c53129a26b4498801100da035444c80f706d60d943c4833313660cdc18889690e32196c71e8e15135d38f63b38e3d113a0db436f87e10f793cc64a68f2d03de07c40f6821703d60044795806d1e5e03dc072836b06ca0cce3c48333157d3cbe466881586822532199c3330ec60e3c40a4f2d929a00cc7964f2b929a00cc7958f2d916603c46294f2b909e1d144a6821706d63ca607b8c52856b0dcc1a382b50f79214621284310db5043627e848f1976137408688509c631cc439185850999043e26f84dd021e27aa401cddd15de200c645822d07da0db42d08e309e4f1eec3e082b11a893c7e2b78f1e9e4b08ec581402d800e00b40948dd69e3b26b44d889311e3a260a42ac6c710a93c8e021805f0eb53a661208e989e431ddc55a4d8d8f361e7c3bb8d8c9e3f1fa43cd4f1d8d8e290278dca9d132918a631487409e3307ac0f7832a9e2f075c75480e49e2b1d3c1f786710c953abe23884791c750a2614489d49b37090c5c9873d0cb935fe3678eae97d31ce43eb4083860a020a561c51d17d126d610c8268875f0ebc1d689b51586272a310cb830eea35fa109c2131b3512b62b28559095a18822a6c54d0b953c4e2a585ca8d7b1af44b14dbf81c636fa057c44d015e09b2788c93f13be286c787c20f16f53c3617b82f912cd16ce0ca85b29e170e3c19546d98b121b645694f0995ae1b4c6ca4f078cd61922164c6a905921be2781c4331e053c1624884b09e07004c75341a593aa06942a785c49a97118422f8d4b13d93c063a78d4a94f7153c53d4eff8ec62d7268ec6a91a3939de2b88e769d8f1dd47634efd992e1dc44fe462194ba188217ec2fd04ea2c3a229c23903f500c622980309a6334c431c4efb92c20fdc4ad4ef9801a00144684e4b92e613341e88e4a961b1df40aa85ab161a0d22773c7370f0a1e1c77346cb86120eda35cc6cb0d722ee277bc0a9030d3bd63c987409de718143234ef1845a3772020cef109a100ee020803b080d3bc6266897301e60ed2162c2c507d211441544e9b87ae1a2c5628e9b1a153bbe0e38d9e9ba303e46e84eed87c603e42674eeb8dca19b43234ee9806e0ed242dc49b1c9a133c07c83b910b60052773ce4d0999016607c80589dcb03cc07d88d09c2301ac02f8e109dc719c433389e09d930ef45434ead808200fc3254e83942e04744714dc7875a0ecc74189c681a303446e34ea78016005465546bd8e86257a25ac3c70d7a12d256dc68715b52d3612187670e6a1ce45a6889c8e23123c38849f38eca27ca749c7671d59196e3b4865a9cff1d1c73f4e8b8ece3a2a04bc301012d386e3598e1a9c1713e47054e7d8ec63a4a150c76705412b2e3448aca98d31da4753485b8e8e216a388c71118d138ee73e8e3a99d714346754e9d8eca)) (q (ReplayFast.packedGroup 6 0x41465d8a0b0b26163c2bf89031c8e1a4426f85d50bae1c5c24a81b11bee3092599c8b712c226bc19f8925152f280c50a806b013e155c5588ea90292053c06a84c7164a282a501c06b023a10f45588ea89083258419f8925135e1fb404f855707fe11d428a83fb0baa168442a8a2b0b4e28540ae811d10821da46358a0a90ab1d8c3c183850fe21f423cbc5031b2112d626284cb02a10e7e0328a03060a39f204fc9610fda0e7c517809f1206288c25a89af06ba250c1078854896b12d451446af8fda2f0225ac09f07eb2f8c48142138ace1e5a04fc39f145e288c4b0809f1b6e28a46068a0b0a1a15a407589af18722c945bc8c87096212d450a89e3091a0fd45158b5f1e6a288c5178db714521fc44b087ed0a4e084c2eb85a1152e047441342138a4e288c4b089f9139622dc45a81af036206e410982ab1666019c0a842139012084c53a43f58a1a2584075856900da1fb4258848d16f2278c5928a15096a321c5d289f9139622d41a088e10a4e30640d881b907ea35ac2e887090f7a1c0c15886ae983325843f685d70b420cdc4be8769183130364b08f3512c201b43f6839f145e027c5118db714521d147388a150a0627e44e588b5181a14b44f18475135e0cdc4be8e6514561e0c3f88e6118862aea732c4751b56396c2d3856d0bb211dc0d88d6b1e4e1c22606c39f145e027c5118db71452133c1de89af12c23984311820f1819398635f8c0c95731aec2b7879e873f0e7c5148ab9120639846e289969cc30e7c5148ab9120626bc5408b0186a2250a55ccab91416258458083d71b963cd2580c9af073e28a44fc89cb13c6301423a887116012fce1e7802100460c42438c7ed0d861c2c38182d50eea35b458a879f0ad6211c438439f935e2fcc4928ab914161d1c4b0809f116e0d0419b88e112fa0f541fe8a150a0633044f18c0508ea0e7c0258065081228f41de899f09aa1cc44fd439f8e8e22dc1cf8e490292046408a8aa1157a220c1f18221007208ac62684d51c8e1cec5c54abd84322af2724cea9027e2ac21cfc747116e133c2688eed02a2343439881d5073e27ea660c52d1cc930361af894297e70cfc4b04ab992c22ae47994b0186ba250a55cc09f094e2c0455c890294071d8c45b805f00ca220c5018b5c957317344b088b706820cdc47089af12fa07344208bf300d6017c0328531147a052c08c81151542220c1d58b5d06c22ae25f9c841039a22dc0a48151023214c4550868b18192c064b0809f0ad203ac4d78341067e0cdc470892512fa3924420c8b70ed204746eb8ac115623aa457a814900be220a2e9c06b04dd027e04f85d3120626bc4208351132d21063f68bbd01fd209e19b897c8ba7027c1ae89ae8427084c64443f59ad61eec7938ba50ba61c2207fc35f145102fe2b48e60813f02fc5058943013e265c5f989ae813f02fc505850d01aa258403687ed160203fc4a182f905920c4441389af06820cfc19b81fd0406083451488e1124a25f43f88a2b0efa324464a8cc107f6278c04f871b096215a41b08902813f11d44b082f900da27e44e588b510821c840018a4d091a123c4298809142a0fd408e8769080e13d42d0809e99831a2c03583a704dd2c0605f8a0b01aa258445b8663135e19fc60289251982265c4138341066e28a4470897d00d62f8c55289031d5215a45804cc1817e282c4d7894317e72d941aa8a2896cb1fb4138c56717b503fe4a189af017e282c138899716ca0d4c07f4b6592c20d4c4818c2b142a0cdc634897c84e302fc505850d0fda03544b0806d13f2272c45a82f906820cfc19b88e1135e24944be82c904e2209c51487431e261ecc35686cd06c2391c48185370ad22d941888ba5187230ac101820d142a293408e8ab118f23ce415a819110120b746324b6592c20cdc4be833f124a26bc1a088e1116e198c602806b154a3aa4580ce49087b149c5f94271817e282c3f68271100a28a2138c0d505921d0c13842c992c20be45b28a2284e3258406a82f9017e282c4d7831103fa083c51186d306c21ecc481873519822a2a05fc961087a265c17c88b70fda3cdc47080f701e203e44818883067e0cdc4d7892512fa0f5411d8303142a140c05f8219095209c41648f3b13c62c0479c8bbd14513cee2968e9a9e7328ac52587f115752c0623a877d0b4e396c52b81770bb102fe4b080d514460c440fe820f12860ba458080bf04d13cde1a08960887b258421e8f358682238221ec0f901e2220c2e68961116e3cc44be843d1e670cfc492443d860e01b411d87bf01ca0df45568119026e2a8421e4f31866e2582599c76113fe2cca796c2a5005e08a2606c9b504de088460688829beb017c6fa49b5847626d2738c4990a42134252bc2f906951e5e35d8a568eeb1dd42ad879694f31df453c4d2f8d5a31425fbc7771ce11a962dd87f30ec222dc0ec8bf70f2217e44ff8d2f08921a947234f138f0e1e147234edf8eee1dc44cb837f145539860d885d6972f15a45cb4e49964a2852718c575164933fe67f89429c1f39d44a14dc58eee3c7a566c7db15992c361ba8b0c98f704541828d211cf930f63568d7297e30f5c2c98dca97c70d844d743918e8e13346648c4d09360e425efcb6b19912ede105885485bf0b7c3cc4b6980d61a2413546418c162da220cc06b0a421da408e815d158210640a642098d16) (ReplayFast.packedGroup 6 0x10e045877d1c0e03fc04888910126011c0228329074201140238329065e1ce4446874500da0124021800f000a0d0443f815d11560cfc44381830292053c26387b306be0e7413682670c5e08a20c1c36d001e001400681d915f6005a049c88d001e024c4488045008e03fc703808b06520cbc39f809106da22341b08c6703b21df4036800f000a003400b818318be22aa0c1c049008a1c3a0a1c385188d03fe0078005001a22cc4488047008a0ca41c287e1117d024645d87e7011622ec44c888d01222244023804506520db41c288bf11561ddc021800f000a011400680ff028605240a780d5167622bc295889f091e3b1c3cd857105f201b43bb889b11422bc41a382b503d21a6c57e8799052613ca0a1c00f000a00340ec8b3b002d03fe007809386823be2048c8bb001e001400688b3111a01b44488049008e011419783290e7e0db41c280ff09e9022e44880910116024c5eb800f000a00340a1837d1165050e623889081ff22fc2d087db1851027e4d7809f1286060c07f409f873e258404f8143141603ac1fa41838fce060a04fc18310820c3450a82c90286282c4b08a23041e30c44f1809f0667155c592409f813e28742a3852f03061f8451587d9135e076445b8b6107aa1b6432d83870666391a1eac9610ec6209a0a1c96103061f6404f8a1d0a8e26bc0ec852b073e1d142c28a7f0fc228ac0a18ad30896122419b80b9181e25f2186c183061a282c4208547013e28740c187d9135e07642c2879107a90c361648a230a8e027c50e852512c2083c0c189af0d7e1f8451586a516f6278a164c291030626bc4b0830d066e25f41cf874306c20b241eac7e114550e7e4208182861b3ccc4b042c98a8e26bc0c187d9013e28740ec88b710aa292460785e110e1060e1648183013e28744d783d50fea0c342a381d912c222dc19b833f12fa24941b0839f15420e7408c88e11ddd0e7e1d58a3d00ca053c06083231d0e0402164c3d5013e2874441857d135e1fd4186854703b225840a58151066e0cfc164897d124a17e408e8119073e172a441c09f143a0c344d783d50a8e076453f82c9813e28744d783d50fea0c342a381d912c222dc19b833f029605444be8925023202cc51e8aa10755060e04f8a1d135e0f54186854703b2258445b87450b0a29fc531818309a21cc419b833f02a225f44928f23016628f45ae4183813e28744d783d50fea151c0ec858506be250c4b080d50592050c5b087b51e26060c5118355041e2bf44cb42c981aa26bc1ea874506be250c186809f143a151c0ec858514fe1fd444184cd0e6e126c3d9844b06aa391c4cb86cd0591220e04f8a1d135e3cc44be8547061a0f543a2858514c603e444181d914fe258422388b507d2122405c833f136a249245ac09f143a26bc3fa84471e262e6c1f443d5916a282c186809f143a151c4d781d912c2240c4e58337067e25f449283d507fa27e406a80f101f2220c54b83ab155a28a409c85eb096a2ba455e84130d192a5e11d89af0a8e258445b837d147a265c032826703fa2bf2514c547116a282c07c80f1110608ec514830d155a2d7409c864f04ce2ba455e83bd03fa198c70f8a2293f328a404f8a1d135e240c4e5854703b2258419b897d181e28ac3b888b514160cfc492830d116e052c0a8811500ca017c4418a3d16ba1c8c3988d770f35240e4b08827011a22d4505830d013e28742a389af03b2258445b8a3d0232370c0a580f111062ab479948b5945226bc45a89971602027c50e89af0a8e0764186896100fa240c4e589f91b9a28aa4fcc7f30b7a17d24e5c9af12c222dc5508f329207027c50e8547135e07644b088b700fe250c361809f143a151c4d781d90f322c5476f8c0b145522d63bb88b519fd238612c8328916b258404f8a1d0a8e26bc0ec88b717ba3cca186c96111c2240c18688b491c3258418788b5935e027c50e85470a56282c45a8a290a4a285471888e0920725844d7809f143a151c2958a0b116a28a418880eb11c3238448148b5813e28742a389610a56282c4d78355132e0be41b0890301d60c444b089af06be250c1078a2312c2027c50e8547066e25f445b89af03b20d7c4a1820303fa14ac505833f124a1fd41b0890301d60d544cb8525142a123c29789e309ee1d0c54383bd078a313445a83ab154231b408c8f3906522bc412d8a52916b258417c89af13f2272c45b88b506da0e1451e8a2b013a1e021efc0f907bd060e04f8a1d148a1b342c285470a56060c4e6849b1c8d196e218865a91c30d4c1ae8e0f132d21c604f8a1d116e2a84173839d0fc228ac56985bd18f21f4a420c7e71451151e79b88e0813f258479a8961104e027c2ab896113f2272c3f6833f135e24942a38a2900fa282c1ea83fd108233044f18c0508ea2b244388b01132d210604f85571842288a2a3c961067e24944d7806d116e21044f1806b14060ff450a85030a8e1c8c39887631456169c54b8105064e045408c8cbb1542282c1368267198234d433181fd1446220c58189430d7e2e3c26f4a97916e25844d7833f124a210454b89e28a8f22dc4b089af067e249442089e3140601ac04f85cd166628ac59183850fe221543e7854706c2171404a81c50232367c37c8149098e37ba599c8b712c226bc19f89251082278c5018a150a061fb404f855700da272c45a85a71666))) (q (q (ReplayFast.packedGroup 6 0x375c17c8325022a0c7c3a08615002e006417e87808983070c6c5874509a603c407c80170c2a0c0c3a084c10702282c1928a7f09cb01940a744c1955a046409b8a3d09731eb41d541c38e7e1cc425c84c10386054403284bd941627ea0e1c7310e7e29fc0ea838113f5051e4d5893f0e8a01b40a3833712f2051439d8731093a12f429681c31ba2286c00b80b31c2a13ca25ec745028a12743988487097a133c74b80f9002e139409b8ac0897b126451b848713be1274398873f097a2b2c599836109c92cce508805f0292046451e85c510aa2884583868f04862714017813289cb021c00b8acf14162d720a2c4cd09aa14b40a280f101f203dc09d8487010e005c5568acf14150f7e29681c2828f26ac49f874500da109c0a3873b0e7e1cc424e84991666108c1ef80f900be14b44ef84e5156613dc5088acb029204642e2885514422c1c3478243011e1bec1fa4b33884e2cb450d833712f208ec5ae838507021bec70a8764816708ec5ae83310702282c5748a7f015202cc51f4b2394fe053a0a3c745099a1354296813b01e2051c07c8423165a2c8c54f8337147a25e41c18aac965b1b4c10c8cc8964702444098ab295d71d1439b872d0f0a362c72a84cd09aa04ec07880f908462b045594add93560d7c50f4adb8bc2136c181874088331064045815c801f284451b81b31436322c2ff800e95b326ac1a08add140e287c46e833f12422bac51e82e7066e25e41b08829115e0e0c08c832915b228846d18ada95b31e0c55d8ad907f6265c3958def15a52bae559835513260be41b088ff140e03ac59183ab06da0e14510846715d52c8e53f8ab1047e04f413381fd0621216650583aa90532164002882895bb0cfc4908add16030d0446e4add943e26ac54187d900da2bac3728b0112f2338c56e4b018fb226ac50f8a8315d6281c0368b011422216458389df00d62b6c1d1826d0d16286c70a835f127d0e8e1d18a3d163f04641944adb80da2c045088b0713be1b943358a1f045a37743248a1b0e861a2c52980eb15b5294e38e831103fa294a583c6e50cd60fbc6b089b4960331a4002811d1326022c3be8c7119160db42d08b1b17460ca257dc6e500da338a575c9ab140e2bec55985c906060c1412188af002e226c02f84f304ce08745754afb9356281c19b89790d1e136c12181d500ca0cbc413811d0a8e13cc50885311436277c0a883c319e92bae50d893f0d7e3c4256ec35513252b6e1b088fe934b090c4d24ad58232026a342c2470d0a114e601832a85070c1c1418452959f0bbc51f4a038932157c3a04005800a280a565c0051c912ade0028f3a9553001478b440d800a1032553c0051dd1070e00281c2954300145ee40af800a02ba54bc0051d4d010600280409513001474d4961800a258242dc00510b5092e002824a8eb700143ad48af800a22ba53fc0051d5129b60028ea0910700144414a5f800a2cfa413c005104d1d9e0028766811300140444a3d800a2a82198c005066128be0028aea945700146be4a29800a3432347c0050d1d288e0028caa93a300144e84a1d800a297a1dac00507690eee00283ba885b00142164a15800a2ada217c005085d0ee600283b888470014211407f800a01fa505c00514791136002844c93ff00144ff49fb800a27ea47bc00511ed2206002888093df00144f749f9800a2a2204dc005013527ce600811d1b85278e2d5818f0bad272e28f84ea937f0b6c382483b8ed22df408e8525107526d61f786710dca217c08287e117f2353a3cecba50f39190e3218c6c813f372404f49af9d32027a113c227013d1906320809e934b2da404f49978c8631e21d7c643075d26366cd809e92fb3c2404f49619da2027a4a1ce27013d24ce5a6809e924b2e4c04f41e383c6027a48dcadb013d240e6ab809e91e3190c6f948bf963e027a45dcad5013d22de5dd809e916b2c1c04f48139026027a32ac655013d22be758809e85430a8404f48ab8c862632450ca6d013d17262e4809e913b3a7404f489b9266027a44cc9f3013d22463218b6e911b190c5f648879d66027a441caa7013d21fe56e809e90e339fc04f4841985e027a41acacb013d209e749809e8ecf3a2c04f4765913a027a3afc643137d1c3e4d2809e8dfb246c04f40898112027a37cc6431c4909fe13f809e8def34a404f46f59b66027a378cda5013d1bbe5a8809e8db331bc04f46a59b2a027a34dcc7f013d1a3e554809e8d1b33ec04f46899906027a343ccd7013d1a16673809e8cc3318c04f463b8c76027a32ecb2d013d196e478809e8cb32d2404f4657959e027a124c249013d0906120809e8ca7194c04f423d847a027a123c247013d0fde1fb809e8ca3194404f46138dea027a308c6ef013d182e378809e8bc3184c04f42438486027a2b8c75f013d157e3b2809e8a8f1a1c04f44f38d12027a26dc767013d0ff6342809e849b190c12643fb8c861be2127c643049d0fd6330809e87ab196404f439f8cba027a186c657013d0b2632186f6846f190c51741838c861bf20a1c611013d03fe305809e8127190c1fe40918c861a32045c64307f50126321868e808f157c7824005800a0cdc446404587e620d411b4043977a21ea007c4db0e4100160458891000a1d8c45f877d0ece027c0238045065200361b68ec0800b22440078005001a381c021814310ed) (ReplayFast.packedGroup 6 0x11863a186d30d1103964d1887f105203944eb84f300d6209c19b897088bf1cdc3c28787098d11762af83f7073d039641483ff067e2464072800f134611844f4846313fa0d7c49b845d0fc2280422f86a51e1e27d2352c9a310520394007846313fa1fd422e87e1140211844f48b5f0de20d0446a81d906aa144403687431a961e4444c811d1139117e35686bf13ea151c07f87431a0634c222ec9a3067e246423189fd06be24dc23089e90a2219f4414845f08ba262c35686bf13ea151c20183bd0d49118e4d180e5001e0d0446a81d908c227a419f89190fce262c55086c3126d11864d1867d01ca003c19f89191052118c22e84610d5a262c3ec87e10fce28044fe85710f061d142c286f10e0e0b4c421887f86822352421c9ef158614ac5318a2b181e2a4a230c9a30cfa0394007833f123220a4036884308c227f43f38cd888c3118423187f5152a2914500876f12f1210e42189f50a8e1d1c33a887f126e1b0c4fe87f51d0a2912421c6bf0d7624dc1af89fc8ceb1d1c10f864081cb01b42e686750f6a03943f1892111b919d628a845f08ba19d41de8e428ceb0cfc48c88290cea27a442189f50a8e1d1c43f86ad0fda262e33e8cd89087280433a89e90a2a1184231845d0cf21fb42ea87030aae1ab435d89fd0e8a210a33ac51508be11744c5867513e9262e19f89191052151c4c5899313f9262e28a898a932703fc231845d1b261ab43f6867d0e05262e2b387e919b5248664b877d1241210e6548ad29053262c50088290bfe27d438d85fd00da0cfc1a08337123223544b889a30ec60e145ae899317f62d1473e872b060a210c11087bf13ae26ac00781d90b7a28f460749ab8cd61184231845f0a2a39e432689ed045a04741944993867e24644d1834111aa262c500833712e220a438d871500da1fcc3f8800f13fa264c4f68419167227a24c9c46108be140c26e498b90521c54230846300da25e63f087ba92bb2a9c6c9482980da19ac414492186aa262a46ec9fd0fb63bf2414c45f08c6191a35ac6b5197d0d363c387851c9a0d32072c06d01ca314a37fc3d70a5a27e2175c011001203f20a3c7231b09003e0078921067e2572007c9ab001e33f40a3401785d60b8c04d400f905223744d5814705d225e450d821f146e2b64007801713e2270c3f3895d06a2264c3bb82f91542281c55b874713be19f43cd85770ac61e646b686ad17061904424841917e6284459983ef0096100c13386ff1ac128de53f823f16c62ac24bcc00f028e2ad43bb8351132523764bc833712b920a646e834112b9005e4ae84f71052281c1a0833711ba26ac4bc8b49083228dc049806b002e07146cf401780d615240a38f25002e03e41ec8dd10c3629ac2094b4989ee2d240d28a369693090c26d811d170e2b041948e89002d2cfe2ff866d0dc2315c3238b8305723b62414c4a7066e30cc4d5882912f12cee2af83f702492cce4ef8671142228dc6994b01822a29c256cc06d12b928865ac82a893730c1472c493f89b604c23cec6c70aea1e72431c24d065510de21b83cb10c611f2011c6730fce1e6438a861d0c3e1e7c21489b9004615d475a48ff8ce61f9c5db48f98eee39ba3dfc68b16ad186e0ea8ece828f051c4ae43a986e23b020a3c93f028e28820d2c4f300d6209a0a3cb01066e25e40d283a9022a051c30d88f91436078c3df88ba91f3003c1218763135604c479089928f7f01ac71c43a9834a0cdc1d489788c3704741d4c33f1242221c1c289aa834b2c0419b89790c3606944d58005028d06964d5800f0fce0cdc4bc8b010c36003c49f83a90d860cdc4bc83850ec6003c3cc8a410ede264c55d87d106021efc68e81a48753003c361833f12420e143b18b5d001e1e7c520899306020d4c73e88f9075223fc00b8575140e14b402c461b96020cdc4bc800f127e277c59987d913561b0c30d8a110f32290438a899315b23c5230dc00f18d2186a599c33712f21d8c580800f127e1b0c19f87e7124226ac1c28b4513f60c0430d4aeb8e720cb256ec66d07de382256cc22d15670c043df4a91839a0eaa544c3d70e8e01ac5448cc1043208840498a15093203c42694a21801e1b0c6b98a2089771d1c1eb8d0b0976135250fc0ff0e811bce08c86f291c31f743de4657841630c225fc3f7151d10ae39d863e828b147c32b400f92ba287c0368ad90e8a26ac56e893f001e10943c3857f09360cdc1a0833f12f2237449084bf1436083c33986bf0856051225fc8710832024c66089ab0e8a05141f18a29097e26ac5108a831576350c4cb87b2801f003c58048ad877a0c92263c7451b16392a007cadd143e2b640078147867e2482007c93f028e0ef40078e4d064a286a007c147077a26ac49f8785001e0cdc4bc88af098a286c5e48ac6898b136c1218871093a1c3a192c20f1521003e0a3893f15660c9400744bf9422277c51b8b06864b1e143a2806d064a12fc2628419012628443068cc1164e277c51b8a290e821d8c5838a20864b0ef450d820f1539003e20c800f0d9a385450d400f94221e144d5874500da1ecc1aa87d91506264c3be82f9001e2c1c4ef8e15098d051e49f89ab064a051a263c1b31435130636681b2864b2bac55984c1098e2b2c19284b9147a04644708148864b131c0e1859311fe362c3a288ad138627c41b6838506fa282c5108993013a)) (q (ReplayFast.packedGroup 6 0xf4c4a9820712b2292c31c851107c21e244a5876f0e5a1ce4175434d823a0d0c46342eb92a61be4024836d06e225245ae832d056a108c090895a807f1e1c3c287350e860bac1d482070e6a1d0c3698b8b0c7e18e41e98447089e0f842328341007e0d341b98db506c223021b9c0d50f061e1c3c2878911ae275c0ea87a100dd0d3619b83610a9900fe2328789069a3c3401f434d87521d0c39a8b8b0da618fc223844f067e0d0419b83d312da272c1f08639040e292c3b7872d0e720d3462e86411d820db415a8b5d065a236c0908422807f0ea43a1873517161b4c31f8447089e0cfc1a0833707a625b44e584650c72198c1de820714961d2c3c4876f17fe259c4b58975125a190476086e506e60c4467984b3041a080c01f8892869b0ef43c187870f0a1e2439687370e72235c48e89d7011e0234145834d065e339441d8b0a869b1ce439a8115076a0d340fd49d78e5a1ce4505832b065a046408a809b048a0ed24e5c2070a2238f448e88d712e925b64b788d3122e235e3fa886d8e5a1ce425e454d91d603ac4ba406f8e721cd44368119023a04542a683b50bee14c40a8834d00de07ec047828a90db1cb439b8739065a0cbc0a5838319ca20ec2a685310bed194e76e865310751e8e04a8ba888cb0d7c1d4c84f0e6a081c52587870f0a1e243b7872d0e8630d44d386d30c7e2db432083e113420ea42888ec106da0ad45ae89a90106108a1d4c983075225a21a6c049048d0bae009801500160ed44b642078f0e1e1439a87431c9a25b41a687430f0a1e1c726873710da163c26a8ee70f46119452587890e5a1ce4103836106be235c4a582250fc607ac17585210276256c19785a70fde2522436c7850f0e11941038c368f471e1c3c287370066002c2c784d488cb11943d1868b12a6119443687a388ca1e143c38e4d14961cdc39a87431b2618f459b86d30f46391400983b710ae275c66084c7009e34b2232c7850f0e393439a84650f4a364a07ec17301f911963c287871c9a1cd43a1846512db1e9431f44658a8e1e14110821904ae25b409589cb0b1e32e42328bae92db292c3c2896d0b0a013c702496d8f0a1e1c7268a4b0f121cb439b87390e8613544b6894b114e1b943f080c1065e1fcc4a4496d83e2198c1a082070a8e1e143c38e4d0e6a25b44dd82210432095c232c2070a8e11940b987850f0e393452587890e5a1cdc39c87430f4e13544e580fd11961f840608afb065e23224e5c7850f0e393452587370e863b9c26a852b0a4203c4714888892db292c3c387850e861b4c3d18c070dca3b9c3f0852b0a4236bc72b446586c2119419f88e688cb1d0c3c287871c9a1cdc23284d50e6a272c4b686d3165a26ec019887b01e20d0446049cb8e861e143c38e4d0e6e119426a80f70e6a272c31f86d30682301a4e5c0f301f603dc10c834111a1081e3c287871c9a1e2439b87350e860cfc4878c8d05f21b4c2c789bb09aa07f410348d78e86161446b852b1dcd235e3c287871c9a1cdc39a87430b0a135459882eb0da626ec019835f044921b63c287871c9a1cdc3a1886d09a613542c78013002a002c42b868b0a5a3172436c7350f0a1e1c72689cb02e6275c4dd803311ae03f44ef812b043221b41fe833f122d235e07888d71385277e39a87850f0e39344e5817313ae26ec01980fd10ae04ac1fe868b10d9275e3c287871c9a1cdc3a186d30f46004c00a800b1dce135442b852d01f9272e3a187850f0e393439b846509aa235c47a80f713870d0446948d787fa1a2c68c886d99e21e143c38e4d10da012439b852d0f4e2732436c7870f0a1cd43a18d930c7a1b4c36a85d1802a39422a9c4850825152e2a588d68aa315442a987408b6b03940dc81b10ba226ac410880910da16d429e8c870a7e0d2c07480dd1bf526ae37382d50e11268e3f485671b19264e2928c5a9317155c7364979890a076c007497183b2052a4aac5430a96133249bc1d9029d248624c8d1492330ff407f80a091bb0fdc4e545f18bea02dc2f848d58d7e1c0a44ec74b0f75039607289548ebb14bc0ec85fa821b1d7408647b98ea61ee2011c6bb00451ec63a987b0856b1d4c583410f8eba043a0c8c77d0569058e3be8190807f00fc0b148998a5a2a22263c529098d21fe3ac8e78908719bc77947558eaa3afa414c6bf1e1d1fee3a98eea897f149c25f47f583aa2b3a3f9c75719c51fbe3ab8a7888bf14a422f4791811e2aa22e6c52d1ba114c62e6853083bb17340ee459b8b9a166a2cbc5cd0b2d16562e685948a67173429945f98b9a1fea245c5cd0915121e2e684868b8f17342e345c58b9a17122ccc5cd0b31003e2fc800e8be717cc00745f78bee003a2fac5f5001d17c62f8800e8bf717ec00741d783ae003a0edc1db001d071e0e3800e8393072400745b78b6e003a2bec57d001d17b62f6800e8af715ec00741d983b2003a28ec51d001d1496292800e8a47148c007452f8a5e003a2f5c5eb001d17962f2800e8bcf179c00744838906003a2f7c5ef001d1216242800e8bc7178c00745df8bbe003a2dec5bd001d16e62dc800e8b7716ec00745838b06003a2c4c589001d11fe23f800e8b0f161c007458d8b1a003a2eec5dd001d14ae295800e8b0b161400747078fde003a378c7f3001d074e0e9800e8d4b1fd400745298a52003a231c6cd01410396072833f1231) (ReplayFast.packedGroup 6 0xc561738a7e8143253c445803d12c60ffc18a89590142257c3b8895106ee0de428187e31a0e313c2ad856b1ad6108435d86730f110c563b8895106ee0de42d385030fc61d442478567062e382c62c85031e0202944f540a18c2e0ffc01e8963094e1c7c07f83fd062a02842ab8d2e8e3f136404983390676293a18ac03d12c60c5419c890a862b196c1fe80ff07ae1d1c59b8219114e12746ed8e2a807b140c3f18751062a0cec52c895106ee0de41b885a7007a11ec2ec81b91d720d541b088ec862b254419d8339066e1d4418a85a70a0632ec27183ed0cfa19cc527443984421efa052c0a50bad043e07f8638807b169c01e84d907621c7c4f5810f179e2c143718d6b184a10e42ea856d03791c7e2d3803d09b20ec44238a1a862f1c7c18b84de8c8b169c38d84dd0e2a19146834a5992a2169c28187e3182e19ac18c8160949f2564463890b12a633044af4a4786aa252a517c0d51649254619b894d0fc625444b18355145d2916035852d02a128be67c894a92a31d444a84a2b9bb623ea052c0a50ba9286e0de8d5088431f8c2d384208c6318c45fa48698c6221a2508c3bd0786283c29585871b0d281e3f58be0815b090c49f40a9815a02a420a44c580d6279a179c68b1589005e26d824310e20ea42a384c50b92069c24e82c3002e1bd417949f58ed2282c6088a2e857f0afc127466987de17fc1e186471a3619a200fc43d023a1e444fb40038a2219e41e1861d1bfa188c677871b0c06007c06e84af000615842b9853e81d3187407480dd102d047e08a80ef1a42047c04d44bd93ea12f2500c0f501de21da4fec0eb096d27e63a285850f6527d6181830510ed27c637285cf1a9e307c32648bb8ece045445d49ef8fce1b0c38249ed8d8619fc16d87ed17c127a62fa8449001d277e2c487b28f63141c3f185a70f61055e0ab81591039275e0d485f490071da440148658392076c04d45798af2194c43249cb8ec216ec3e843a989b60ea2379c08d0de525b608e81d9029e27cc0338a0b163525762a785c6926f126c2bd89cc91bb1ddc4cd48d78abe126446e480f90920d3202bc80f00ad1e96526824c8d131b7c1864207891e13ec258403f96e2364a006c03f040e1a240068219109d1a26103803f0442213a006c7850f0e081c61a8423001a213c10387a50e861e143c38c350d12253435ac33707c225a2006c2070f0a1e1c5258c3508461dbc3968739129a0cdc1a08969119a0454006832c81cb039435a462181ca1882449c0e5167d008e0728022908f0394732482181ca323a16bc0e505ad1e06072878083ff03940ff44ad81ca12b235cc0e50d7120760728a46903303946a2481781ca29721bdc0e506f506f607281bc8e230394388480981ca32ba24bc0e5092d201e0728d048fff039452747a781ca29623c4c0e518c91b660728cb48d07039453a441f81ca107a329c0e50ffd18c607288068a9b0394423453f81ca2ee2259c0e510411196072881c88b7039440c43d381ca205a1a6c0e517050936072880884630394118417d81ca05f2103c7850f0e00fc1a6825106be17441b087a70f42081c3d28a4b0f121dbc3968739067e252c4ac88e9096611841e983391292334c3f0846503d609341128381057e00bc58d83ab08b6256c0ec846d09fa15a468444b3869a1e1c128833f0f061cdc39c89530d060ce468c8949118e1534045853f12b60fbc259454d92a60d84474820712b200fc1af83730f4e1e9452587830f0e1e1439687370e721cd4347808d0a9a38e408e8653102625722a6c0e5011a023c288888b129e1d2c2e8883b0df61b644ad87e107ea18c40f58225005e3994241845a8a7f2c6c1c1883a8967022c103895912a614443c4894b14961d2c01f87a70f421e943c187870ede1cb439b87390f2a12cc126846588ca3b02126c1eb049912ce04a838110763b8470c446586da0dc41958948869b081c01f81fd0f120d841a6890b121e2474473840585f22e7a1b9c007002208921a6c34d0f4a1cd43a1837307a60fe21b9ca4b0e9600fc110821908460d7c21a82070f121dbc396874306e6252c4ac892b12a614443f0867d08ca25241b884050df2151a232c7e112a60f8437c82b506da020c4ad44059922222c4a782fb06e21fbc3f981630df20d2429f8d6b1d5e0b74330437386c200fc0fe82070f120dcc78683370a9a0c421b9c03f044208641b9842287c3078c1218b871c710dce52587830f0a1dbc396873906e60db41c086fb1d820ea612188a086e72494041832d0dca041408a8a690682234c42f88da869b1e9401f8a4b0f0e1e143c4876f0e5a1ce439a8743002600545fe8c8d186e2a9c31b854704ae1f847608afb06da0cac72e42eb8cfa245a037ca0b065901463f08704807f292c3f08207007e1e1c3c28c370e861cd463e863f07a618e41f083a914960bac2a3890b00a2014e19c894880a31e244a5874b12a625643318c91121614441de876f0e5a1cdc037895b00a20d341b9847908ca10140258053118e149449b446587da2f5427a837519890dce3968737080610241f6805309e2149446340519922325423a8403081201445ea406f92a625643a58511077a2a1c64980e501aa254c33187870f0a30dc227844712b2222c4a787830f12399407186a5118e07641af806e85d700fc3c38785186e1d0c39a8c7d0c7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc193862513b614c450286f115ba014450746258a561d1c1b584b50c7e182c25c87350c1a09e41fd87d68c17150c2e2436b8e8e0dac3ad44bd820a1d3474189e507de3c5438d84e08663010c1d08b1b074e06943ec86ad0f5618ac31281d10232050409d8267045a08fc1938997066214ac13c84bd0e6e1dbc3c5878d13921e6466344bd8e821f5c24d85c4866328344ed8a0515ba1e620e8cb1b09ee1f641c9832904f208b42958a0f141a276c502877100a31ee47604043834a1cf439587330e720c14180830303a20144133826f146e08b411f8321063a0eac0a781490fb219b4021868b0c7e1ab44cb87ab06621c9c3cc87771b42263a198c7ab0d5a13dc3ec83310a4a1bc406a838d162a079c5008906871b28b44f282b5142d0cc63d580d509ee1f6413c87d70b4233ac4f287c908ea37e44824043834a1a9c18083030662010c0d2809104f20d7c1b0860b097a06946ee831f871a2402021c1a506020c0c19888910fb20c14021872706be0244305852d063e2822393ca0d01f22452353c52f0121010e3a4804301f228ac50740438086261a198c7d9034a1bc43f88091000a14b4113898f0e9223ec5de8a0c844f035467587c9142e258c615890480a307441818301060a1ce4399872b0e7a069451e8331038a0e0c08c825b1b3e0524028866d0c7a089a336c0351451089e17486a7044e03e433688a68d4f03d4576866d90ba385443c422781aa13dc1738a3d05d20b4c0808035044e257c495895911d219b43ce87f112c5089e1738a3d05d20b4c1138a090cda1bc43f889a3144919b6335866c844f3854332893b044e19b652f87d10f9e024c2de86df0fda397c29842278de21fc4357894480a328f40e281d10232052406a8d9f0e660cc412d82e90e561cf40d28227003203e407a80350c7a182c3a980508c1725943868a2680a31ccc198822d034a014425ecddd12bd01463998331045a0ba4169831f14122404180899512821df445889c7034a1b9417a831104060e344f0866d00a21b14359829302ae295a1c6c0050a5e30ac509431f905a0692113c7330662096c11682ef06060c14395873d034a28a445384bd0c7a01b43728dd510f1074639981d104b20cc20e8c065141628dc1d583050606017c1808987084610b42178a290e561cf40e888770de21fc448a8777156a3c7c74f887b0c7e0d7436e41d1860a01ac181805f10ae069433687d900ca282c045873f0e660744444811d065213d411685a102c1074633687d9060a0c0c453806d03870fbc28389f0834b069426d8243115e070c1338659146e017c032868f14161cf4395873f060a0c0c4438879085e215c2168423020a046408e81390282395c244809b1c22141c4d7889f097a172c1e1848f095e2e1447641c3915e070c032826311361a3a0e1c60b03aa023c4138663117607f412184db063e249476e836d070a1c9c10b85e1044e1b7c37d869f0d4e0e340e181d08cab257c57e899483a307444138663117602b41b480f702a214ac3f68a890caa36e446e8b428cab1ef4516453595fa266a0e1c92509b61d1432a81c30a690e3605681a5126607441c688a50f7b1ef45aa877d1b4d0e36513899514ba0e32393c243063e3b74492838503a2136c197811506da182c0ea808f104e198c45d81fd115e02b40d28aa7107600cc017821d138a054423687270dbe1bec21384870a5624cc381892f144e0e344ca492f83a2229435f87bd0efa24ba499ca5d0fc222964f38a0f1862251a393c1d502a222ec12184db034a24cc3b285fd0e4e050c45286db090e14ac2f785e70f66284252ec7e1144d28460e888270cc622ec056812b13b228944ca88f9128127664ec8a2d1d0628344b189990efa123c17c8720914b1cec393844909061354298483b885e0eec37d8764863f182c0ea808d0e7e0c14181831f023a221c0a48385006636f4216883a863f0c0c182873d0c160754047824309b61d944528385063e1bec0a48033085d229626d873d04861d941828303154e182c0ea808f117622bc0d28887168a3cb451f88a502a200cc21784230df6121c37848a5827617bc29884870892267a305c8270cc622ec0fe88af015a090c26d81a50d1e282c39e872b0e7e0c141818887154e046408e809b0eca26bc3058a5d0fb222943ec8aa705ea07f4535815114ea087453c827906d214ac5448a11126a262473a89e494232a1c5088e1f14592a2651289951cea2502543cdb912c625144148a0c94f31a9425c899f0a6129d643c842d084608a443b8db906be331a535c1fd01aa00cc18888a6914b047408288270cc622ec0d281d9039a04dc56584d311492976443811d020a209c33188bb115e06941d58a9103b204dc56584d30fda22960e88dc7114a2abc48348a59d22297445288fb13b6211c5024a5d970a256c47e89dd16f2284a25dc267146e019442c443f8d1612ea1b5c74704420f8c1b5443b887e10ec2014a5983ae071c04d40178e62005c11d83ef1785286e04988ba92a312741dc48ed8aae17ca426c29106c91efe0eb8485001d1ede24285fa8e3f178411e845c8d2f14ac2c28a628ab714bc62a4317862e0fcc683884d0ef2153218bc7b70e42191418b4421866e00f21bbc8cb06a6230218bc69707e60286425834c807b00f44a8837112c6252c4a680a112a6396c2b7835311d1) (ReplayFast.packedGroup 6 0x52406a814f09ee12ec11d8213143222f44e989651402241c002841918d2149433589e7141e266c23a87ed19d615a417c8a2d06be17542ed85b5128d0a0e17e878082cb09640288227034a010c10984bb066205240a784f7050613142958165073a09bc331836d0eb208b426483a7141d132611383310506131412c8051034a010c10984bb0292053c27b852b02ca0e741378663141602741be836d0eb2035411d822d074e279c500899b120e0fbc247875907d221fc370864d0a8232940ca86e719c10e9e3728ec10e2a19220b2c22d07560cb412d83a702ca278415a8a2682cb2e740b243a78e461cbc1d342598976089c028806504b22162262c06b0a5e053a198c4bb047e014419844bb80a212ec25eca3d073a2c7a198c11906462d1404d431586c21f22147ce2310ed0a0e113821300a2069414784bb075608b411d8a0b064601946eb8283029d0a3e1138213034a28f41ce8119155a0ca411682591b3e0524141c25d0a5a0a3a12ec66b0fda057c5008a0f06622592113c315146d070e0e183aa842701440218e7d070a2d120e1cd9f147901460d2804300a20a0c11f8a7f04ba024c155823b0386084c1138a1884bb047427289f4844f03541c986f10fe21f1c08a8a17111233ac07c8a048427070c0288283047e0aac06a8a7f0476010c12e84c5022a084c42b89e701f21bc43f889db19d62792109c051050608fc155804314fe070c12e84c50272046451e826f0cc6026c1938115034a1364049823b045a1f6412584bd0de21fc42818213094e016407b872710f22ae443d421381aa089c43c89150426227a113c0f5044e132225ec4d9012621dc07c84bc898b0e4c262814e84bb070c0d2874d00a20a0c11f82ab14fe08ec116804307fe19c428383e9020a0e4c0a78dc300ca097443b8a0b13f603c45078bd30cd2289a1f4c50707de19c43a68cec838706943a68051050608fc155822d0c56070c0828119027228f4137866307d20fbc2838cec87d30a0c11f81c300a20aac19381150c5608ec11681a50e6603e41f4473389b2024c42b824b1bda21e21f4c051050608fc15581c30272046451e826f0cc629fc04d8327022a069431584d901261ed411d822d07d2276c44f824b097b00d439943e9822a04143a680d5025613f46768b11170a2c942d086a50aae17cc2428857097a03d41f441c38f6a06940288283047e0aac53f823b045a010c0a78dc300d6019412e8a0b13f6070c42b80f117a605920e1c62b034a1d343ec8671038518ae3da862b00a20a0c11f82ab14fe08ec1168043034a1ae40a78d9f022a04741938a3d0136024c4ee88890ba6092c07c80350cc61cce20982c509091ae6035806513ea2772315c7b5034a0144141823f055629fc11d822d00860ffc315814f1b86019412e8a0b13ea27ec444872f0e4603c45e6807a8c57069433883ff0e9a0144141823f0556035411d822d0fb204ac08a8119023a04e451e88890f8609bc07c803511fa2814288809103ce1b9425e86490f521eac2fe863e855729fc30d8ad502950a0e0288043034a04ac1d182691dba28dc133804b00d6017c0328e7d141627ec194872f022a046409c809b0c560aac444828303f6264413e88f912790aae18981a500861f6476e83a304d2198c133806b00be019473e8a0b13f61cbc1948105022a28dc09c8119013604ac028804b0c560aac44686b910ae0a0c0fd898904fa39d449a46b98fb2070c0d242ab855622341288a1913a6279c43b83ef0a0e078414181fb133609f43bb894719da1e6c2718235148214e441b86b88c5718ac50c89e7145a141c6b386a48c571c8c0828731071a3a0c4ee895b06c21a9425c87ab11e2024428a84d110e628141de856913f90e363ec838d13ca1a94312c5030b4e305a1c6c507071a1ec435245b3943231c44c843e99c6230ea1d3ceb717a50a3e07c8167811605740b3407b851e2862028c1a515961f6402183a707422c6c028806b0a5a14bc2e9840f0d16099c331822d04760b1473e83930fe228fc08a807b09920fa450986af142d01ee1a9835d00f62a2444f86af12290fa61f484c9941223ec55c8a0c87d30fa448286af12010fa62b48c2b12be30844b142c58fb209e41b082c5193e286450783319856241a162c15f051f3774509415f8b4e0582028c04307422c6c0d2874d09ee1f6402884a70a621bc4352808513ce27944ee866b0ee239b44f8857518762c541ae815e810b2c6c0d2874d071a021458a8c1d0aea0a3c3618e12851f0ad40d240859d8e28644e98ea307de39dc6b6854d17ca219c2d94051874e0694028808502820244137408580a2010c1d08b1b034a0cc4042853103a31a940e8408580860e4c1d08aad16360694295808501f2059e07884c8810b14ac1d08329045a010c19687310e460e4c5568ab116360e9c0d28acb09ee05246eb804b00be132404284b909aa08dc1de8ba102cb27846ee89e6810b026c0b2811f06d2021426a83e9058a109c1474085823e026c0b38085084e2882198c3a100860cc40d244c99112215c3d8887682cf047c06981670b3501461d083a700860694028826f00ca05044fd851706631eac0e8405180860e8458d8acb034a0cc4028832d06520744439825d0d4a0524264853080a30cc402183a116360e9c56584f70fb2069408a8119028204ec1338abd045a)) (q (ReplayFast.packedGroup 6 0x10c298868b081e08a41528a3e8153010c10c8217159600fc1478a3d04da059c0d281fd012214bc03d836d070a0df437387ed0b662c74042c70d12c901ee1948b5d075604143b1827908162e140548964805f2b2c01f828f147a09b40b384a7034a010c0fe807b010a0884019821d02ca04140178a0b0d4e0eac298813b06c202a418f8b850e4d04ee3ec82790ec604c44d18a891c2a2512054c7f106aa0d8448380eb0a6900be110802f081e0242042c03f051e28f421680850fb216d43f08876810b222456584f7007e0a3c51e826d02ce06943a68043010a041409d8be507de215c345855b045221e4357835f122902160d2832906da0e141be887718e2261a03dc8a7034a010c0fe80a8807f010c0fe81a5047600fc08a808500f6229c054c221043a257c5ba892a810b010c11f803f034a0474049823b022a2a9c0828257045a105c155803311120fa442b407b8086094c11f8a7f007e0c8c1d5811d0232026c11d8115064e0c840b3808501521bc4352807a8153129c0218253047608fc04d81a514fe0eac11680a900f61ea43d08a23044208dc16240a98086094c11f8a7f07561f6411d81a50fe202a42e2816b02e20da410e807f122905c61a889d51a3a28ca054c4310f1a10b41fd87d7043a29ec1448368810b059c253804304a600fc08e832304760454553823f0232026c0d28093027629fc1d583270642095c1a9836100f61bc429884150152120404284310f1a0fec3eb8b950c16061a042c1710b2a061a03dc4f707561f6402182790a5e17bc0428857005f00bc4e2403f82ca035401f825906da08b40d2807b06fa0e1402181fd0a6909661be838506da06944b28467129507463d985890afa004a03dc74d00f500fe0b281d1072600fa0e8c0430066035411d81fd060a0c044538afd130d00fe0b2823f14fe053c27b8167007e2c6c11d822d094e06940e8825904ba23f212cc0d5062a21bc3e141eb920e351c48241d18086094c11f8a7f07561f64019823b098a1a94042885701de23d201fc32d0e5e010c0b2823f14fe094c1d587d9029e13dc01980d504ae059c01f84c50d4a02144f28b6713cd00fe2b4827906be1eac01f8a9e82cf096c5528a7f03d6059c12c889f060a04540b2814f07260cc40e883288663283c0d2836d06fa0cc20e8c04304a608b41c981a516360eac502825d098a074212cc25b02ce2a9453f8043034a0884019802f02ca0aac08c811d147a026c13689c506462d142f784c90a61059e0f58aa514fe010c0d2841904b20ee45538167044200cc017821d02ca0e9c0828119147a026c13689c5045a0c8c1938b4507a2121c2128427089217141fd87d70e4a26121e8c3d10817256c3938a1287a30fa41d1c93513c2279c1c6cacd071907ae02181eb097a2ba2147c383163d059e1e8852b077209640d28419008610bc444816705de094c321886d07462aec1474167834a0ee412c83d10a562a9402181fd04da08b4205808d0232059406a88a702ce2a1473e440b84b2069420c8889085a10bc42b85c507d204140b28167070a1d8c1c983fb17d10f461dc8259034a10645528a7f0426367c0828a3d15d209b442b8889045a0fa21dcc1a50832024c12c8aa514fe14b458b8d9f142a28f4574425b834a010c331826104ae096c002868b01261324315852d0a920f44209846d0426041420583b90fda12d42cd88890c4a21da2cdc7ed008607f40d282170b360db41be85eb0dce1afc4a387498e9a1b943de46e7944e119c4ca45eb9626040c513459b968a2d7413c87ad0c9d12d6505848b084611243278b5c8817069400280930a5a104c2a481d9090a11fc50581c30bd6193c5ae832b085e10b4395843287730e143b1832916ba0cac08c842f085a108c1dc872b0b6a10cc26987f101ee166a1e8c5490a5a1a2c002804304ae09841de8aa71452102c1e881ed042e12d437383851dfd1b9e2a48005034a010c0fe87ed0dce075453f886d14162ac416886df059210c40d08a9d144e284c4ca87338efa341a373c52d034a010c0fe8a4501aa03dc04387f51416070c13c83550dcd1c9e70a893c8dcf2a7478d8afd12bd12d60d281d9074e367c25a80f70bf617cc04386f10b961fd42188a0b01360b24168462b84b61a2c3158a088c93172c2f9462b808607f40d28b131bbe1afc6618a0c8993024c01b8033043a1324272c52d0b9a0e9c30d84130892122a264ca0912b2385449d425b8086095c0d2825b099212ec02181a509ca227a264c1a5060a0454194839306da0df4507833188ce263a12dc1a50116010c12b826102ba0964264833104b610b443b83850ec602441948131043e04644c3885d0b6a1f643f88e75122916d63b1838517f60eac2e281d88663132412c81a50116057419880430b6a139444445b5834a010c12b85071369139610c80908993069402184bb844202421d3c1d90a560542198c04313b6096412d88570442089a12dc0430432089a12cc11501e20592113c0910349084e5588b2282cb2ac453f814880a3010c12a806514160ca2021c4bb045a010c0d2874d0992014458d836d00f719ac1d34051899206943a68165044e0cc412c814901aa053c27b84bb047608b402882130086139433586e5140a0e9c1b683ab065a256c12d872300f6294c32444e581e203e444444c9834a0594113833104b2) (ReplayFast.packedGroup 6 0x337a109c60f060e1d020f7c0ff0dba18fa0f6c72b1a4d07ae356862d0c4e1a2438141df96aa2ad20e8c3371255071e0068170838729fc0d5cc2d08790206247852f011e019c0408cd502a105060a0892a816b090c27980b4834b0c0c71641a3924a3bc41954141828224c20cec22d0d26090a0c3c6470c960ae411a409789b6151c12189b9012e1bd46dd41378e8a1a5c29585850e0e0d9407b8ae1026e073c39f8b9502a23bdc73e418589e61c7a0c1c60f05e5050619f834102822422020c593008105c63a18a1e82db15fc3c3849b12ad059e2bf8b2e82cb0b4c5cc4147891e13e42d3869a82830014462413d823a14840ae87690932022c69d84ef1b7a2c6c76e801f059606ac616413b8a5625c209bc1cf0a56161c2fa407580ea01cc17d8282823f106c28f809281a725cc6f384d0806f00dc70b40b7865e380c53940b58706282c51e8bd0816715442aa40178032136473e80650a2a2acc1338763117612a445582bd0f16005c32f40af8a5a0f646ba805881571b4c3668012810b38e41fa4081813630b40eb8553029e0fb470e407b8e7e1cc44fd40518a9a3622021c15902aa1a0a01cc06503ae053a00cc0510ed204745608005129a006401c88b301ea03e447789a700f626840408525010a00140214085800a014400c8769023a2b0401c88b301ea23bc07c89a7010214942b484f700f62684045808509ea1684054c7ed0e010216002852500320354477856909ee0a6a040c00500a21da408e8ac1007222cc03d89a1003203e44d380f511de017c06a814f01023a240ce823f0486026c04581d716fa142c2b4829a8103047458d88870e7e022c5be407b803200d4019805f023a001421e852700f626b46d4868b0412113405a841b1a26112c24581c680f7017c21e8019006a20d42938005129a00cc036811d0bfe01ec58d83290e7e08b45be83ed03bd01ee02f8e89089a0674116823f04de026c33180b71b62104a01cc051000a25340368769023a0c145c384a1010608b4121803900d610f4293801f13ee113454787cb016e0fb41cc868b04de106c31a862880730014028894d003203c44d380ef11de2e1c121822d0ed2128418280d500da04744d0808b16fa13d427b85250b4215a43358ceb13622de44d68743001a1d042fe864b151610043f685d480331da408e8ac1000a00644598305170e020c6ce823f0486149c045807a803300144a688970ed2047400c805f0292053427b85250a4e14844d089a70072023c04a823f13ee344c17a82c104ce09b40fe82210cc626b41e184ab062233cc2564039800a047402f814d0a42269c29389a10a4a253466588ef0072010e3b38b208073001408e8ccb11de010c180873f00be053429089a7129a03ac293852502921da404584f5033e220404d80ab010200e4194408180be0c7405784bb04cd010e002811d00be053429089a7129a03ac2938525029201b43b48edd163627dc2268791015629c401cc043044200e41de8a8a8087260c17c89ad062207f410780391262010c1f2407b9b3a149408e84a1023e034c69f81a30a9e2574538816c80a300144d44043884e11440408a20807f2a0450b402f9b5202e46e0402985c61baa002c1a500860014035802904323b8c0d2800500d60144082811d0272010c12f813d00ca282c1d5802903de085c10c8255051e026c6a1826301661cc40a08723038200bc0f682d10dbe07f401f86b91826284a01fc4fd0b9e0fbc1d1402f940a2824507838d127500a6021800504be01440328a0b0272050408e8115020a0954147809b005201ac0d2874d154e222421788570ce20fbc28385cf0dbe2f94168889f05460a340a38130800b010c0d2803f051e00bc002811d0ed23b745c3808b02ca084c1948ac10e7e13d40198525070a10b42e3402f807e0a3c51e8167008600bc1098105022a02a4286807b010a0354019842d1112123c5c28ba710ee24543f885b4810b01ec0b380a9005e084c08a804302a207340428221114e2224615887a810b00bc30d8151039a06bc15580430426045403d8aa702ce02a428681a5012600fc1478a3d04da0244209846d091610942138423043a02142da87f10fb2176c2b48567120902161c0850d0fda0b24168828d0bb60d542b481ea80f702a401781a5012600fc1478a3d02ce129c021800903da07bc10c813b00f60aac30d83811a860b44164842707d6122c209407b807e0a3c51e826d0086086410b8167015200bc10981150cc6129c0d281fd026e302403d835306da0e1437387ed0e92021209dc043043200fc1478a3d044e09b2054c03f051e28f41368043034a02a410c8091008600bc0ec8151042604540b384a70152302409d81d902a2070c50581850f6d04ee0b3803f051e28f4136804303b205441098115094e30241a9821901aa198c0d2874d03fa04ac35286f10caa17fc4ec40a9808600bc0ec81510066084c08a81a5012600fc1478a3d02ce07f4553842f111202a443c8c1310ae104c2428a0b07561bc453a40a982ce13f40218033022a041401f828f147a09b40d2874d0d162fbc42b402f807e0a3c51e826d034a010c054802f060a04544dc8ab102ca0ca41c9872f0e461cb4077837d030604ec2978091043e18bc14386ab06d21a940e8413b807e02a40178115051e2ac404d8007159628f41368167094e))) (q (q (ReplayFast.packedGroup 6 0x54c3f686730d7e06745898705065613cc169889a851f1f540a0415382a61a944664153918e23340a9874311be19cc3a2836106be23040a08db502ff1afc2154153919a0a3c6138c5d06c20d541af88c102820e943d9838d11be1b4c3668cb1081e11cc472815301aa36d4114823708f1054e465877d0fc2103c29b82f9118201b4467848309b216dc24f84650aaa0c8c0a9834b0752058c645817f194609dc434448391b611e4345848304522362241c48f14a62bc2240c0b507a111e646d88d31c72119c0f144738b722152233c06d160d103e27b84650bd229a420788d888cb16dc24f8e730aaa17d40e48168871b185c14783a50f6623341af814118ba309c1b088c108ca03546da8237071a1b6c34f86a11c2a090c26d8764871b233414783a50f663174613836111822b5c1c64465919a0d7c0a0820f0ce60a3c1d287b30d5a07921c6c0d51b6a08dc4e4838d099e236c398849d0a5229cc469822d173a090a1d2c8cd06be05041b088c1051e1cdc00688df0ce61afc10781e501aa36d46b783a48833120c2fd426385ba098a147c8cd0b1a161420c88c106be36d40a0828f0d5a1b3446f84538ce610ae10781e4851f163446088cd08320d7c0a085851b6a23642ab835511960be462e831103fa083c46f860d0c7218fc34583bd051e234a0b3c74502cd10662be858919610ace03688c6845f14a44e64183893212744a88e390dea060a10fc70b05661c0a0dfc68b043e174a0b0c465105606fa097c66f0dca11d423d84730fca0c8409781610f821eec11787150e2e1de440c86470a9a096468f412f8cde1b9423a847b08e6169c2d587a70c0a31240978842882f101c6878402881f126c4e6421b8436050200acb4108d61cfc24e849b08aa2a5a005c0150016004c1db440d8bc20eea205c21f02810fae574824e87d31fb4612870287cb181470d43d18b9224921d4c3a909b6090c2e4845286a319f4503431782820d444a542598b52374a00fc11d0e461cac1968393003e019c50541258b4e341c19087c10e321c5c18b84dc808f011c4348ca281a70bec1b88b0e8083146412c8c9d09ee1464284895b0a26256428d895304b216143fb895f0ce61d146a483bd08be04ac3d986ad01a601045bf855e81a71d1422f85850f661ab44ad87f712be19cc6a483bd16fe3bea020c7450b0a35245d9845f093213ac53781250b6e034c33684c714fa010212cc51b12a6144c4ac850912b614644a683d112ca1bc412c878b0f1a30dc2c18b5a87a3258c28989590a12256c24c851b12a613dc3ed83d112be39ec4e643d19b72258a1e7cdf7014a116a1dcc3e104861bf2084c75907de1b841578c4502110eb616d83a386a20502096c12d11d10d661ac8140873313e4257438d8b1e267a1c0c5ff07860f1c388437986820cdc460800511d50dae1af814086cb0d441af899886b70eb440783ce86631254390853d10fd04261f7887f09c612540848682864f1474533432391b2147446d43218b4a34da18fc559095d0aee15d8ebc856f0adc11a431d8efa0d2417e8156862b12442b084ae851f144425b417182962d2c0a64097802e1eb43d5828f135a25340b88337012d05c63a281710a5a314a0b8c3d708d627340f8842a812f0d944b48301129a1e8404b84990ed205c4045815d18a5025e4a689a106ca1eac3d087ad0e8a26a404b89b31492314c4d987630602213c5ae8b01144603e41b54097929a314c15a8097109d0ad628382b4851f005c4a68141041e1afc3398c53051e0b1606a81e4851f1eb40a086bf06ca083c7198337122225a4180828f0bf229245898924851f1afc2958314802f050400b828f0b260d844a689a1058a14a418e89ad0d7e3ca418a431d8b262fc4160846a862b0c7426742c5862a0d844a687450b263ca416287b3063e26b41eb86cd0da608ac61a431f86c21d142c9894d1e520c5416287b30d5a0d844a6859318a6372c18ec3bd07490c561b0894d0bf22afc1b0894d1e520d844a6833f1222164c6298dcb0a5a17345148e8d1cf90b464b78005122d0b2616e8b18858b1d1439b87850f0e103426a42c18682317477282bd8432060a15ccc271c5e231a155c6e50e65040e1b684b8814f1b941f8885310960aac0818705014e11cc259837910110aae35986c5025e34dc1a642a58d8a1c0a151ca05084225d200bc017051d0a6e16d8bb0851f0d844d3428d92ea0cdc4ac401786c2005a09bc949007b00f44ad4017929a1d142c983ff028201b400b8c5315fe03dc74b89a91c7213544cf84f70a561cec246873108ea19f471983370fda24444b48137136639f4690810509c20fbc0f182430eca26b436f88d4826f0ad43cb82431af5005e0a083bd06ce005c62980f30e8a0d9c1ff8aff0d2e26a419b828d0d6a25a47148c7b1365005e0a0828f1166314c1ff8aff1c7226a41de814105360cdc4b48a29051a183c10c81e3002e0d6c09b4017843238a400b89b2826f14ac09b8ae10e62378214dc23b157d0a3e1de83e3051b26b433c8ac6851310d461a42878482099a141c7690349098e23c870a821b168c086425d86e2119a0e8ca3d178d05060a081d11259096e1208bc684b3148c2dd89cb12f227fa12bc1b709ad039635d85ff1bbe1e7c3ba861d0ad61b4407242538d7619cc6bc8798846f126428e84d0845314a449b42278dbe) (ReplayFast.packedGroup 6 0x1b042b58b2a86bb0d740ca436192ca0cdc1b044f987b620d21efc74707ae0f7c078849d1a490616293855f0309060e0f18547048603fc26d8871166e060a27ac52f00d6367c040405197ca39dc763805089df161c0ca44e980321364297806b1436092a1b1ca5902a2052c0328ad486c30d8c494898112ca26cc002834111c909f61b08194848b091413e84a8873714041cd44e588e21c221b1c33f12c90b1e1b1819483a7074c0ca41eb877a31840f541f983f20b1a271c6a513f1135e30f861d042208143fe44cd88ea145420444bf8e9632420a2c499028905061748140830b13cc0358185097e2852264c7730d6214ea086c10d10390de63bf89c0832b0de447740818102026a028c19500a10de61bc88e884f31ed413c4379867e0de447344c78fc22bea260c5a1197512f61678a5889770e8c4c4429584360a5225cc01711c512de00c897687d70fac136449380220c14431445190fa223c44b800511090a0630a82810d550f661ec85290b0a133206ec49301ba12c21c0c3c9070106fe2288455099905060df8140896b3b6c0a042918522214204bc291012d0d961b2814083df0a440f7402980520502256ceab028112ae14887a2892b0a442e8437385220dca248c6750281120e420814088f718ec0a0427f84fe0502163c291058d11e67928140863f0c7c0a0447785223c72239cd7f028111961488d1c8857216c0a0441d92360502207cb030281101657b814087c72dac0a040c9819205021e7ca1d028101fe03f814084fb09f40a042e585ca0502171c2e30281021e148808685030a040a043a985221b721d2c6cf02810d8e1b1814085d30ba40a0422585220892178c29105e10a2e148828a85530aa40a043938dae05021b4c29106d10e3636a8140854f0a9c0a0421d843a050210bc2170281088e111814085db0bb40a0435d86ba05021abc35702810d7e29285f486470b3c1fd431f8c2a202a165caa102810a1600785f50892122211cc61504720a140fd42c1812a071453641758a4212646a48a6312e60ed209ec26704d201ac04841238d16226208dc55f097e0fdc03584f3030a046a072c5030a2a143427b806d066e0cfc09180bd003e25dc4ba896f17fe01ac07283f70abe13cc0c284bf02372c5c50a40e580da13dc28685150a060cfc0918337017a007c5ff896f00d625d44bb849901ca34d41ec80f9164e1c8c392874502a205340cd897b12fe29fc51e81750282087413382cd059613946dc84e90fae2602072c06d09ee143428a8503067e048c19b80bd003e25dc4ba896f17fe01ac3b5876d027a046c08b8a3d11e62ba4345897b1c2a02f400f896f00d628f4574868b12f625ac0a0835f01ca25fa09ec06b029e2a3453f81c511e60b9c11c8ae916061a2c0a08e1512f5007e00c891d123e245c24c811d116a007c69d813d18020e4a091c3370a32145446988cd146a232462e8769002e238c16088cb06a62b941be88c1024604845ae856f147a23446d48c2111bd0b0628c8337119228d43b4801711c61454469850d11b21dac27b82c1177a2302160c33711921da400b88e3119a3174044849906ba05040ba88df05822d020bac20f1bbd056e00c891f18d2243a05ec96900322442052c4910b4a1dec20e874b0fca1eec3748c9913c60f3c643831f064602942eb824d105e20940108175017a29344de815a864714543fc430f8082231a149cd391d75055e14986c502ae0d2a159c14f01820542155c7470e7634d437f429597be05020eec6ad0daa0774382428f86aa2642119c7ed137d077616d8140833b136c00b40a78bfe1b943ab8aef04660c841f880a710a6212c41f88210e061c1423d82e0802f067446683551196005c46c8361118e1014460419d919a33c41aa88cb02a61fb400b88d91c6e0acc43e88cf033a07746488c950dca0c841b5866b0fda0f94612829507d107760a987ed1c6e23640ce83551196231c43e88cf11ca21541af83610b4205044608ca7061e083410183e50ad2321c61c881c833b231c1aa88cb02a60674472838506be0f44147419d83ba1df40ce41dd8cfa19cc469848111bd067612181fd0fda0acc1d488df041e0504174826904ce13cc02588d307862e8200bccf10e8a067400b83b902a61fb4466819d118e005c46982b30cfa1454006835511961d140ee88e50efa1b9423c8ec11aca12641b686ad034a020c46883e3044226ec2fe873d197907760a98475001a21f446787f1157621541b0835f0dbe168446081410e06354423b85d513560f9436281b10aba1a0a00bc8cd001a0d5446584a702a612042608e0506be1fdc00b88db034623943f88abb070a0fec32183ab011e02540ee41a38fda0aaa0cec8cd06aa232c0a988df033a239419188d3071a1df450581a30fc60acc1218089124a236c39e85a70eca1b7c3dd438d8646234c46682ef00d20e3412184f304d90e36466819d0646234c1aa88cb11ca1df40a988df03471b943f182b31d821eec1b685a70346236c39f851f0b150c8e159819d11ca054c3f188cd06aa232c46f86790a2a32542538c9106d6054c23a887d119e0a4435f80171aca1c0c38588c10dc60b744238dab17aa12cc6a0853e833b237c46681530f061fc455d86df06be05040ce88d30cf21fb435f8e40833b233446388df06be050410787f10f062aec36f83850566)) (q (ReplayFast.packedGroup 6 0x1b6a3cec57d03b20d7a3cdc0eb04f91e5e3cd897b12be0cfc3cb479b866e257a3cbc3411246001446f47918b7207ea3c7c66b0dca27ba3c6c56f17b51e2e34d838f06591e261ca832a8f0b119419543fb8c76314a132c50709fa293a12fc6d503b2019419783ab147a0b9c132825f0b7a1b5c4cb83fb0a2e1e0e35a86dc8f030e1434d86da897f1fb4731446f961a12fc04c878908b61b14359854c839714942de8dea827f04fc0e589f680ef11bc03b47758b7a28f23b9c5bb0db90c1e1848307114d07ce2b886110d6a07cc1fa476d81fe15c408783a90c221ad418684c31c711dae0028767867e249a3b1c6db0756184c1784761985628323adc3850daa0eaa393c005124e1c6619f89628983130432a470d92c608ec4d886a9800a198e1a088e285e710fc179860d08d10afe0048d69057e37d227cc4f90309161e1a0896284b7096c53f456d8a3e046c38c44cb89963882261c5bb0d4e1b9a193c5bb0d4e0c9a254c69b0e4d11362b886da881b0194197428b851631d2197c389070e026a094c33b12fd017e003805f04ce00cc0a881490a4a04a2145c337186d08ee4bf833712c500e601c8d1283f71a6c1c286dc83ef2ffc029c053121507c62868503140906960a2870d11ad01de364856d00ee0f04222417f8ad209f209cc1f104a20c4c05e80f903ee25346f4823b0272103c22689a1065e204c28384670d3504e609c8587134104e60fb823b01f237a41898251017a13644a680f103e20ffc71c81390eb6136c492840d07ea07ec66886a90dd504e64a681f7047603e46f481f101aa1a6c1958ac1071e0e5409c898304d6198c47c89b1149606940bf89ac834b1d140d284a9098631341454587929a07dc0f882bd0b0e26923adc31304a202f42838466889b046409c8478881f08ec296806b081e099c08c8d9f089a0ca2129c9ad0786094a3acc527012519463f1874b192a19ec35f82db192202943c4429b858e26c2010c52b01ee13bc268401b8042006c14d42818502194418f474981ee39c231cc6ad0d86102c31c47338af62a6a396c5b901e91c9e1c786da8e3f03dc27784ce86c31a141c783608e3312640a288d7167606a438bcd390b8d1c4636f85a10dcd13c6278870d8352171a1ccc48f07311c1e0a186110dce0fd42dd8e388e03085c37fc21d116502ee24280ba8dfb123c4f584e08647165c3d940f58dce0c8c36e40ef81ea03bc45946fb8e461cac4fd86f1872a026a2ccc7e5108d05ce0b9884c8b2f05cc2cb436982e60da2080c173020116360b98598810f05cc043416b82e605aa0b4c17302d105be0b9816e832b16340ca40f581ea065207dc0fb0329072e0e58194839b07340ca45938b260652077c0ef032903ce07981948b2316440ca45f98f6a17e22e3c7b50b8d1bae3da86fa8b971ed42e543618fae0d82373c7cd06c11b763e883608db71f3c1b046d78fa60d822dec5bd06c11b5637883608c2318441b045c18b820d821c4c38906c10e1e1c38360872b0e541b04397872e0d822dfc5bf06c1170e2e183608c27184c1b0437f86fe0d821c2c38506c11b463e28360871f0e3c1b046cf8fe20d822b8c57106c11ae63c683608d6b1e2c1b046a78ec20d8234dc76306c11a163c7836082af1acc0ab408194b20202023cca1008d19de1818684825f1d4c09746698eb219a2315c62b0bf500563a3801486631d6419846098e622f0a0b8c00702e115463ac855087670ecc30442338cfe08ca1dcc1e30771094e3f38252812f129c04b46458ea619120afc7e502bd00b6002802c8857127421544cd8e9a3c1a02cc00d00b10a6e33e84cc815f19dc14d405d80ba02ba34bc74f0f2d015e00e80568d271dc4470468989b6263233ac74312f9143e2878b96842b1acc10a466f8f26294225fc7e1097d0f663a283d8852b1d1c14a42458436091232fc52f12d9195629787be88c71834231464b8e8a1a5a104c2210411020e3b480828c930cec4b4463b929a38cc19b80bc819b04a468880cc87bf0aac1ef41e38032078c26c8e3882e303c40b845b98b720d8231ac8d90c5b0d044ac435786ae0652310c1a9029d16ee2dd8360879b159c3f58be71ada140431080210799046e296811a8ab31ce45d6435386a60652052c559014918ae383864885ff09343418a4d04ee0bfc6404629893614ac2bd84d08c4f14bc03381d702a118963ef8804823f047c20a45058b4e141434d41f383e61aaa30dca17084225fa2d9c3011de916062c0819480b327e436986cd0b6500ae07c805902a21a3c015872b171117be4a985ef11a6185619b833f05a116de2db80c28c1f1d1c2c18b3c8c0b09241ea45ef82560d0418745eb92c63c844a5435f8b6e0d7a070c0e301c2256213ac27504ee207222fc45f13f117a652c852514d917462b984448b9f038c2a04043868e0d2413980428b930b4c6c745b58e561ce43d945b38b0a14ac3a284328b4b1c244f785a48b571dc429d45a588ea27922d1c9ed12a5166e19f891c8b2b253471f89b08b1701b465b45879c2a26b229dc6c30a7515ae73a890e8abb23e4487455187de33b20b8c11502e1153e24c851f16810a561eb8229052914fe04588128a7b15d45f542cf859e0fd2229c0eb08a5073e0e781948a6b03ac0f38c2b142d146e03282b31525142e48b8e29123d14262ab856f099e03de07b81948a03) (ReplayFast.packedGroup 6 0x136401b80931d1e25a434d813906b2260c17c80c9134214b4035819b0a92112c04d847900ba22ca064c9690f2e17fc28182510e9e26741ff847506620e6c1f78f151ab60f04048822d0096224c13589b903c21bfa01bc7ed09b223344a689a70e8a19cc5258571066e25a409c824303b626e44d0847501921d9436f86110e121c0c5d782d30d5a1ecc36889251bd200dc4cf40c9848615c439e85e1077602040d380c9013512f651d87fc87e318ec4664187902a12f2083c187020e0fc225ec0090172213c12888cd129a0cdc05e845798560b1a225c081005208746f44253831616a458841db848626e438089a483af0f1c68041ab88ea3544074c7110e0502e6004879713621fa455c86bb0fd21e12058c69b002d021639d84990109008e08e8dc318022c6c12983950355002601180b1001202e40e48e2e8173008c0ed8a4b0162017c717800880bf1b540fd87750eb5002605881db1496008c36a8153000a0764004852b09c616142fd844b0bea16f42dd838b0a361222004c0230162076c0a987970daa07641b58a4b001217b41d58a3d05ce16f436b86dd0e4615c44cb87b30aae38544ac895b03ae254c517855a8013076c3cb80230162054c0ec800504fa292c36a8389070e0e7405c80e90f3a1a9c2dd8525183617a426189e9020230dc004805f049e1842074c0230f2e076c058831501720e240a9800504fa07641b5838b09be1e5c4ac86bf111603a44a9402d800a076428d85e70bba00b205cc3890daa054c1aa81d906d6001452580b90f3a1a9c2dd8525098612f44f487af08ae2ca205cc1d9000a0e2c19b8975105225ba058c1db016234640a940b180461b540ed8a4b03ee07ec2de878103b21d6c161809b017219540fb802303b21d6c36a81db149607ec2de87810586026c05887910b2a1e5c1b586691216256426084770cae254a260ca4b0bda256c2c485dd186e053c269810503ae13044a946698046076c13e836b0f2e0cfc48e86bf08a5195629585850bf51136309844c8b2b008c1c281f688af385430843158ce61e5a0edc0230daa0c542ca838503921d6c51e85bd0dae1e8c0fd402d83b61fd42fb802d08ae021a2cac595047517b635387728b2b0c54011859503921d6c34782e8837f06fc68b45958b2a0c5401187970bda1954334468f8f2e19cc2ca8315004618ae36a862b075519a679080708cab1b541d186550756076415c46558daa19cc315c2d30c5517b633986d50bda0b4c174862b947a16f436b86df13dd17b60e983aa8bd70dfc1b4407180e2252a22cca3d147e00b422c80868bc723e4465459d83b6178a2cac59500460dfc3cb859d0bd5178e295851a8b3b3c84038459580460e141bf835d09f6156647c894a89f70cdc47c896689bf236c25b833712b5030e35c857b09361ccc06181690aa90c5618a8ccd06860c52254ca41121d0c5601184a90ab20c543cb84df11fe230a26fc797062a12a401184fb121a05ac1a984de89f70c5447f8796862b12a4011831509f615663d6872712fd0c5636a890d11861a6c1c281d9062913ee01187970fce1aec19f83a31482252a27ac68f0b7a1ce40fd44df9e42243a269c5710d6a184436d44a9862607da23bc4850eb905ae36a81d9070a0eac34d836909561a141808ae5069e1e4408a816a872f15c41978762871f16f40d643158eb60f3c2de811915d607ea074c4fb0786123c6cb83151d9a03a21c5c06b0a5e3534262432b94b213d400c4293936219cc3638ab516aa083c4a64253872e1672040c69b0ea1008e797884f004614ac74a869b02720d8c0478095047e0e5437d855913f601ec70881ed02a2178c2f686dc807303dc5224023929a269c4278e95003213f424782530f2e02044d880231506292c128874f007238542544039803214bc2d085bd09be04142628039072a2962129c7970046269c4d088291299075e28886730cd102064d3884f04a21d3c011879503ae1f6412989a11d1e25a405e869b09fa11dc180838b0f16046404041d78f2e1e544d3884f1d2a075c1c7806b0a5e1a6c0e7855b1b3e165407785fb16ba121437841d784a62682011c84f004626c45258a83129a2afc62981d7134e27e409c852b0525075e01189b11506253455f869b18a60fec5258797065626840eb86dd0caa0e5c37841d7804626c4541894d18a61e5c4278abf07f60cac4d0852f058e03ac27e84d9149616f42dc8ebb09a61ecc37d81d7090a18aa269c55717190cae4a68d99058d008e4a68c53129a008c427852b157e1a6c09c8363011e0254171823f072a1bec195807b09a637a23a8c23f0f110aa65ac82a88e9f1d3c3a880bc8047269c3db899d0f2e094c01147b78f2e1f9c35d878594822952254c69b0dce1b7432a8613072e026a1c7c57518450d3e34d868509520e3c3c2834e8f6b15d46118796897b2a0c52585bb098617d425e86dc8f5b054c47147078ae21ad438344a98d0a12a23d5c6d50f5307243ad82e9147a0da42de868503f507261c286d5000a1a6c0e48865047e2ac41958559060a07ec2dd8126813f0e3c04f45518d360c041c7878b0656041411685508f4f1a6c36a81d3070a0eac51e85bd0dba1b5c3d1c7390d6a190c49244d3806e134a3cbc79713591e1e2c9874509322ecc0d280fb0f0e2b6c21640b586da31c405a46a18d421a7c37747a186fe)))) (q (q (q (ReplayFast.packedGroup 6 0x14144ad40df80121e5c300821480e3002418a874b0f2e1afc1078b1301be06140388259033a249c0448a16833b0d040ce4259921a25fc4ba856d12ed01c6135852d003e01c20c2c7970d7e00243f0820f16260c543a585a70a062d5444e86e918be187c0acc2c90e36137412c89ea80e309ac1078b13121a0b1403840df8f2e1afc1078b1301be309c26d83410971037e3cb8315041e1afc004850d0c3e180c19283c919123b5c0a8812b08a2029440e80df03c9029e053833712a5029e09a800908420c4c3f083150f2e1afc76b83371116242c4ad80a70572035e41a8527030a00d406b4135929a26841b387970d7e083c58984f3066e25a426d824302b2269c09a8c5282b300243f083150f2e1afc5aa861f0bfa051c22e89a882ab15cc238844480871df41a3827704e60d240aa81591d5e1c2c16e85d10085075e004837103ad096e30e821105ba10da116c00902371dc43cb87dd1685034e0ec811b098a275c1c540458eae355406982fd09c209cc02241d798e200220e0c6ef0d42117416686ea8357147c346878682ef0bec1b880d302ee1fca0bdc16d0de617d42e5815d023a14fc0ba41778d320c720a8c5650d92075a0a1c48f15e104ce2a686d8824f1a9c35c85bf0db9041e1ae8dc5062d02e607880f9114d00de2b8817b0dbe0eb43824009806e00243cb8db7020d00e61d5836d065e019413380b9029d00de01c87190072258c01b8927068208ec00288e2821b15c40a1861107a904262a180f4807300e41b58036820f00e41ae803681b714840e08e110582054451e828714fd035e03584f302120542038c4f3148a29fc173825a807300dc004879701b600e4128867b03ee0a7c3678a4b0f021b7c35f8232807308b406d87970012242c083822d01b600e42b8803700121e5c3678a4b062a01c446382b9070a090c4928b5d03f61134194872b0e7e0c1445381a90136049c09984e7011200cc0e0895316ee2562038c7ed0d7e292c367888b0ae200141aa82ad129201c417d80d7059211d40d58703043e06c436f84b30db61b9c43a836d0b421bb42ea877f02ee0d22083caa312c5035e156835500e200142c589490fda1afc4a980d712b214b408340d792a601ac17d894f111615a406e8d01077a0f241e3883512b6123c592837901ae081408642ad89ee143428a8959020e254a14fc9630fd22eda116c00901b608b44b18037053b1fa40efce75012105ee34287a081b7036c3cb820f02f60d0447186c7062a077a0bdc0db0f2e083c01b83150d7e2d5455a80e78e4e08ea06dc1b9045a00dc52586cf02560cfc18a8797041e00e42b880090d7e1fb4072833708a2079407580e701b6371c192861f0592180c400829d036205ec22d82d5053d0a760d584bc84d724740028974845b09f401b41b98682066e05882b8827b171423283608213066c51e825a800f001c07c89b6820f292c367857100d6046c129832f089a1b7453f8621013500e601b80090f2e041c3cb8ec30071015e70a87968073292c01b86cf0f2e199c01c85ff001209f470a888b129e0c3c46381b70d7e1fb402b847500ee06ac164870b0d4e04244ad4039806e00243cb8039020f38544b188f9154602461a9894a80731e5c3338039006e00243678a4b0d7e38543f6809112a611d47618b13121607f438582d304d209bc1168065173a0cbc083895a807300e43cb8e151d86242a05cc105030d00e63cb80091c2a00dc01c80b91502258a083c6a7006e1e5c2ff86db0dba1b7c2e184cd147a08b409e40b9806e00143cb80091c2a25243f686650d7e00e403585ff0d9e292c1aa807105f602e44ac852d020e07f40dc80930c3a0ef4209846d0e061b7c129832f09161b6c2c7864e84a700140ea851a83731d14525803700d61a9c24c8d35034e04f40fa88a7022e2a320d3c6a714961b3c1778a3d065e09aa083cb750f2d02e670a894f11161d3433286bf0bfe15a42868b13040a084468083e5070203741e38b53103900e60e6827d007238544b186af12b100de0048797109e00dc0d381071342094c0dc8a4b0a2a02e43f688cd16ee269c0db85710d7e19e404b81aa817315c423a87ed0d7e19e438186df129a094410783370c3e25a405e85fd048602e2129c29d0f2d05e60bc834a820f069c01b884f0012041c3cb41b9950226c2083cf2f053a15c433986bf020e269c4a681358a5a01ac27986730d7e083c19b81e50c3e25a406a85fd048629140cd83d511ee09b2083c5690a1a34041de8835135230ac4a640d781aa15a4129861f037228e440b40578e9a17fc33987ed0d7e14640db8b13040a084430e8a3b05920ab426b83cb00ae035c42281351036207c19d8106855b0e045c8429d9c2a25320dcc1af037205ec0a4829f053a041415686fc85270ef41cc426b8b861b72113c41b0eb210520f0cb0907d5069e4a68c53109e09443a78797034e00dc004894d041e07843a2859301ee1d244d48503062a1afc3f68abf0d363854192861f04860ef42fe8765099e135436f852d0c121c0c20089a083c31e5c01b894d041e213c00489a7062a1afc3f68c31134201ac70a861f0ae213cc2fe833712d2090c136822707a9069e01b82930f2d061e116831a81931d14115899f1e16135205cc4d90ec900de40a803680bb14cc68b4037830e269c05c884f00121e5c466894d07e2) (ReplayFast.packedGroup 6 0x2400c811b9bb6198a07dc94d01e702d4116896280e3000c163807101bf08b44d840db81f603cc46840d983aa27da06bc90b12b6035c4a94045866e114200cc01900060d5c00480450f2e260c06c877d15690366022801900060a6a022c01900e100a61b5823a803300a4022801901a70cfc4ac4029808a00a400c895906820cdc13588d8808b1ed402240b791a60d044a940458052000c1b580450b0e1eb2022c7b5008902d6001836a808b01140148003067e110a022c7b50052000c2218003005202bc19b8044815f00141b58926808b0dac4bf40299c6624440048f2f0032269c3a587970006253455f863b01d613f46cb89a100d60cac04a802908f207f410e8afd1166260c08a8aaa80330064719822d008902261a18339119101160018443067e006600c80451221021607881150275011600c800900060dac08d8926803300243cb8019011236e40578003129a26c42c2864b0b9a22cc10b840f157d006604480b50f2e01144a68abf001226c42c280030a5602dc1ac874513421e5c00c813917020d8c2688b3509b6090c047809500f627e46b18084816f1d140018ebb093606fa05ac089015f1e5c022800306d602b6002823a811308b4044894d045a0482053c00306b102260018121088501e607980fb122901de39581ed0cda3522038c00306b901762a2805789e213aa001c22d000501166dc8008800700243cb804507fe015c4b1894d00ba1a94001890b04160d0c61888c712b20ce40ec852b0b0a1d140bd8948800700240228057129a258c02e894f11161f8418a874b0f2e1afc00189590b0a1d141aa894b0efa01c44a4800504fa037c648807712b62e0412184db00f2081410880890c3a17f43b286df0e0a1c0c44e82dd1da502261de83c10c32125c39082f5016d01e6004879717020c543f086bf0c46187c1e085fd0eca1b7c382889d05ba2d3a03bc0090fc21e5c28e8803093208dc1218973170e03f2038c04500ae258c4a683130572222c4a7805d000625642c286a500121f840ec852b06aa17d44a585a10fdd000e3cb86bf000609f202ec94f11160ffc00487e1062a1d2c3cb86bf0a2a11d46b282c9015e087c381890b0dbe1b8c03889590e8a01e44a480050486136c056808512963254044843500ee0f042c9840300ba13645ea40898d0636ac13e407980120c4c210895b0572222c4a7807112b212643cb86bf00121f846b2855f0e8a11d4057890b062a1c0c164851507fe036c07b80b91b5601dc4818d6b161a252a038c009062a11d43cb86bf0fc21c0c37180af0592145472980a502a20f0c6ff820504220d3440e84091022036402a4057867e015c090833700ae1e5c004820f18620ffc038826b03b214ac0448005124e1bcc35285850e8a05b42fa85fb00f2172a044c057066e1e5c1078c3100e209ac29581d907fe0c5435f890d12fe1a942c287450bf601e42ce8a431c6a079203ccd49088e2482038c3ff00121e5c4d88911134e25a409c80bd0b0a14ac1b184d9170207b4579823f1c72136c167892480af1e5c00487e10e96083c18a86bf0a2a11d45aa8ed7064a3224164821f07820cdc1a0847508a231246a8818f037a36ac341404580e2015c4b1894d008a222c16d8797041600243f083150e961afc13e83551296324422082d90d3a02bc23e871d10c2058c1e940458012015c4a6895312c601c43f0890b008a25641aa894b00f2252406980b5014e0224279892505421a2439f830507b20eda053c0090f2e0c543f086bf0dca17fc589870504b61c0a03cc94d12c60d544a585850a52242c35287e100f20cec3d6407986e20c4c03581d9029e17d40d48c7101ae0e2a022c057121600244a6895312c6253c03887e1062a1d2c3cb86bf008a25241aa800512961eb4187827d01c6037c05a8541112a0f1c1a6884b106601e4044824307e6256c70e832880f300243f087970d7e2c4c6388ddd040a0ada022c05712c601c418982b9121625344a980090fc201ac29781d906aa053c4a5810506e2075c06b895b091e13f40224057867e01c419b805700f2268448b896f000a048203cc79700f2029c069812186821eb2069c00904d614ac00281d90cbe249c352858508be11dc2fa82911416172c05fc4ab0755029e3cb89b11222269c2c2852918a604e445684ce80f325a4486897f12ea1a942c285291c2a034c613405780e20cdc1a087ad00ae0b444d040578f2e1afc1a087ad00f2015c0538005124e114c13e40a798a624442798243094e00243a580bd134a14bc03584fd153209b41f68e1d12c101e63cb83150d7e25a44868c27041e0764162855a80e300243cb80711d860cfc445894f12c6254c19c894900f225643a280a712b606ac45a8499028a069428f81210afe34e44b980fc814f1e5c00487e11d86082c18a874b0d7e169c2818b55113a1ba462f81590d3901e616d8797041600243f083150d7e143405281510ca2080435b8623083e08cc16480af079220e43748d6b189209ec05f807880e304d43cb86bf014e01c44a989e5122e25bc1078b13000a0672038c0a7026a00243f083150e961e5c35f80711116253c485896312920d54002894b118e0c3c3be8c9519220b241268833030a081410882351bba02244f5895b0ffe1d520c2c009000a231c3f083150f2e1afc589861f09e6022426d85fd0e36)) (q (ReplayFast.packedGroup 6 0xe34174827b04de09a424d86b900ca090411e8741065e026c53f842d019e032c2e081ac825306ac094801506ce086e01e83a503c504a601e81ab000a00543b38ec5187a06ac01e801901f60e8c00a800501fe0d0c1ac8e39067e243c08b808510d60c0c10d812885ef25ac34a82f7129d060e006818306cd091e2ab84be83df05c40df8f02821b12540f7403d857200f426d8017068200f415c800d0306136c0868016848b17e43d9403d802a0ae400c8245119a00f462e424586820052094c4db01fe053c1da8245048e04a20f5c2ef01fe07aa140c58500320d0c114852905fa09b60df843281ef14ac07f801901ee008427786290e7e1cdc4a8826d04f60d4414041ab878208ea0b6c2ef01fe006416c81ab0d3e05b41d443c1802a03fc00c87db17fe0bbc1328b148773376c1ae427b803206ac13d822c83d70b640f581aa84271e4c10942eb8cfe0baa15fcc3d03bd0a9e1a182a7053d000e15f800284bf097c00142658c72000a004c00904c90bce1798002876f13e400143b38c1e000a02cc05900050a0e1418002875b380400143a780120f320f1c1e3000507ae0f580028307060c00143a587be000a1ccc00907650e4e27480028723153c0014295852a000a122c2450005088e1118002871b102c001438b8902000a0a0c14100050aae155800283bb07740014381871a000a1bcc41d00050d86004841686b711ec0014359895a000a1abc40500050d461f180028437086c001422f845e000a1a5cb4100050d262418002868f0f44001402f805e000a055c0ab0005084e109800283df07bc00142bd857a000a0e3c1c700050d0e48c8002867700241ad400d801a000a114c22900050ce621f8002866322ec001432588c6000a18fc43900050c766fa80028637294c00141238246000a18ac3e100050bf6230800285df151c00142df9142000a16cc641000503fe07f800285a3197400142cf8cea000a162c68700050ab60048bf285430ff4001429f8cb6000a14ec46b00050a6e6c9800285230e4400142098412000a02dc05b00050a1e00486bc84f711cc00142779a62000a139ceed000509b6215800284b73974001424b8496000a12ccbb50005095e5e6800284ab3134001424d964e000a11acadf000508b6726800284431fdc00141b38366000a10fc517000508761fc800284332b1400142179b82000a10ac6f5000508466d48002841f354c001420b9a56000a102cc7d00050806330800283e721cc00141e59462000a0efc9bb0005076e59b800283af0e9400141bf8d9a000a0d5c63d000506963178002833b0864001418f8442000a0c2c3db000505ee1c9800282e31b4c001416d87ba000a0acc6330005054631b8002829f18fc001414b8c1a000a05ac743000500de1eb800280571a2c00140198e8e000a00ac94d0006258c01b8747007a02d400a8019070a00ac29586d501e605ac2698e4d0e3d00ae00186c30e8e00f448582db09b60d444a9865b0a5a2a041b98f19039a00ac45340198fb6006429581d9010a00ac4538247127e051673a894a8033000c3a3803d1216168c1eb89190a5a1424697401580061d1c01e89630746252c00c8015022e14ac0ec875b026b1bcc1e7401980061d1c07d83a31296258c26d80ff022e14ac0ec8019010a00ac71c88a704360c0c123824502530c7c37583f4822f1ddc78f835c82272a041a9410d8686242a079c6d50d721e4205ac003118e1d1c01e8d188083000c3a3849b0b6500f600184db09020ee201bc9630082231c4a6803d01e6043c36a80b512161f9c361867f17ee00dc4a540b580061b5429580ff0e8e151c59b83df016a086405c89510e660e9c3078c3704aa0432087c7e90f1a0a72079cec5007902ce00183df01fe151c59b8747004202cc39889511c7208f437b40b38006157c29080f7039a0b040a58a6d147a045c120870e807b000c01e8015020e14ac0ec86d501be1f9c059873f164e0c1c4a58a4115921ab42ab81ed0bea02e42dc821b01e502ce001857101fe1d1c05984b5095a03cc10d8951114e1d0430786b5002503ce00180ff0e8e18fc0878e4d03e6339438340df8006151c20582e904de10341d54015800615c448c865b0a5a0e9425a821b0d7202e400a403d929207dc00180ff0e8e151c59b840b09220ba424184b50cb209bc120823d00ca29fc04d80b9076a044c0a586290a4200f2020c041025102ce00187470d7216e42bd849b016502d600180ff0e8e037a053c8f9130502263f482de80831924020812b0111010603880a7016a010206fc63d07ba1db2020c0030daa15c43f380ff0e8e252448580410b16151c59b86391482252c342837f060e17b436e874112b616842468af8816b000c2b787471216095c4a983d71502120a053c0030fce03fc3a3890b0a8e18e458a40718fce077c1ae4019800608a425a89188013185c001c003133a02d44a78009119e001419f89128013000c1a0894e800704d400c8009016a0c4c079894d0006037c053833f1306068c05e400381e604d405a894d112e0c4c00c80090e9601c400184db067e244405e824303b6136428189a1117e1662079c0b5026a000c1b580f3000a006400480711bb61d9a07dc0050a4222d408e8171102639aa05ac0fb157e03ec19b822d016a25fa09dc52101723a94453413581f6314c001836b00e2) (ReplayFast.packedGroup 6 0x1b544ba853d01bd028611d809f0112005419b8cf712e9027e0448963129a026e00a89590aea1f9c5a3809792962f6c1d1409192c6005467b895881133a541a9835d00ee13ec11d407792c6015e47c8090809b0f9c112825480633a54018804d00ae07dc3f6894901ca00544ba80b50ae201dc4b7867d08ea07ac13e81fd0ad203ac6f284b080ef01dc0dc4057866e015a03bc07704f9015e018804d0d9e003405a80150ae203fc4ac850d0fda09f42b481f705720bbc167805700ef00f453f80b50ae2005407f831f076e01ac03b81490202031406381c680ef1b3c00680b5019a0e240d486dc80af254c13b867d08ea1ab407485d4809b07dc00a8031007a01344ba897f1292159c3f482b914fe2f6c165404d802a08ec19b87e912b2159c5ed8106807b15c430980b280633a54018801503ee0ae402689751292015c4bb803d0c2a05fc72d403d806200540fb82b9009a25d4447896b1292039402b8977014a0ffc2d387e30e96382c653803c80af039400a8975016a1f8c2af83b70c2a19f423a81eb03fa096c25081c705ea1e6c188404d85de0de412880b50fc61d2c00a8421066e256c06b8959129e222c2af85150cfa11d405281eb040206740c782d505ba229c25081c7060e252c1b88c951abe38ea01ec12507e61b8c0504031806200545b94031847600540188337019d00c611d80310ee2005429d89588063022400a804d01e20ae404483a3007a07dc00a82ef071a0ba41ad809704d200c421382a8807b157c29383f7007a1ca402b404d8d5a05ec0eb80cb18a2159c026403d807a01da044c4250862027c1d4809f0d5a0ae400a827901120a8c674861a8113005424f81f705de0e34174835d04d20c74137858d048202240328a7f0e4a026c62583aa813f027c00a80f9047613ec4ac8625129503e611d8ddb06a5027e00a809f01e30a8c6a3861a812f050404b409f8572109404f40cf9a8e25d204bc015012d027e00a81f7076e025e17782e906b60c741f3408d82360d72044c01501fe0bbc1c681c104ad01de2af80ff05420fdc45b82c4807b0e3416c40158112005401e809f021a01dc02c86a5012d01de04f8077011a00540c1894c811b0054086821b0112003401e801901f61b3c0fd85c5033e02341cb407780ee253400a809f030601de067809f043601dc2ab803d003203ec078895b1cb6254a078c33f0c2a396c48f4077813e086c01e807706060c1407c88a7067e21aa03bc015013e136c08680190436003403b80f1038e123408987b307420cb40828117067e1a5c48f41178d2e256a089c00d03dd03c600680f1048901de01e801901fe148403b8a02821b136c006803d0032126c2bf8adb038e0c1421680f981f20eb2067c03d074a033a04fc09f1d2903c60b880b9837e30d204fc015007a02e4367809f0a560764061c1ab00b1027e05c809f018607da067c089002a00f401b852d05420a7c17e832502ce1252061c0150d9e15c4044800d007a006407f83a505de076c1aa827d1c720b3c1cf8087061a121c16687f50c220cbc04d8b290b821b7204fc01501721b3c2b8800d007a006407f85211406027c0618171037e2ca42bf85bf024e298c3a488a3071205a2061c57101120054006801901fe1ecc6ec858f1652184426981f90d5502e600a803d0172161429582810d4a076402c85fb06be059c521851b03ed02e60fb87e3013e1d2c00a8089007a04ac1d280b901e21ab40df80c3066e223c4b5897701ca259c4b785a70efa11d433e889d1cd21ba41ba85d9059216640de40c385de003400c80ff0abe280c061830b033a033a078c0b905de00f41d2874b003203fc16c82d104fa0a6c55380c3066e223c4b5897701ca25bc33e8598818700f407885210abe030a05cc2ef007a006409b85210abe02e40df82050afe059c0ba8159019f250c11e86eb058609a205cc55f007a1484177801901fe0b64168829b154e02e4061cc1b05821c5a04fc3550029022600a808906f2213a044c36b002b022410d809f06ce005204fc089043604a401e8385013e14ac07986d503b2134c1d5822d0e3e05ac01e821b054e04d204fc089043600543b381290112030c04f801504361fa40cc409f870a006401e80fb0ae203fc18080410d0a027c5728115023204f40d040c3802a022410d87670112005410d83a3067e045c487408981122afc00a40b384820b7a044c089019e005406180b317fd03de19f855c816700f41b480b2819f005404480c30252033c1b380cf01fe00f42b8852b01ee1a1400c86d503b20dfc26986dd089a08b42de810d0136160c20c4089818604a408989b102a21b0c0444151802a0d9c067c6850ae2006407f82ef03b6033c0b68611033a25443a089d1061208b421183a902a1033e07f830d007a00641d281db1286033c71c4113822625fc19b80148227030c08984fb0029066619f856a8227044c06140cb82f6075c66340c38476005409480cb04fe030c1b340f78032126c3378213049a10b2061c03d0a5615c400c80ff074a0bbc0ed838d035a0d5c13d80f709361ae42dc857b018615540468199091217ca13fc0150252032c13f8367003203fc1778265011109fe065857106ce06b600c80ff05de076c1c6834904fe09ec33783b48197032c5ff41ab8b7215ec2fa40cf8d96280a065c571007a006407f82ef03b6))) (q (q (ReplayFast.packedGroup 6 0x285c01a89630ec2005402089630152016a020c03500821fa42b78f1f0f3e1ddc19f807d8d860c5a020c05b00fa00143f4803500c2247c4858503008214d448e4041802a00d402d807d000a0aac6ed869b070a3c7c3b78777121e0c0457281310082045408c875f1a4501f60fb803500b62a040a0406180b6039c02d807d0fd2149c01a808303ee0c4c0338769023a07544fb8c0100c2053406a80bb0a1a079a041c7e9006a15bc5ed814080fb149c24c824d00f2019c3b4811d1802036203cc015024607da02dc05b11c6258c0448963066a1aa44bf405b99a600d402d80790c6a020c03e88c6810715bc1a080e109fe256a03cc0350ade1fa415c8bdb0121016e01e805b006a18d403c807d9b6a33aa03cc8c701c633aa02dc2b9006a334c00a851f0722088401b802b00ae03f4105806300b61154245811e80af00640418e7307060e144aa85c6806b00d44b18767006a02b403c4035806a01e403e835d067e015a065c2db0f1d01f63f3835d0d8601f40028353095101f61ae86c30a5e074c05280cb1292243403e802b00d60acc12d85d3147a35cc2de86d50be9032e1ae87e706a60cdc0a240a19bc6005203cc03d006a0ae41ae8cd31d8a1e9a01ac03501420d745b289630ed600d4050835d16ca08ea037c97f098e01e2033c769023a10f4293806713e601ba055c59f121d028600a80a1141a258c054c1230ecd02863f4835d0142034c01b852d0a122f6a050c7e906a61b0c0508799074a1ddc4c740a583ee0e9414640a18d861fa448e80370a5a14243cf409b8056074201ac03d006a0d4c2b3809b0682310204dc0350ace0d4c2cf894a806b18d401a8cd280f30d4c4cc406d8e6a1cf40a58f02806b005415e82b90e9a01b404d88b9139e01e41c882f3006a285c0c7846912a210bc34881b30d460c14356866b0fda079434d86450b4e1b9458e82bb182e0c840c983e881370af404d834101b600d44c5877706ed026e15e802b118e04b401a85910b0230dc0a581b30d46076c4a888a7009e0c1434d81e481230af401582e9071a0844134821903760eec11f872f15e901b628c806c806b0af401b8019006901b651a80db0721010e6f88220806b0ce426a818f12a100c634f8276804b0f3c011c16f02320e3a00ac0150062010c04d884e802b00c4021809b002a0244006831301560d54011836b006a1a9403a802500da1e0430880f3067e3232036c12b018a36b419f804d8efa0be4075806d05d6244c44289170a221f840b18c9115fa1504101820d02ae098c0b082ff0ae605f2012c01501360d54011836b006a1a9403a81d905d600344a580250f0218440798c36804b00544ac89530a22026c48582db111601d400680b509b603fc3a587e10efa009405080dd014a1ecc2be8c370d2201344ad848f040e12bc1de814f03fa0dcc25281c705ea1c841cc81e902f20a5a052c2db1116253c356820503ba1c2c29b86e308e209d40ff8298809b026c00a811d0a4a204c6e1804c81433244445894f001a02d42ab85730ac21ecc356820503ba098c1af86e31ad6256c5a78c85162100d6175800d062600d404386cf03f61684062850d0ad20cfc0548916810f01b43f180c50a1a15a4075833f1226221448782f9014a058c0c8831105ba0374101820d0f4900d6175800d12b2253c445890b12a6252c16d87ed014a1b3c34087808047026c00a82a106d6028401181d90a5e1a940438067090a189c20d80350201021e26d80ff14160eac178824905860f52011c09b06d602841508313002a0334065808714fe008c0628c2b067e247a065c06d06aa026c18980150fc6031419f890f0efa0a8404d84db01fe051c065891f023a220a066c36b05fa0d5404d800d016a136c00a80ff12b2253c445890b12960b6c33f87ed014a1b3c3c0861103f61b7c61b85430a9607742da40a58fda15a428680a508dd032e150809b09b603fc0a38677123e21ac030843c817703144ac40ab84fa0242050c0b509b60c141b981c7058a128c05540918062010c04d8091109d026e0f1806b066102460218031000a02ec048809b0ece026c0028015019602840b540cb8626005406280eb19d61b540ec875b05da13d41e7409b8136258a048c0bb008600c400280910ece02443ed87710626005453080c4818f3a044a540c5867e09aa05dc031008600141a9835d017603dc39340bb8ab2258a050c7e904e2166a011c5270045027e361835c81130cf4493408789b603fc309860480873cbc02180310716334a021c03109b6334c1a3831504860bbc50582151b7500f6331896280633a540188089008600f40fb4075801a02d40b889de807b09f41b58a830ae2003405a801501fe0bbc01e82cf10ca0d5404f8389065e28f4043807504ee06fc594857d0b72016c21684a3177e071a043c31f010e01a405d409f950615c400680b50dba134c2dc8b288087010c74a4075833a083a021c1f70062022413e86a5014200542c5800d016a03fc17782cf057207641aa80c504ee06fc0218975129225bc63a896701d614443ce831b028625da021c6ad0fc209f400a833712b2253c4458953129619f417d837100ea027c1e28042818b005407f831f0a5e01ac2ad80b385660402050c37906d6213a04fc37102ee01d41df86c502a902260fb80a1013e022411d801500620ae455f833703b2) (ReplayFast.packedGroup 6 0x11a02bc34111b1013e0098047002a000c045815d000a017c00a800314b5011e0098047002a013c02b80178f6200d43b48341002d015e00180b6809f013c4634047808e015c069891c80af011c0098057002a000c045815d14b6017e19f850a80af334c023c0150006004c0028ad10fc61d4c372866b1d960c840208033011a02dc2d284751aca0b5416e803b0d861b143598c490af21fe2020c0150006258c4a988c708ea3594706809e8027004c02080150fc61d4c00186e50cd60dac13e833712de03944b5888f08ea0c846b2870913561b1435982dd18921a0c0d88d50808700543a986e5064211d46b2870913561b1435982dd02662022020c9490fc60284523401383ee00cc009835d06a60054020897f098e2662020c7e51b9900de1f783608067376c3864013802a000c4b1894912a61fa4050807d1ac9002e01981008007002c00981d90a5e000c352836b006e00141aa804100860cfc00a890f0efa003c0b28ec08087242c4a582db001d010600a80130016197c049800503b214bc02f80030d4a09f41b5800d070a1a6c3c0875b00820b0c24982f1185a189c2a981850201003e00a866b0efa1f843728c8b0b4203b400740378016017c00981d90006011c13e401f86aa2524050894a801700540098003001a02d402180050fda002c367836b070a1e040fd86df0b42010400f803703e2171430584310f66190c13e86ad075608cc0d78c3f123900de08e81c3059a0ca200fc003016a00dc2968955003e1712020c1c5017d007e00680b50932015c1418e6a8017005433580130086001418980030016007c0318041067e021c48e834518d21434571828e80c7005400587ed0cd60014189874d0006073403381f107620dac05d88a900ba247c03185a702be305c1be893880c70054039891e803f005400587ed000a000c4a7888b12b2242c031850d00ce06bc0e68569025e176a005c00307fe129c296800b00c60d5419f8015000a1d3400f80738346243a031c01512b6140c002890b1116253c3f6866b00ba0daa021c01300c607dc001804304fa00ac1aa8073014a03ac19b896715fa30ac0fe8977034e174a039c0150006010c367835500d600ac3f6827d0cd60dac3a6800d016a25644a4894b0a1a15a41f2808500e61ecc04480790b2e2b5c224822681131cbc353821d0526256a042c2fb03120dbc0c58187013501e600a8431021101ce00a888b129e1ab4102853714ee0b4c16a81e1184a2f2c1d5404383ee005402186e50cd61d3400180b5005602942868073066e30ac07584b715160c6c29383bd0c8e0fb40304073802a1b943f1800312921fcc523405d802a1b9402e406380f2004e001801302a609f402f80e1057201cc031862d001a1a943c880b5068208144ad808386661eca039c0150006004c0a9805f0cd61d3413e80e10d4a0dac00680b50fc21b9431685131d9601a41a083551116252c2e783e518e232441ba8683036a0b7403981810e0901a665682a480c7000c352800d0a4616ec2f68979065d017e00186a500ea003405a82290a52161413684e28027000c009819b00be000c009827d0d9e00340db82b903f6168471b87ed0bae15a40dc895880bf000c009819b0006004c13e80370d9e003402f84d905721e040fd85a1002a1b7c28c87ed0cd6003405a84bf0aae1ecc0b881bf03ba265c064809518ee2ac4666405f8006004c13e86cf001a0ae40fd85a100be06e44ad405f8a32091c1104013802a010c02f80130ea61f8c71b82b90626018c2d3866b0346322c38a87790ef6305c75683b1163a064c15d837b184a399a031c03512b5017e15c80030ed2013c00b405d825e016e16d8708808709f4001404186d6000a009c0030572002c1aa8012801700dc00680b5093208841c887690a3e15fc2c7805d00da002c3a08255006636f2009c015002600d40d1803d8682232a01ac34111b5004e00a895b0346252a001c0350026258c01e8767000a000a01ec0150026258c0548035802600f2012c1c900bd004e00980430049008e0ec8005070a05ac34d80f30eb60e8c17282ed079e2bd401140258082076401a8025008e0c4c002816b00b602ea001c0150082076429780030069009600a8041006a129c0918229014a07641c2808502d61d6c1d180248087010c009406180562eaa021c04103b200d40218047062602ec762805b8aea00141d180ab067e031a023c0150a5e07dc001c02b00d6156c00180b280870aac01b87db0082373414a82bf17b2088c2ab8951045d009e00a85750fb61dc47608c8b18a2065c35886c101c6144c6df80468027010400986d5006a0ae43d48cd280272f6400980350aea18d2009c0150086024c009825100c2009c2ab8c5d0fce2b2404b402780821b542948229006e006401a822f0c9e0a7439d8737093a03f401380330aa6104c0ef832f08fe3cac36d4013802a010c0498041045200d403080830aae160c02d8c5d0082160c36a8529045200dc01a802b057a0964208806900c6177c19789510dae0d2c07e80130d3e06ca041c529003208bc14e873b093a03f418f8cce80c3010401a87710fb635643ed87710a5200dc117829d0e76127407e803314ca077a021c041008614a424c83b304521b5419385bb0d4e25e4005832f0f05016e00c8c3712161f9c0a5802b04ca1e7a020c04100c2)) (q (ReplayFast.packedGroup 6 0x1df400a87e1056a322c4ad85a11325006e00a8001000e032c19f82510006253c4a9805306ba004e00a82b50035003e6598001802a1d340038003001e004c372866b0fc2000400f890b122e141c1f7885f004e353a00fc003000a007c019850713ca0d5401a4033802a00143f0866b0dca07643a680031d9600cc3528355006a0fbc6b8885f0ff6353c370864d0c0e0db418c82b7075620c416984e50a9900d600a896f098e2622019c0150dca27944bf83ef10be353c18c864c803f00544b1894906aa09744a54001800e003c0098ec5002a07641b5801f006a005433586e50e9a000c3b88001122e141c1f78ec110be009e326831908ce2432000c0030002141c2f74001802a1f8416580050ee219ac372812b0e9a000c64585ad0b5e3b2c1ae83a31ada10a4786834d1092204441182ad066e25bc1f7885f0e260004088401f802a242c4b180331b9d004e00780130572005400184d914d2119c4e14013802a1b9400184d914d2254c463885f02160ad44a4400f802a001c009801f001e247c25b84c713220e8c7628355142d003e0958003004e3b1401e803f001e2474026833702b62432007c0150a4a3b140ec800504760cdc05a800d0d4a1e7403a835518ea259c0df877d001e1ecc76082d3020500fe00a8ec50006022c0ae823b0d4a1e7402c403d802a09f4493800500dd009e00a836b004e00d6057897f098e0d92013c35d004e244c00d4027800a0d741b58026803700543b887e10dca1d343498c8b1b0235b4214801a804f00543b887e10dca1d3444e8ec117b2065c2b1857705ee16c46b68868803f004c01a8013000e007c7628120803f0d741b58013003e198c3b88e6d0aea015a00fc35d06d6004c3318015000e000c04580150ee2126428e80190fc21b9444e8e6d0b42155c276823712e6030407e401b832e18c2009c00712161f8400d8027007a001400f8012807b00543f086e50006254c338895b129e001c18788c700260d544a5877d007a25640708ec1113a065c1f28ca3193601a4434403d801a02d428e858509c612644b984d1040a16dc07e40139116004c4b14027802a001c00d895b0fc2242c1b589630ee2009c37c8033800a25241b88316804f0054003836b12c61dc43f080030116231c64580270b42256428e8e4f0571006e445827d12c60d74009c0150d861dc43f0878f1d82322c62882d505ba065c29c84b31da9001e00a801300061fb43358007070a1a6c00d800d0d9e0dac36e87810b421b7c0198005007a010c28a84751aa21724384403d802a19ac3f68953121611d402d4033800e004c00d800315a209f405881b7001a1b3c34d83850dba168400181b90fda35444a9401b802a001c3358013003600f40198041008614540228c690746154401f40458ece1fb45de8dac80830d741a980f70ecd00ce3f6800312c6254c48589ed006500f6669801b800e1fb4002801b00821c3454083a3177a00f2020c01b000e00141a9835d0682178c471401b8fda000c003800515a2258c4a988c708ea3834038400783ee0054009804106d6003405a866b0fda094402e8063025609f41aa80430a2a11d402289ab066e259c1f2804707120cbc04e806503aa001c2b480eb0bb606c44034007802a010c4b3801b147a1d341f2866b0fda11d44d582510256011428a800301160314003804f12ee0fbc1cd80551ab5013e353852109322a3c12d805f11e5006e00d820d15f9011e00a851500061d341d786cf0fda011c4bb8c2b07de019c0278bcf101d019e00a84750a2a1b3c33587ed008e25dc1f7804f06c1018e00981b90081017e0fa826680bb005400980410006254c13e82b906aa252c09584750a2a2524445825106d619ac3f6874d07ca26ac02e8389065e0e1c04e806503aa017c4ad851b0a620e6c6ad83ef094e007402acbcf00aa0cec4068a3b03620f4a02fc01512921b3c1aa894b05f609f400680b50d4e017c4ac85690baa168437380f5132e109c218832280bf28f44a480070a4204ec0ce803880bb0054001895308ea1454367827d11161fb43a6804712b60e6c6ad83ef003a2f3c027833b0ad20374118404f802a11d428a866b0fda10ec51d85c90e15011e367800d0d4e069c36e83ab0b4234f2020c041057207dc095800304a2011c022804f06ba08ec19b88f906a6259a027c0150a2a1d341d784750cd61fb4386856f0a0235b46c18f1f0132176c38a81b10d060abc6ae40478fda000c4f28047150239d41a98988808f000c1ae8dc5097501064b187ed021e00ce1ae856f15920c5a00bc0b504ee113c14d4013802a00cc00987530fc61434372866b1d96010400b836b008600ee00a87530dca0c8423a8d6500761c244d586c50d660b744048683189206346a840438006185200bc0130066010400180170571010600a87530fc61b94286866b1d96000c44589530082231c1b5805d0086242c00289488083000c4a984750fc6143c13e4017802a005c05b4033802a004c3a980030fc60104372866b1d9600cc2d588b913ca1c9c021897e806700543a986e50cd6004c765804707721d9c019835c808f00543a987e30dca0c84335850d0006222c4b189530ee2159c66e8693099211d44f1854d0e122b9c41e82b105ae028c1704041802601040238b650cc5011e009808d008314343f180408027004c189804f0176) (q (ReplayFast.packedGroup 5 0x44d34007800238cc00280011222001c00481391d2900260028001001214ac2c2864b04e622cc0ce8291003218a40f6822d04720d8c74a4007800a0004488894d0016000400280090a5626c40038911133a003c74a8363011e004c1ca808100f609346f4400f800a000400480190c5214ac4a68911004213bc38f873f093a09cc11683b5033a08e41b18abe801300047198005002a00043f6866b0e9a002400c84a7133a253448880071362145423a800d002200ec1fd83371d2a0fbc6ad839b001e04e434d8bcf0dc20ef400e833b033a063c115843512a237a40368740802300540008911000e1454335874d071a3a3c007c005002a00040038475001226c448884a712d202f409c83ef1ab60e6c5e786e1077a007419d822b04aa0a22005c337027225a2004c009000238ca004c0090a2a001a004c001002a001c23a894d133a1fac33584a71ada14046c1865307f6211401b40078002001400a891102462682002c0011e5d000e00a84310e59000600a8007000600040078009000a0124005801b002200540ec875b01e61a6c36a8003016a003403a80250f0201b4018864280231dac005c0050f2a008c1ae835301ee1562004c1f7002a001c000800f003e076436a800304be002400b837f07120cbc1c38a3d03c208ec014827d016a003403a800b04a600b43d981bf08b2265c0d2828b0bca004200bc01504be076436a800301162d141d58a3d05ce16f40e586d7050a1b7c321899709ee14ac0a584270d6a1b74391827704c207cc7108149020a185419b885f12ed00260038001001e007c4b182870886005c00440258a56030a00bc01504fa003436a835504be07640018389065e0e1c1ce800b03c200b43d98205132e06942dc80118dce099c398824f0aaa00440b44009802a1b5403a800d000609440ec812b01162d142f683ab0912256c51e82e7001216f436b86dd050a17dc4cb872f0a56155c00b895904c2123c5e281f28017005403a800d01160c9c2dd86a70a4a29b42f880f5151e002c2658254803f001c0078001003e07dc3f38025004e0dfc27d4027802a19ac0134025802a09440ec86d50006022c16582e907560cbc19b802504d5007e0fb87e70f2a007c03b85eb002a000c4a98671004f0764315401f802a25243a6835d05d20e341d1801f12950096193859c803f0bec0ec86d500722d1c2958958801f0004003800f0f5a0ae41a0801b802a001c079869b0daa000c4b18287001a01d4102802500da138c0248276801f001c00087950572003c3d58cd2801f0ae400080070f4e334a000c0070002003c00d833f002a0944001808b12a6258c02983551296) (ReplayFast.packedGroup 4 0x2213c0048001000e253400580b5001a003c00883fb1d2a136400980eb000a2a0c34d8075000605cc03683010e8203441a74005802a0004002800909b2024c27e8467134214bc76480608027002400a800109fa003405a8195002626842338a830d3601d43d980030171004e0028001039e00ac035855b046a03ba008c007002a0024002800100162534335874d0a1a0fec74a84d91856024c008869b0026268429883ef08ea2f94203810500962b04077814c80270014015806b049608d40098209042e00bc0b8848a8027000400280ef1bd222cc09f8c148023005400081a31d71003e00a80010012002c00680b5129a0e041c6800f058e03ac1fd8e9509fa00444d084671506020a008c0050056087c1c9400f80020024005894d08ae0fea005c009000a000400a894d0cd626c4005800f1d8a0fec74a84fd0d360e4c4d08551014d003e5b28008801700140008015001226c43f3894d133a1d34005800f07f63a5427e869b072626841f78ea31ada0142007c01500020014004800b13621f9c4a6874d0ee20fec74a8a6109fa119c0e789a100fe0b8c195400b800226c40058001002a00244a687e70ace14345648983133a19ac1fd8e95164a15441d3400b801200046394009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477342 : (runProg 6 (evenMask 217) (s2477342,get4 s2477342 0) p2477342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h56 h58 h60 h90 h94 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z4130,Z868,Z868⟩,Z1819,(R u57 Z2493 57)⟩,⟨⟨Z289,Z3897,Z289,Z289⟩,Z1056,Z2050,(R u56 Z2666 56)⟩,⟨⟨(R Z491 u90 90),Z3974,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u121 Z1274 121),Z2228,(R u56 Z2869 56)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4049,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1584,Z2362,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4152,Z906,Z906⟩,(R u101 Z1889 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z3919,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1104 94),(R u121 Z2106 121),(R u101 Z2732 101)⟩,⟨⟨Z535,Z3992,Z535,Z535⟩,Z1381,Z2253,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z742 71),(R Z4067 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1636 94),Z2382,(R u94 Z3188 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R u37 Z1912 37),Z2593⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2150,(R u56 Z2767 56)⟩,⟨⟨Z581,Z4011,Z581,Z581⟩,(R u60 (R u28 Z1410 28) 60),(R Z2299 u173 173),(R u121 Z2945 121)⟩,⟨⟨Z785,Z4088,Z785,Z785⟩,Z1724,Z2424,(R Z3235 u191 191)⟩⟩,⟨⟨⟨Z182,Z3689,Z182,Z182⟩,Z1009,(R u37 (R u7 Z1973 7) 37),Z2646⟩,⟨⟨Z452,Z3955,Z452,Z452⟩,(R Z1203 u32 32),(R Z2194 u171 171),(R u56 Z2807 56)⟩,⟨⟨Z628,(R Z4029 u90 90),Z628,Z628⟩,(R u94 Z1542 94),Z2336,(R u121 Z3037 121)⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,Z1757,Z2464,(R u60 (R u56 Z3269 56) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4134,Z876,Z876⟩,(R Z1844 u164 164),Z2511⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3902,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R Z2060 u120 120),Z2683⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,(R u121 Z1280 121),(R u60 Z2233 60),(R (R u56 Z2884 56) u184 184)⟩,⟨⟨Z705,Z4053,Z705,Z705⟩,Z1589,Z2369,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),Z4160,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u101 Z1895 101),Z2577⟩,⟨⟨(R u71 Z361 71),Z3923,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1125,Z2124,(R u101 Z2742 101)⟩,⟨⟨Z545,Z3998,Z545,Z545⟩,(R Z1388 u92 92),Z2260,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z749 71),(R Z4071 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1648 94),Z2389,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R u101 Z1933 101),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z424 65),Z3943,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2158,Z2772⟩,⟨⟨(R Z593 u92 92),(R Z4017 u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2311 101),Z2999⟩,⟨⟨Z794,Z4092,Z794,Z794⟩,Z1732,Z2433,Z3251⟩⟩,⟨⟨⟨Z186,Z3754,Z186,Z186⟩,(R Z1018 u92 92),(R u101 (R u71 Z1999 71) 101),Z2650⟩,⟨⟨Z458,(R Z3962 u90 90),Z458,Z458⟩,Z1219,Z2214,(R u56 Z2815 56)⟩,⟨⟨(R Z646 u69 69),(R Z4035 u32 32),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 (R Z1551 u90 90) 94),Z2342,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z830 1),Z4114,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1761,Z2473,(R u60 Z3276 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4140,Z883,Z883⟩,Z1865,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z327 71),Z3906,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u57 Z2070 57),Z2700⟩,⟨⟨Z514,(R Z3984 u32 32),Z514,Z514⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u60 Z2237 60),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z720 7),Z4057,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1594,Z2373,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1901 101),Z2583⟩,⟨⟨(R u71 Z366 71),Z3927,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),(R (R Z2140 u58 58) u170 170),(R u56 Z2755 56)⟩,⟨⟨(R u28 Z560 28),(R Z4002 u32 32),(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z1392 u92 92),(R Z2270 u124 124),(R u121 Z2937 121)⟩,⟨⟨Z762,(R Z4077 u32 32),Z762,Z762⟩,(R u37 (R u1 Z1677 1) 37),Z2404,(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z160,Z3649,Z160,Z160⟩,Z970,(R u101 Z1937 101),Z2627⟩,⟨⟨(R u65 Z431 65),Z3947,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1177,Z2166,Z2788⟩,⟨⟨(R Z598 u92 92),(R Z4021 u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1528 94),(R u101 Z2320 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z799,Z4100,Z799,Z799⟩,Z1749,Z2444,Z3260⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,Z1023,(R u56 Z2023 56),(R u60 Z2655 60)⟩,⟨⟨Z470,Z3966,Z470,Z470⟩,(R Z1231 u120 120),Z2220,Z2845⟩,⟨⟨(R Z651 u69 69),Z4039,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1566,Z2346,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z847 65),Z4118,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1787,Z2482,Z3294⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z894,Z4146,Z894,Z894⟩,Z1869,Z2551⟩,⟨⟨(R u71 Z332 71),(R Z3910 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1098 u30 30) u150 150),(R u121 Z2093 121),(R u37 Z2716 37)⟩,⟨⟨Z525,Z3988,Z525,Z525⟩,Z1358,(R u60 Z2242 60),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z733 71),Z4063,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1603,Z2378,(R (R (R Z3180 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,Z944,(R u37 Z1907 37),Z2589⟩,⟨⟨(R u71 Z370 71),Z3935,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),Z2144,Z2762⟩,⟨⟨Z574,Z4007,Z574,Z574⟩,(R u60 (R u28 Z1403 28) 60),(R u37 Z2278 37),(R u121 Z2941 121)⟩,⟨⟨Z773,Z4083,Z773,Z773⟩,(R u101 (R u65 Z1703 65) 101),Z2411,Z3231⟩⟩,⟨⟨⟨Z178,Z3665,Z178,Z178⟩,Z1002,(R u101 Z1941 101),Z2642⟩,⟨⟨Z444,Z3951,Z444,Z444⟩,Z1194,Z2170,Z2799⟩,⟨⟨Z609,(R Z4025 u90 90),Z609,Z609⟩,(R u94 Z1535 94),Z2330,(R u57 Z3013 57)⟩,⟨⟨Z803,Z4104,Z803,Z803⟩,Z1753,(R Z2460 u176 176),Z3264⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3866,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),(R u56 Z2030 56),(R u60 Z2661 60)⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,(R u57 Z1242 57),Z2224,(R Z2855 u120 120)⟩,⟨⟨Z657,Z4043,Z657,Z657⟩,Z1572,Z2354,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z854 65),Z4122,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1813,Z2486,(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z869,Z4131,Z869,Z869⟩,(R Z1839 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z290,Z3898,Z290,Z290⟩,Z1060,Z2052,(R u60 Z2667 60)⟩,⟨⟨(R Z492 u90 90),Z3975,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u121 Z1276 121),(R u60 Z2229 60),(R (R u56 Z2880 56) u184 184)⟩,⟨⟨(R u94 Z690 94),(R Z4050 u32 32),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1585,Z2366,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4153,Z909,Z909⟩,(R u101 Z1890 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z3920,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1107 94),(R u121 Z2109 121),(R u101 Z2734 101)⟩,⟨⟨Z538,Z3993,Z538,Z538⟩,Z1384,Z2254,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z745 71),(R Z4068 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1641,Z2383,Z3192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u37 Z1913 37),Z2594⟩,⟨⟨(R u65 Z418 65),Z3940,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2152,(R u56 Z2768 56)⟩,⟨⟨Z583,Z4012,Z583,Z583⟩,(R u60 (R u28 Z1414 28) 60),(R u101 Z2304 101),(R u121 Z2977 121)⟩,⟨⟨Z788,Z4089,Z788,Z788⟩,Z1726,Z2427,(R Z3236 u191 191)⟩⟩,⟨⟨⟨Z183,Z3691,Z183,Z183⟩,Z1012,(R u37 (R u7 Z1974 7) 37),Z2647⟩,⟨⟨Z453,Z3958,Z453,Z453⟩,Z1209,(R Z2195 u171 171),(R u56 Z2808 56)⟩,⟨⟨Z631,(R Z4032 u90 90),Z631,Z631⟩,(R u94 Z1546 94),Z2339,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z814 1),Z4109,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1758,Z2465,(R u60 Z3270 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,Z4135,Z877,Z877⟩,Z1856,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z319 71),(R Z3903 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1073 u69 69),(R Z2061 u120 120),Z2689⟩,⟨⟨Z503,(R Z3981 u90 90),Z503,Z503⟩,(R Z1282 u90 90),Z2234,(R (R u56 Z2885 56) u184 184)⟩,⟨⟨(R u7 Z710 7),Z4054,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1590,Z2370,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z916 u90 90),Z4161,(R Z916 u90 90),(R Z916 u90 90)⟩,(R u101 Z1896 101),Z2578⟩,⟨⟨(R u71 Z362 71),Z3924,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,Z2126,Z2748⟩,⟨⟨Z546,(R Z3999 u90 90),Z546,Z546⟩,(R Z1389 u92 92),Z2262,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z751 71),(R Z4072 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1657 u92 92),Z2392,(R u94 Z3199 94)⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,Z964,(R u101 Z1934 101),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z427 65),Z3944,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),Z2161,Z2773⟩,⟨⟨(R Z595 u92 92),(R Z4018 u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1472 u30 30) u157 157),(R u101 Z2313 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z795,Z4093,Z795,Z795⟩,Z1734,Z2434,Z3253⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,Z1220,Z2217,Z2817⟩,⟨⟨(R Z647 u69 69),Z4036,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 (R Z1552 u90 90) 94),Z2343,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u65 Z840 65),Z4115,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1763,Z2475,(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4141,Z884,Z884⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z328 71),Z3907,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1083,(R u57 Z2074 57),(R u37 Z2706 37)⟩,⟨⟨Z520,Z3985,Z520,Z520⟩,Z1341,(R u60 Z2239 60),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z722 7),Z4058,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1595,Z2374,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,(R u101 (R Z1904 u69 69) 101),Z2586⟩,⟨⟨(R u71 Z367 71),Z3928,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),(R (R Z2141 u58 58) u170 170),(R u56 Z2757 56)⟩,⟨⟨(R u28 Z563 28),Z4004,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1393,(R Z2274 u124 124),(R u121 Z2938 121)⟩,⟨⟨Z765,(R Z4078 u32 32),Z765,Z765⟩,(R u37 (R u1 Z1678 1) 37),Z2406,Z3205⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,Z997,(R u101 Z1938 101),Z2630⟩,⟨⟨Z436,Z3948,Z436,Z436⟩,Z1182,Z2167,Z2796⟩,⟨⟨Z599,(R Z4022 u90 90),Z599,Z599⟩,(R u94 Z1529 94),(R u101 Z2322 101),(R u57 Z3010 57)⟩,⟨⟨Z800,Z4101,Z800,Z800⟩,Z1750,Z2450,Z3261⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,Z1025,(R u56 Z2025 56),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,(R Z1232 u120 120),Z2221,Z2847⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,Z1568,Z2347,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z849 65),Z4119,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1788,Z2483,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z4147,Z897,Z897⟩,Z1870,Z2560⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3913,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1099 u150 150),(R u121 Z2096 121),(R u37 Z2719 37)⟩,⟨⟨Z526,Z3989,Z526,Z526⟩,(R Z1367 u155 155),(R u60 Z2243 60),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z736 71),Z4064,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1605,Z2379,(R (R (R Z3181 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3525,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u37 Z1908 37),Z2590⟩,⟨⟨Z386,Z3936,Z386,Z386⟩,(R u7 Z1149 7),Z2145,(R u56 Z2764 56)⟩,⟨⟨Z576,Z4008,Z576,Z576⟩,(R u60 (R u28 Z1404 28) 60),(R u37 Z2285 37),(R u121 Z2942 121)⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,(R u101 (R u65 Z1704 65) 101),Z2414,(R Z3232 u191 191)⟩⟩,⟨⟨⟨Z179,Z3666,Z179,Z179⟩,Z1003,Z1957,Z2643⟩,⟨⟨Z446,Z3952,Z446,Z446⟩,(R u56 Z1195 56),Z2171,(R Z2802 u120 120)⟩,⟨⟨(R Z620 u5 5),(R Z4026 u90 90),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u94 Z1536 94),Z2332,(R u57 Z3014 57)⟩,⟨⟨Z804,Z4105,Z804,Z804⟩,Z1754,(R Z2461 u176 176),(R u60 Z3265 60)⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,(R Z1049 u5 5),(R u56 Z2031 56),(R u60 Z2662 60)⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,(R u57 Z1248 57),Z2225,(R Z2856 u120 120)⟩,⟨⟨Z663,Z4044,Z663,Z663⟩,(R Z1574 u32 32),Z2356,(R u57 Z3117 57)⟩,⟨⟨Z859,Z4123,Z859,Z859⟩,Z1814,Z2487,(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,Z4132,Z871,Z871⟩,(R Z1842 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R Z295 u69 69),Z3899,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1062,Z2055,Z2676⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,(R u121 Z1277 121),Z2230,(R (R u56 Z2881 56) u184 184)⟩,⟨⟨(R u94 Z697 94),Z4051,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1586,Z2367,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3443,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R Z911 u90 90),Z4156,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u101 Z1891 101),Z2568⟩,⟨⟨(R u7 Z343 7),Z3921,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1119 94),Z2112,(R u101 Z2736 101)⟩,⟨⟨Z540,Z3994,Z540,Z540⟩,Z1386,Z2256,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z746 71),(R Z4069 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1646 94),Z2385,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R Z1931 u166 166),Z2606⟩,⟨⟨(R u65 Z421 65),Z3941,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),Z2154,(R u56 Z2769 56)⟩,⟨⟨Z585,Z4015,Z585,Z585⟩,Z1447,(R u101 Z2307 101),(R u121 Z2978 121)⟩,⟨⟨Z790,Z4090,Z790,Z790⟩,Z1727,Z2430,Z3246⟩⟩,⟨⟨⟨Z184,Z3742,Z184,Z184⟩,Z1015,(R u101 (R u71 Z1988 71) 101),(R u56 Z2648 56)⟩,⟨⟨Z456,Z3959,Z456,Z456⟩,Z1210,Z2198,(R u56 Z2811 56)⟩,⟨⟨Z637,(R Z4033 u90 90),Z637,Z637⟩,(R u94 (R Z1547 u90 90) 94),Z2340,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z817 1),Z4112,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1759,Z2466,(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,Z4138,Z881,Z881⟩,Z1857,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z320 71),(R Z3904 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1074 u69 69),Z2064,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z509,Z3982,Z509,Z509⟩,(R u28 Z1291 28),(R u60 Z2235 60),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z713 7),Z4055,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1591,Z2371,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4167,Z917,Z917⟩,(R u101 Z1898 101),Z2579⟩,⟨⟨(R u71 Z364 71),Z3925,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1132 7),Z2135,Z2753⟩,⟨⟨(R u28 Z552 28),Z4000,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1390 u92 92),Z2264,(R u121 Z2935 121)⟩,⟨⟨Z754,(R Z4073 u32 32),Z754,Z754⟩,(R u37 (R u1 Z1666 1) 37),Z2394,(R u94 Z3200 94)⟩⟩,⟨⟨⟨Z157,Z3644,Z157,Z157⟩,Z966,(R u101 Z1935 101),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z428 65),(R Z3945 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1174 71),Z2164,Z2784⟩,⟨⟨(R Z596 u92 92),(R (R Z4019 u32 32) u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1475 94),(R u101 Z2316 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z796,Z4094,Z796,Z796⟩,Z1735,Z2435,Z3258⟩⟩,⟨⟨⟨Z189,Z3757,Z189,Z189⟩,(R Z1021 u92 92),Z2011,(R u56 Z2653 56)⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,Z1222,Z2218,Z2832⟩,⟨⟨(R Z649 u69 69),Z4037,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1553,Z2344,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u65 Z843 65),Z4116,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,Z2477,(R u60 (R u56 Z3281 56) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z4142,Z887,Z887⟩,Z1867,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,(R u57 Z2076 57),(R u37 Z2710 37)⟩,⟨⟨Z522,Z3986,Z522,Z522⟩,(R u28 Z1347 28),(R u60 Z2240 60),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z723 7),Z4059,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1597,Z2376,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,Z938,Z1905,Z2587⟩,⟨⟨(R u71 Z368 71),Z3929,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),(R (R Z2142 u58 58) u170 170),Z2758⟩,⟨⟨(R Z568 u140 140),Z4005,(R Z568 u140 140),(R Z568 u140 140)⟩,(R u28 Z1397 28),(R Z2275 u124 124),(R u121 Z2939 121)⟩,⟨⟨Z769,Z4079,Z769,Z769⟩,(R u101 (R u65 Z1692 65) 101),Z2408,Z3211⟩⟩,⟨⟨⟨Z162,Z3661,Z162,Z162⟩,Z999,(R u101 Z1939 101),Z2639⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,(R u56 Z1186 56),Z2168,Z2797⟩,⟨⟨Z602,(R Z4023 u90 90),Z602,Z602⟩,(R u94 Z1530 94),Z2325,(R u57 Z3011 57)⟩,⟨⟨Z801,Z4102,Z801,Z801⟩,Z1751,(R Z2456 u176 176),Z3262⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,Z1028,(R u56 Z2028 56),(R u56 Z2659 56)⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,Z1235,Z2222,Z2850⟩,⟨⟨Z653,Z4041,Z653,Z653⟩,Z1569,Z2348,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z851 65),Z4120,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1791,Z2484,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3386,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,Z4148,Z902,Z902⟩,(R u37 Z1875 37),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R (R Z1101 u30 30) u150 150),(R u121 Z2100 121),(R Z2722 u181 181)⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,Z1378,Z2250,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z739 71),(R Z4065 u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1634 94),Z2380,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u37 Z1910 37),Z2591⟩,⟨⟨(R u1 Z392 1),Z3937,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1158 71),Z2147,(R u56 Z2765 56)⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,(R u28 Z1408 28),(R u37 Z2290 37),(R u121 Z2943 121)⟩,⟨⟨(R Z779 u32 32),Z4086,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1712,Z2418,(R Z3233 u191 191)⟩⟩,⟨⟨⟨Z180,Z3668,Z180,Z180⟩,Z1006,(R u37 (R u7 Z1962 7) 37),Z2644⟩,⟨⟨Z447,Z3953,Z447,Z447⟩,(R u56 Z1198 56),(R Z2191 u171 171),(R Z2803 u120 120)⟩,⟨⟨(R Z625 u5 5),(R Z4027 u90 90),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1540 94),Z2333,(R u57 Z3015 57)⟩,⟨⟨Z806,Z4106,Z806,Z806⟩,Z1755,Z2462,(R u56 Z3266 56)⟩⟩,⟨⟨⟨Z285,Z3895,Z285,Z285⟩,Z1050,Z2033,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R Z487 u90 90),Z3972,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 Z1253 57),(R u60 Z2226 60),(R Z2857 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4045,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1580,Z2358,(R u57 Z3118 57)⟩,⟨⟨Z864,Z4128,Z864,Z864⟩,Z1817,Z2488,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z4133,Z873,Z873⟩,(R Z1843 u164 164),(R u57 Z2503 57)⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1070 u69 69),(R Z2058 u120 120),Z2677⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,(R u121 Z1279 121),(R u60 Z2231 60),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z700,Z4052,Z700,Z700⟩,Z1588,Z2368,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z912 u90 90),Z4157,(R Z912 u90 90),(R Z912 u90 90)⟩,(R u101 Z1892 101),Z2573⟩,⟨⟨(R u7 Z344 7),Z3922,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1120 94),Z2117,(R u101 Z2740 101)⟩,⟨⟨Z541,Z3997,Z541,Z541⟩,Z1387,Z2258,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z748 71),(R Z4070 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1647 94),Z2388,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u101 Z1932 101),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z422 65),(R Z3942 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),Z2156,Z2771⟩,⟨⟨Z587,Z4016,Z587,Z587⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2310 101),(R u121 Z2980 121)⟩,⟨⟨Z791,Z4091,Z791,Z791⟩,Z1729,Z2432,Z3247⟩⟩,⟨⟨⟨Z185,Z3752,Z185,Z185⟩,(R Z1017 u92 92),(R u101 (R u71 Z1997 71) 101),(R u60 Z2649 60)⟩,⟨⟨Z457,Z3960,Z457,Z457⟩,Z1213,Z2203,(R u56 Z2813 56)⟩,⟨⟨Z638,Z4034,Z638,Z638⟩,(R u94 (R Z1549 u90 90) 94),Z2341,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z821 1),Z4113,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1760,Z2472,(R u60 (R u56 Z3275 56) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4139,Z882,Z882⟩,Z1861,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z321 71),Z3905,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,(R u28 Z1302 28),Z2236,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z714 7),Z4056,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1592,Z2372,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 Z1899 101),Z2580⟩,⟨⟨(R u71 Z365 71),Z3926,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R (R Z2138 u58 58) u170 170),(R u56 Z2754 56)⟩,⟨⟨(R u28 Z558 28),Z4001,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1391 u92 92),Z2267,(R u121 Z2936 121)⟩,⟨⟨Z758,(R Z4074 u32 32),Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),Z2401,(R u94 Z3203 94)⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,Z969,(R u101 Z1936 101),Z2626⟩,⟨⟨(R u65 Z430 65),Z3946,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1175 71),Z2165,Z2786⟩,⟨⟨(R Z597 u92 92),(R Z4020 u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1499,(R u101 Z2317 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z797,Z4099,Z797,Z797⟩,Z1737,Z2437,Z3259⟩⟩,⟨⟨⟨Z190,Z3774,Z190,Z190⟩,(R Z1022 u92 92),Z2022,(R u56 Z2654 56)⟩,⟨⟨Z467,(R Z3965 u32 32),Z467,Z467⟩,Z1225,Z2219,Z2843⟩,⟨⟨(R Z650 u69 69),Z4038,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1565,Z2345,Z3105⟩,⟨⟨(R u65 Z845 65),Z4117,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1773,Z2478,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,Z4145,Z891,Z891⟩,Z1868,Z2541⟩,⟨⟨(R u71 Z331 71),(R Z3909 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2080 57),(R u37 Z2712 37)⟩,⟨⟨Z523,Z3987,Z523,Z523⟩,Z1353,Z2241,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z725 7),Z4060,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,Z2377,(R (R Z3179 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,(R u37 Z1906 37),Z2588⟩,⟨⟨(R u71 Z369 71),Z3930,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),(R (R Z2143 u58 58) u170 170),Z2760⟩,⟨⟨Z573,Z4006,Z573,Z573⟩,(R u60 (R u28 Z1398 28) 60),Z2276,(R u121 Z2940 121)⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,(R u101 (R u65 Z1698 65) 101),Z2409,Z3226⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,Z1000,(R u101 Z1940 101),Z2641⟩,⟨⟨Z441,Z3950,Z441,Z441⟩,(R u56 Z1189 56),Z2169,Z2798⟩,⟨⟨Z605,(R Z4024 u90 90),Z605,Z605⟩,(R u94 Z1534 94),Z2329,(R u57 Z3012 57)⟩,⟨⟨Z802,Z4103,Z802,Z802⟩,Z1752,(R Z2458 u176 176),Z3263⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,Z1032,Z2029,(R u56 Z2660 56)⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,(R u57 Z1239 57),Z2223,(R Z2853 u120 120)⟩,⟨⟨Z656,Z4042,Z656,Z656⟩,Z1571,Z2349,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z853 65),Z4121,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1799,Z2485,(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3388,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z903,Z4151,Z903,Z903⟩,(R u37 (R Z1888 u5 5) 37),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z339 7),Z3916,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1102 u30 30) u150 150),(R u121 Z2102 121),(R u101 Z2729 101)⟩,⟨⟨Z531,Z3991,Z531,Z531⟩,Z1379,Z2251,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z740 71),(R Z4066 u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1635 94),Z2381,(R (R (R Z3184 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3551,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u37 Z1911 37),Z2592⟩,⟨⟨(R u1 Z398 1),Z3938,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2148,(R u56 Z2766 56)⟩,⟨⟨Z579,Z4010,Z579,Z579⟩,(R u60 (R u28 Z1409 28) 60),(R u37 Z2291 37),(R u121 Z2944 121)⟩,⟨⟨(R Z783 u32 32),Z4087,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1723,Z2420,(R Z3234 u191 191)⟩⟩,⟨⟨⟨Z181,Z3670,Z181,Z181⟩,Z1008,(R u37 (R u7 Z1971 7) 37),Z2645⟩,⟨⟨Z450,Z3954,Z450,Z450⟩,(R u56 Z1201 56),(R Z2193 u171 171),Z2806⟩,⟨⟨Z626,(R Z4028 u90 90),Z626,Z626⟩,(R u94 Z1541 94),Z2335,(R u121 Z3036 121)⟩,⟨⟨Z808,Z4107,Z808,Z808⟩,Z1756,Z2463,Z3267⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,Z1054,Z2048,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R Z489 u90 90),Z3973,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 Z1254 57),Z2227,(R u56 Z2862 56)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4048,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,Z1583,Z2361,(R u57 Z3123 57)⟩,⟨⟨Z865,Z4129,Z865,Z865⟩,Z1818,(R u57 Z2490 57),Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477342 ok2477342)
