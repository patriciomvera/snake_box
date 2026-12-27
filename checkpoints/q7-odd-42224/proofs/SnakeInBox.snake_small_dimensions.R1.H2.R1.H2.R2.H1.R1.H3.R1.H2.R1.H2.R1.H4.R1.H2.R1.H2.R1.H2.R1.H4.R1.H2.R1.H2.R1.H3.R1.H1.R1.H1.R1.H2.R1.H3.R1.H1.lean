import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457980 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 5436448781) (lf 8855513644349823500462)) (node (node (lf 1433745) (lf 92369446043676) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 6376087579) (lf 208915598884972)) (node (node (lf 51129237069837) (lf 16644522042) (lf 51129237069837) (lf 51129237069837)) (lf 1116998273120764072) (lf 1153045214564843680) (lf 3244301)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 7449976939) (lf 3326271))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (lf 129205167055019) (lf 8707854109071898083468) (lf 132507192107185)) (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 62125695639569) (lf 68725987057693) (lf 115457101795695841518534718)) (node (node (lf 8117288054694580748428) (lf 13423370312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 1892455) (lf 3244315)) (node (lf 125905692565667) (lf 1630403) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 130304007577771) (lf 132505178579145) (lf 1007699)) (node (node (lf 15944596496389) (lf 116559775957036) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 123709890863261) (lf 141304358772929)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 9298023808193998979228) (lf 57731273498665) (lf 3326247)) (node (lf 10846892702916925472774) (lf 125908377182341) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 24740957888517) (lf 11543085080) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 6241820693) (lf 1135043460841767092)) (node (node (lf 1677893641) (lf 125356405981236) (lf 1677893641) (lf 1677893641)) (lf 169328347742228) (lf 17114587355) (lf 3260675)) (node (node (lf 123158188531856) (lf 16912449615) (lf 123158188531856) (lf 123158188531856)) (lf 17114341567) (lf 136904835915977) (lf 3309873)) (node (lf 10920688686960707141640) (lf 1044949476249747592) (lf 62129856897071) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 7315628109) (lf 1974385)) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (lf 62125695688749) (lf 14967070875) (lf 208915598770268)) (node (node (lf 10478164982626875768844) (lf 109964048269376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104751532957843482) (lf 6778806307) (lf 3244303)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728417) (lf 16040960235) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 1053944578930204834) (lf 909391) (lf 141303419347177)) (node (node (lf 14027202705) (lf 116559507521576) (lf 14027202705) (lf 14027202705)) (lf 91882494649641645491191824) (lf 68725718491165) (lf 140754602934462)) (node (node (lf 8117414157133615890572) (lf 15033983072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021037) (lf 108203214755541699262988326) (lf 3440925)) (node (lf 99517145063557) (lf 55530236715013) (lf 68726792429645) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 12482723847) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577765) (lf 132505178579089) (lf 679987)) (node (node (lf 46732801155093) (lf 16644407340) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 62129454227529) (lf 3457321)) (node (lf 127004935774371) (lf 12027628456416746422278) (lf 132507057627309) (lf 3490139))) (node (node (node (lf 9887797121271134789636) (lf 548888) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468967) (lf 120960574849172) (lf 17249018041)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 1564857) (lf 53332690051153) (lf 3350935)) (node (node (lf 3422855203) (lf 123159530176596) (lf 3422855203) (lf 3422855203)) (lf 140200551866543) (lf 132506789388457) (lf 3424565)) (node (lf 10920940892388331929608) (lf 876635) (lf 110620845065368920025317422) (lf 3457381)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 14832771277) (lf 13577312605488510992464)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 121506840682651) (lf 123158187999296) (lf 121506840682651) (lf 121506840682651)) (lf 104466222637226) (lf 57731139018789) (lf 3457297)) (node (node (lf 55528357404677) (lf 138553901154406) (lf 55528357404677) (lf 55528357404677)) (lf 9445602264933595480224) (lf 1941613) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (lf 59926672416811) (lf 1958095) (lf 9445818464107209818288)) (node (node (lf 3422773267) (lf 131952670539816) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 123709890977949) (lf 141304359002353)) (node (node (lf 4228112411) (lf 16107044931) (lf 4228112411) (lf 4228112411)) (lf 139101174472885) (lf 130857454854342) (lf 3244321)) (node (lf 125905692565637) (lf 97926681079912863791333380) (lf 110016382146554406048989228) (lf 3293521))) (node (node (node (lf 110510650499205) (lf 15301640199) (lf 110510650499205) (lf 110510650499205)) (lf 8707655931444491223180) (lf 132506252353681) (lf 2040021)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 69825498701915) (lf 9482770506747171700960)) (node (node (lf 87046200935750735069642768) (lf 14227767375) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705567) (lf 13282160193960348811304) (lf 3244331)) (node (lf 15503515811) (lf 57729796874309) (lf 9298240007368016167084) (lf 3211615))) (node (node (node (lf 112711552868493) (lf 14227767320) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 6510256153) (lf 8389615723)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 12986944728738600452128) (lf 3514795)) (node (node (lf 11476983971) (lf 16644735060) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 136905372803273) (lf 3359035)) (node (lf 128104447402149) (lf 1925325) (lf 140203907735787) (lf 3424615)))) (node (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (lf 102815948431523) (lf 13758931085) (lf 13577312605488242360368)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 68725718605853) (lf 14093884496544902529086)) (node (node (lf 88521223348365) (lf 16644571200) (lf 88521223348365) (lf 88521223348365)) (lf 104466155389082) (lf 13134550210374361710628) (lf 3424537)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 581699) (lf 59930565189677) (lf 3211591))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 11068532859376786292748) (lf 62128917192777) (lf 974947)) (node (node (lf 15944596496403) (lf 98967589650476) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 123709890928845) (lf 141304358969569)) (node (node (lf 18144022470681) (lf 16913031292) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 130857387475110) (lf 3227941)) (node (lf 8412526040113757855876) (lf 117111478853765) (lf 132507057873069) (lf 3342675))) (node (node (node (lf 109960827576452) (lf 16912449543) (lf 109960827576452) (lf 109960827576452)) (lf 1433647) (lf 1744981) (lf 2072757)) (node (node (lf 116558702747780) (lf 12080242740) (lf 116558702747780) (lf 116558702747780)) (lf 169328347856932) (lf 12913288357932668928030) (lf 3187075)) (node (node (lf 123708011454609) (lf 15435874383) (lf 123708011454609) (lf 123708011454609)) (lf 12953575611) (lf 128108608659625) (lf 3440941)) (node (lf 26940786663461) (lf 114912455614601) (lf 1957999) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 16107044888) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452267) (lf 1794139) (lf 8523833435)) (node (node (lf 14631010459) (lf 123157785346106) (lf 14631010459) (lf 14631010459)) (lf 16711688377) (lf 1153045214564942032) (lf 3227913)) (node (node (lf 29139809902627) (lf 126458870415456) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047604256) (lf 9150666052579048063176) (lf 3522875)) (node (lf 6789194545579406164104) (lf 1679437) (lf 140203773485287) (lf 3359083))))) (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 6241755205) (lf 9372026984762365821102)) (node (node (lf 13825851536) (lf 94568469331996) (lf 13825851536) (lf 13825851536)) (lf 1450033) (lf 104576584825608357357961242) (lf 208915598884956)) (node (node (lf 10477894764999764770828) (lf 138550948364346) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1531963) (lf 1153045214430625952) (lf 3326221)) (node (node (lf 24741763391493) (lf 126459138850916) (lf 24741763391493) (lf 24741763391493)) (lf 141300197744825) (lf 7315742763) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 663631) (lf 132507192074449)) (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 62126769446929) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 8117414157133615939732) (lf 14227767363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 108203214782563847118798918) (lf 3326235)) (node (lf 99517413531813) (lf 1613893) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 196615) (lf 40133852209157) (lf 40133852209157)) (lf 103915460059301) (lf 114912724066449) (lf 1007667)) (node (node (lf 29139004497941) (lf 123156845821996) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 62129454243913) (lf 3375401)) (node (lf 10847144907794593103878) (lf 8412634141899923931268) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 12080021528) (lf 42334217805837) (lf 42334217805837)) (lf 4228243499) (lf 12544200348022960848916) (lf 8523800679)) (node (node (lf 2214797321) (lf 126455917625396) (lf 2214797321) (lf 2214797321)) (lf 12148056213) (lf 1144037465621479630) (lf 3285391)) (node (node (lf 1335331) (lf 16913129596) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 136904835915945) (lf 3326257)) (node (lf 10920940892388331929636) (lf 1044949476249731208) (lf 69826572574767) (lf 3375461)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 6241755149) (lf 62129856946225)) (node (node (lf 5435957261) (lf 109961632350236) (lf 5435957261) (lf 5435957261)) (lf 35737416622121) (lf 122060556427418) (lf 17249050861)) (node (node (lf 88521223397525) (lf 12885549120) (lf 88521223397525) (lf 88521223397525)) (lf 11585104749883086422042) (lf 7181492323) (lf 3260687)) (node (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 7121298999747529801888) (lf 15906726059) (lf 3473729))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 1712335) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 105180088500219139439820828) (lf 1153061708313116862)) (node (node (lf 2214846491) (lf 15301640259) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 108203214782563297027211302) (lf 3490077)) (node (lf 125906229469349) (lf 55531042086981) (lf 68726792429613) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 130304812884133) (lf 132506252353737) (lf 13651140118577370775602)) (node (node (lf 29139004465157) (lf 138550008840236) (lf 29139004465157) (lf 29139004465157)) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 141303956250817)) (node (node (lf 35736342700049) (lf 16644636744) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956079) (lf 62129454227497) (lf 3522857)) (node (lf 11745435815) (lf 15503794375) (lf 130307497500845) (lf 3244381))) (node (node (node (lf 86321394720901) (lf 1597464) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 1827015) (lf 16712016057)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (lf 1515687) (lf 6510338129) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 125358553464916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325167) (lf 136904835899593) (lf 3473717)) (node (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 96218878664867) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 53332555816989) (lf 2089087)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (lf 104466222637210) (lf 59930162274341) (lf 3358995)) (node (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 9445602264933327044768) (lf 62129722712165) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 59926672416781) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 5570256915) (lf 16644374568) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 139103053766869) (lf 141304359002337)) (node (node (lf 6375596059) (lf 2031683) (lf 6375596059) (lf 6375596059)) (lf 106115557073053) (lf 130857454854310) (lf 3277089)) (node (lf 8412526040113757855906) (lf 117111747322053) (lf 110016824868412175078228012) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 15435874311) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488486540) (lf 6107603027) (lf 2039989)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 3959840803) (lf 53332690034719) (lf 9482770506746634698944)) (node (node (lf 106113677893777) (lf 14228774996) (lf 106113677893777) (lf 106113677893777)) (lf 11732417495893935505438) (lf 132506789404901) (lf 3309867)) (node (lf 15503581351) (lf 5436416009) (lf 8855504637150434525356) (lf 3244383))) (node (node (node (lf 95118293049477) (lf 15033171992) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 5704851481) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 12482895930) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 141302345490653) (lf 3522821)) (node (node (lf 93469629776035) (lf 138552693194836) (lf 93469629776035) (lf 93469629776035)) (lf 1441187619047604256) (lf 136905372803241) (lf 3391803)) (node (lf 128104447402121) (lf 1794243) (lf 140203907735783) (lf 3457383)))) (node (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 129204227498147) (lf 15906611405) (lf 13577312604388730732592)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (lf 62125695672337) (lf 68725987057749) (lf 14093884496544902398014)) (node (node (lf 121506840682637) (lf 138551351017536) (lf 121506840682637) (lf 121506840682637)) (lf 106115557187765) (lf 13134568224772871192612) (lf 3490073)) (node (node (lf 99517145063587) (lf 16913465468) (lf 99517145063587) (lf 99517145063587)) (lf 680003) (lf 68726792478765) (lf 3227975))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 11068532857727317475340) (lf 62128917192721) (lf 974931)) (node (node (lf 29138736029715) (lf 102266124582956) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 139103322218709) (lf 141304358969537)) (node (node (lf 35736342749213) (lf 17046683715) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 1908841) (lf 3211559)) (node (lf 1368103) (lf 125907571875973) (lf 130307900350637) (lf 3375445))) (node (node (node (lf 109962438189188) (lf 17046683655) (lf 109962438189188) (lf 109962438189188)) (lf 3288719403) (lf 6241820755) (lf 1876181)) (node (node (lf 116560313417877) (lf 13893009460) (lf 116560313417877) (lf 116560313417877)) (lf 169328347856916) (lf 15101321435) (lf 3195139)) (node (node (lf 105563922071696) (lf 16107044943) (lf 105563922071696) (lf 105563922071696)) (lf 106115691405487) (lf 136905372803303) (lf 3457325)) (node (lf 26940786663433) (lf 1044949476249747652) (lf 62129856929895) (lf 3342687))) (node (node (node (lf 253969) (lf 2031640) (lf 253969) (lf 253969)) (lf 12819226791) (lf 6376104027) (lf 8523833403)) (node (node (lf 14631256219) (lf 125356808634426) (lf 14631256219) (lf 14631256219)) (lf 16711622825) (lf 1013431976714698912) (lf 3326217)) (node (node (lf 55528088969251) (lf 131956428636256) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047604256) (lf 8855486620552901755048) (lf 3244351)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 140203773485231) (lf 3457387))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 7315497029) (lf 9372026984762097385646)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 10478164982626875818004) (lf 139650460008506) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104751532957909034) (lf 6913040483) (lf 3162383)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744817) (lf 7449960491) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 837765199746654370) (lf 647239) (lf 132507192074417)) (node (node (lf 11879587985) (lf 109962437656616) (lf 11879587985) (lf 11879587985)) (lf 91880723694654925561987088) (lf 51132995575837) (lf 140754603065566)) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 108203214782563847118798886) (lf 3375389)) (node (lf 95119098552453) (lf 55530505183301) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 11274616839) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125925) (lf 132506252353741) (lf 811091)) (node (node (lf 46731190542357) (lf 125355869110316) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 121510330736797) (lf 141304224686273)) (node (node (lf 53328528777241) (lf 125357748158536) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244527) (lf 62129454243881) (lf 3408169)) (node (lf 96218610196643) (lf 8412670172895966150788) (lf 139104396091597) (lf 3227993))) (node (node (node (lf 9887797112474236461060) (lf 12482723864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 14832804037) (lf 205617131085926)) (node (node (lf 1261025489527668744) (lf 131953475846196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163456660) (lf 1843297) (lf 3293443)) (node (node (lf 2617548835) (lf 17046683727) (lf 2617548835) (lf 2617548835)) (lf 12819325103) (lf 128108608430249) (lf 3375413)) (node (lf 89464347790445215167578120) (lf 745549) (lf 69826438324327) (lf 3391845)))) (node (node (node (node (lf 13020446852) (lf 3408241) (lf 13020446852) (lf 13020446852)) (lf 10994520702001000833058) (lf 7315496973) (lf 62129856913457)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 1810525) (lf 16980484317)) (node (node (lf 88521223397517) (lf 13893107776) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124557991190806554) (lf 6913024035) (lf 3293455)) (node (node (lf 29140078338053) (lf 131956831289446) (lf 29140078338053) (lf 29140078338053)) (lf 9445602264933595545776) (lf 16040943787) (lf 3506497))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1695943) (lf 9445818464107210014896)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 123709890978005) (lf 140203706269886)) (node (node (lf 4228128799) (lf 15302418532) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 131407277777095) (lf 3522845)) (node (lf 125905424130181) (lf 55531042021381) (lf 59930162339885) (lf 3211601))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6936768500368374268044) (lf 123709085524113) (lf 2072825)) (node (node (lf 46731190509573) (lf 139649520484396) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 9298154428528259072156) (lf 141303956119745)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 57731139051561) (lf 3162411)) (node (lf 127005338443943) (lf 1035941177416278210) (lf 139104127393965) (lf 3277149))) (node (node (node (lf 95117487743109) (lf 13422362648) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 1818822) (lf 140754200363192)) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (lf 1564839) (lf 6510338081) (lf 3457285)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689390) (lf 136904835899561) (lf 3506485)) (node (lf 97318121824421) (lf 1679555) (lf 110621361574202983892762670) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 102816082665643) (lf 14832738501) (lf 111225344864161882050265136)) (node (node (lf 5436088337) (lf 16644276252) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 68725718605909) (lf 69826438225983)) (node (node (lf 121506572230805) (lf 126456722931776) (lf 121506572230805) (lf 121506572230805)) (lf 855787295844155546) (lf 13134568226422340206660) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 16644964464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602263833815416992) (lf 68727060930667) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532859376786292772) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 10109185075051814354963) (lf 138549740404776) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 132504104607919) (lf 121510733455517) (lf 141304359002305)) (node (node (lf 6375858207) (lf 2031811) (lf 6375858207) (lf 6375858207)) (lf 139101174472877) (lf 127558852591782) (lf 3359011)) (node (lf 8412526037914533249156) (lf 112713432342661) (lf 132507057873125) (lf 3227987))) (node (node (node (lf 110512261177481) (lf 16107044871) (lf 110512261177481) (lf 110512261177481)) (lf 8707709974640019669132) (lf 5704933395) (lf 2072805)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (lf 3959840787) (lf 69825498701855) (lf 9482761497348356702400)) (node (node (lf 123705863938193) (lf 15033172047) (lf 123705863938193) (lf 123705863938193)) (lf 11732696719620923834398) (lf 136904835916005) (lf 3326251)) (node (lf 1035923583082487970) (lf 114912455614661) (lf 9298226494919463764140) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 15301640216) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 6510157849) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 13893058618) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711622837) (lf 123710025212065) (lf 3547567)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 175926223028272) (lf 132506789159081) (lf 3440955)) (node (lf 97318121808009) (lf 1925339) (lf 132507192058031) (lf 3539303)))) (node (node (node (node (lf 4630814725) (lf 3228023) (lf 4630814725) (lf 4630814725)) (lf 129205167038635) (lf 14832738445) (lf 132507192107241)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 53332555767837) (lf 14093884496544365527102)) (node (node (lf 121508719763613) (lf 139650862661696) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187757) (lf 13134568226422339960868) (lf 3522841)) (node (node (lf 125905424130211) (lf 17047683198) (lf 125905424130211) (lf 125905424130211)) (lf 811075) (lf 68727060930661) (lf 3342663))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 11068532859376786243596) (lf 101553310987325458780586000) (lf 974899)) (node (node (lf 29139004465171) (lf 105564659515436) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 123709890928797) (lf 141304358904033)) (node (node (lf 35736342749209) (lf 17047249022) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697948) (lf 62129454243941) (lf 3227943)) (node (lf 56627600613411) (lf 117111747289221) (lf 139104127639725) (lf 3391829))) (node (node (node (lf 1155085) (lf 10469212184) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 5704933445) (lf 1876149)) (node (node (lf 116560313360516) (lf 116560312827956) (lf 116560313360516) (lf 116560313360516)) (lf 1387137825643986964) (lf 140202833862875) (lf 3227907)) (node (node (lf 123156108116112) (lf 2031695) (lf 123156108116112) (lf 123156108116112)) (lf 140200686117051) (lf 132506789404873) (lf 3522861)) (node (lf 57727649128487) (lf 936859236700815496) (lf 69826572574827) (lf 3408225))) (node (node (node (lf 385041) (lf 16912449560) (lf 385041) (lf 385041)) (lf 16040452263) (lf 6241869907) (lf 2072701)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 1153045214564941984) (lf 3178765)) (node (node (lf 29140078338083) (lf 16644833376) (lf 29140078338083) (lf 29140078338083)) (lf 175926222913568) (lf 9150666052578913616040) (lf 3277119)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 140203773452463) (lf 3539307))))) (node (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 5167947789) (lf 9372022478413690945710)) (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 10478164982626875817996) (lf 13087801408) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11585104751532957909018) (lf 7181475939) (lf 3211535)) (node (node (lf 29139809902597) (lf 16644866148) (lf 29139809902597) (lf 29139809902597)) (lf 141300197744801) (lf 109412288176133265261609002) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 778319) (lf 141303419363505)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 91882494582086001678942224) (lf 68725718556701) (lf 140754603065534)) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399599773) (lf 108202919607636519910162470) (lf 3391773)) (node (lf 125905692598437) (lf 55531042054213) (lf 62129722466349) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 12080021511) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884139) (lf 123709085556881) (lf 811059)) (node (node (lf 29138736029701) (lf 131952938975276) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 139103053652125) (lf 141304224555201)) (node (node (lf 35736342732817) (lf 126457259802696) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244511) (lf 57731273269289) (lf 3424553)) (node (lf 11342766243) (lf 1630279) (lf 139104396091565) (lf 3359067))) (node (node (node (lf 9887797121270329483268) (lf 12885426200) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 14295802005) (lf 17249018089)) (node (node (lf 1269787) (lf 16644472884) (lf 1269787) (lf 1269787)) (lf 12819308711) (lf 6510338141) (lf 3326211)) (node (node (lf 2885984291) (lf 17047347326) (lf 2885984291) (lf 2885984291)) (lf 17114325179) (lf 132506789388489) (lf 3391797)) (node (lf 10920940888539839889416) (lf 876621) (lf 69826438291503) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 14027432133) (lf 62129722499121)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 53332555817045) (lf 16980484285)) (node (node (lf 103914654638235) (lf 116561118134336) (lf 103914654638235) (lf 103914654638235)) (lf 105015911211163) (lf 1876069) (lf 3326223)) (node (node (lf 55528894341157) (lf 16644882534) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545760) (lf 130857723322538) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 26941055131685) (lf 1827023) (lf 8892402629997261095088)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 139103322218715) (lf 141304359002361)) (node (node (lf 6375612447) (lf 15435874371) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 131407277777063) (lf 3178785)) (node (lf 99517413499013) (lf 97926090784102505085681668) (lf 68726792233005) (lf 3244369))) (node (node (node (lf 92918464454789) (lf 15033171975) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488486564) (lf 132505178546321) (lf 2040037)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 1826911) (lf 141303419248833)) (node (node (lf 53330676293649) (lf 139651399532616) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705583) (lf 62129453998121) (lf 3195179)) (node (lf 15503532199) (lf 1646665) (lf 9298240007368016167116) (lf 3342685))) (node (node (node (lf 95118293082253) (lf 647192) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 6510256201) (lf 8523849851)) (node (node (lf 50029859659795) (lf 12482797626) (lf 50029859659795) (lf 50029859659795)) (lf 12752191654) (lf 6510223393) (lf 3482023)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 128108474212521) (lf 3522869)) (node (lf 92919941079177) (lf 1794253) (lf 132507192090855) (lf 3408231)))) (node (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (lf 129204361732267) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 51133398294557) (lf 14093884496544902529118)) (node (node (lf 121508719730843) (lf 131954281152576) (lf 121508719730843) (lf 121508719730843)) (lf 103366643761306) (lf 13134568226422340206628) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 138554572243056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 565315) (lf 68726792478821) (lf 3342661))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (lf 90673421184014633310388236) (lf 62127843418129) (lf 1007735)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 139103053766813) (lf 141304358969585)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 1071984270166769830) (lf 3178789)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 139104396091627) (lf 3277139))) (node (node (node (lf 92368641532036) (lf 2031623) (lf 92368641532036) (lf 92368641532036)) (lf 8707709976289488437388) (lf 12470404363979179180050) (lf 2072789)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 12913153249393756454942) (lf 3162371)) (node (node (lf 123708011454621) (lf 15301640271) (lf 123708011454621) (lf 123708011454621)) (lf 11732696719070832476190) (lf 128108608659657) (lf 3391789)) (node (lf 1384489) (lf 128107132035271) (lf 9298240007367613317292) (lf 3293535))) (node (node (node (lf 918820095555379332) (lf 15435874328) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 189122443116616) (lf 8523833451)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 141302345490641) (lf 3211529)) (node (node (lf 24741763391523) (lf 125359358771296) (lf 24741763391523) (lf 24741763391523)) (lf 175926223028256) (lf 136904835670185) (lf 3506491)) (node (lf 128105521160329) (lf 1053962173398220994) (lf 140203907735727) (lf 3211625)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082649251) (lf 15906480269) (lf 141303419363565)) (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 62126769446953) (lf 68725987057741) (lf 14093884494345342271550)) (node (node (lf 6936696433977169445004) (lf 13422362691) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 1062977070777794724) (lf 3195163)) (node (node (lf 99517413499043) (lf 139654889193596) (lf 99517413499043) (lf 99517413499043)) (lf 1614019) (lf 62129722662989) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (lf 97318390292645) (lf 123709085556937) (lf 1007715)) (node (node (lf 46732801122323) (lf 109962706092076) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 139103322218701) (lf 141304358904001)) (node (node (lf 53330676293663) (lf 13422420040) (lf 53330676293663) (lf 53330676293663)) (lf 9298010295745849426076) (lf 57731273498697) (lf 3309863)) (node (lf 56628003282983) (lf 125907840311429) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 11274616856) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 6241820741) (lf 1745077)) (node (node (lf 2214797333) (lf 123157382692916) (lf 2214797333) (lf 2214797333)) (lf 1387137825643986964) (lf 17114603743) (lf 3252619)) (node (node (lf 123158188531868) (lf 2031823) (lf 123158188531868) (lf 123158188531868)) (lf 12953575599) (lf 132506789404841) (lf 3178801)) (node (lf 26940786647049) (lf 1044945627757707400) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 17046683672) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 6241869851) (lf 1711436586065690716)) (node (node (lf 15944730714125) (lf 131953878499386) (lf 15944730714125) (lf 15944730714125)) (lf 136902151184553) (lf 9445746397716005126304) (lf 3195149)) (node (node (lf 55528894275619) (lf 138553498501216) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421857) (lf 1925227) (lf 3309887)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 9372026984762366017742) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p2457980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3620d84c8967f121c18949e3889e278a599cb33167d0f161cf83c496970c741ae8390899b03f42664b498be216e43184b4785ba1d240f14b45886210b429b4b4384f20c625a0c1cb05dd1da63378768967f18cc31a841b0b120fda552c56515492cf620a841107b527e62ec89f896770d7c0414b3995ea1bac16c4b37831e06044564b3589be11b2599c39f07420f6a598c6c106c2299a597c82f0d052cb6067885c965727741c74b29858628aa593c36b01052c9605b82da935f0fc44d74b199632146a215c431085618ca591c6390a2d2c8618f8312963f16ac2d28984963b0fd426441cd839a17f42994b1b8ed20b6a543c5f30d491da63b48a870d052c661d183e2962f16341134b158332086412641c98332072410c8172962707342fa853296230b1c587c05504012c362f9855d0a652c2e337869a8daf209436b80048f2b207c3ca4b09839e14cc35182ee8df3207c37c4b07813e008c02b4b05856e0e32378c3a70de12c0e336864d0da52c0633a8aff89421a0a17ec2fd05c91ea63d483ea95fb0b6c3b3c76701c92bee0c4854b03d51f9641687e4896712cc2454af9897a11a257bc35905dd2bd632186470d0e2bce3f4851695e315c43364ad7874e2b5a516cab70e9328b43a44aef837a14a2576c68115d7281430d4ae9871628f615e82ad01050a96152875f8ebe01fa519c7e90a29208e33f87e9947a1fa238dca330e351c762ce86808e33208c38c46f58dea1c72383c70700fd2b9e282852295cb26dc16f46ef8dde1d22571c1bb05dd1eae03f87ab104a1c12570c2f315bf073c1774add938207aa3a3c8230e8d27064e087468f471e8c1f54adb82860dda56cc51d144e1d1256bc5050a292b561d385490a392b4e01e81ea959f06ec5674ad1853e0df2567c34305dd2b362ba86348f9b071c1774183830607aa3d2c7cd0dc70fac37187a4959701d412b4ac984ea05c41154ac78fc21c6a562c2710142020a375c7690ed61bac377882f0fd22b0e343863f0a2d2b0616689e4957f0f2c2ab853494ab29543404abd8ab207ea415c9c906e91f963f2882b1577145c31f86809417190c31e8a0a957305345038680956f032417041b986b20c4a0d9c1b3000e06e255ac48701f12ace03f835715631c2c403877c955f02940414aad89b613e2555c9dd0a052aa626d846c954f04dc1bb49ef951a27bc3b84837906e20e43b242b38566020a552c3cb13ed2a8e2f98aa1879614c254fc1cf0a652a7616482b501052a6e228808295330f2c2364a97814a09cc041479f87621e7c41287928db31b643cf83ea952b0b3416c4a938a0a145a548c2a3151f10ec30d4a8d8cde1a02545c2cd05be2a264eb8680950f208c417469f8b12180c13f8279062100860fe80210136016234ec69f0c6e1a72542c67b06092a0e31e86430d352a060378a7494ff18fc3218a7d8a3229ee4db82d8947f239c0c489868f8717dc15986328de3126c37882df0c8619243418463105e1efe41187be8de31da43b686eb0de220bc3e18a3e94f30adc5304a778c861a0a53ac08314d708545354a7388a612542314a718bbe1842537c7a107d529b6191831294d70d94188472b8de21caa534c6b314cf137c3544a65833205ca531c3cb11c529860cc81f894bf086418b4a5d86b6020a52dc65913350de61a1837894b310fc2814a57890211fc2784a558d36294e4ff882894a30d8c0414a4f833a07fa526ca1906f91c9e416872694970df4524ca1905c1291e15d85c70c69291615d8202948719bc2d58680948319d43414a3f88c61904341475b847a1d6c3404a3d902620c20e2c199055607140fe4a3b86c21a9a51cc00d146f0e7c1d083de946b26dc28c47c18fd2204c3e04a338fc220ca518c271010528be15881cb040128b6377876a8e5b1bd4396475b9062204c3ad4a2b8562020a514c80d144f20b43f2440f87c20f7c20783c4944b12840844a23894e1a1a510c3cb0a69287e413871e8eaf20b43ab4a1d8ed2208c3ac4a1b94360adc15d8916943722f416288c69433269c3c34a17834e07e250ac8270e9d2496492800c9427112c1f04a1192a6020a507c44b0a051f9e41187e6941b25a44ba86b912e1282e5008374941301fc1f58707104e1e82503c9c906f91f7e3f087de940b271c4064a0393fe202a500c69913eb27d441b47f190461fc24ffc839106d27f62ac853293f7050c1be49f9899e1a5a4fbc1cf0a6927d641c878493e70b6c3b7c6f50edd1d9e3b3882d0e2d27c61b086a8902f192c341881713df20e441449ed894e1a0a4f5c175040527a640b864a93cf01bc12b470f8f3a1ba603f86e90e1d27960c082d893c701bc05549e1831e0b624efc153010527760ac808293b7062416c49d9859a1a1c16d89d7935a20ba4eac6f10f85274e16682da93a3095c129816f045527360a689cc939f27241bb49cd86ee272e34189c98f0e271e416882a938b114427f49c38fc61fb641c87ec9383208c3c449bf8212041403080eb01d226f6002807f0db6209c38349bb8212041403380eb0e021b7e00286dd8dbe1b724dcc517136f1dac4dac8130fd126ce1b9878f8dea1e3a3dec82d0f7926c600283eb0dba207c3d149af87ea13324d6c6eb0ed126ae33a8680935311441638632934f20b43b3475f8e0a20943af49a5864e0c3c12949a382aa020a4d0c29906e9) (q (ReplayFast.packedGroup 6 0x7a2615c585041d30a602281c303d1309e03a842098032f8c600859f0f8d1eae3d5843c8ffb258c00580090ff930960a6837698470d24610c29f06e926f64a989bc983f1dbc0c48ab685270a4c0f54c1d83ee1e8a0bdc17b0a2d306e16782d1030e306636f8bc4982f03f406c4c1582da0bba609c78f06e9304621184290c310ec63d486d90dce1e4c169881307611cee39d81c2981f04f41a38376981b0a2c1a2837498171f4426b4c098e1624f2247c453091e13442414c07825a04bc34d4c058852109c34b439b87360e744f44c038cf60d3c2f1869898032f8c28e83ab0f8d2ffe32688b297fb03245e74bd5866a2f525fdc47312992fe61668a8a97ef11c44bf4bf58c9e26225f9c73d03852fc62ef86630d2d2fbe43d8bed88e225c25f5c3cb0a712fa60d881a10ff12f9e06e812897cb11c44be4be38b26141c28b4be1874610825efc4e10d492f76501861297b7286416c49bd801226f256dc34915b52f662ec86a6824303ec0904bd785f22f5651e839497a7158428288fc921b1e5438047f3921a1fca5e8c8ff0ae223c25e7c9d306922f2a5a7c181169d2f3652689d2979728641bb4bc98f3607dc1e482dd0a461ed43b54bc78302292a5e2c34b069a1bb25e1c5050a82145a5e0c9b50a312e763f5851891b7236c5ce4bbf830a145a5dec14d0286223a5ddca290c252ee6271846c976f19ec5d74bb58a6214d413e860297670e9c28c4bb18cf60d244fac37513ea2ebe33185df0d312eb62b08532975719544c34ba9866a2e9e2e386909273002449c4ba589a213545044ba38096153c0f54ba1825201cc3fc450d841214340b54b9f8526017c11e4b9d801600243f047f3801600243f94b33879615842984b2181a61fe2545c0c905b52a060028a758ea6083a537c29106e926f60058924927b1f5426b493980161fe249ac207137924b632689298ca623a2490c2950c35241e0c281ea91ab17e4298486b894205240824839914e228c4de482d864e01bc126482788a21af42814825851e16545044821864e279a40fc3670631207607b8b2083ef0b3c16886de83e707cc0fb82ee90370d9c1884819809e02aa409c50913d12046456859d1161201e3448681093212a433887a28e6f254c10c821d001224920cbc6d70dbe1cdc3d185a9032d200e129824d0b72170c005800903691ffe1938a748c3f19d454543f784fe187a1e6c42d07990f2621283990791002e00583f6801300241fb400d925200323fec93900191fee435800c8ff324d400647f3920e00323f0c8d500191f66496800c8faf24f40064783924200321f9c3f300190e861d0800c87db0fb4006439f873e0032373c7830dcd1e063c187808ec71e0c3b147558f061d523a0c7830e811c8e3c187228e071e0c38146fb8f061bea1f5c7d907d501fe3ec807e800b1f6400247b18fb21ec23e4c7d90fad1b8640386e08ccb207c3324457903e115a3e2c81f0f891cf640f873c8e73207c39c479b903e1e6a3e3c82714dd1b6e41386da8f73209c3ff46ff904e1bfa379c8250de51e4641288028e9b20943a6401f8f22007a3a5c7910e951d763c8875c8e6b20b439a470d8fc21c32388c8130e21026640980988dcb204c37247b7902620423dac8130fe5161e41c8586890720e4241416b907205aa05ac8390169199640e86648f4f2084332464b9036192a39ac8190c95161e3fc85868e271ff42c347118ff6161a241c7c709051c363e4848288af1ed422b47098f72115a382c7b708ad0fae3d383ea82d71cd40b540b58e2602d204cc711013101fe386807e8de71c1403f46ed8e1201fa00fc6f3003d1b96376801e800b1b9400246e18dc20012373c6e70009187e35185890c3e180a215c42b16651e8621487a0946f0c9c540469f88621a7a207ca37081d2c861ac8b20962315d45884a2f85ee28ba0e1c0390385070601c81c088af0e6c22b45eb885217aa1d8c397076117a621485e88bdb10a42f644d7884e135a1d7c397075d013601b804c879300ec1e4443d884610f226cc42709b12c4e2af8b1297370d9c3564b178d922bc254bc431152d1806218860089c710bc27143c3873e0f0a2ffc4310bfd180e21886028c0b10c430246078862181a1e6c3a107992ad613c8b16822b045455a4b9986c21afc1c94b978bbe2e5628285249727137c27e4b9186b20e2a385c70b00fd2c6e2538b1a971f00a40554ab185a20b3c0c386de85431a64309828d0d2e184c09a82a115620d4a5c6c48901f51b6e36d80049717013c0fc47738ee620b441d4b899482039c41a83070ef31e443bc4b87860e1d943b8c8390ee128c60528a30970b191c28b4b83805e03725c0c4df089613e25bfc413015527a641c89e896fb0864188421b843605ca5bdc0f30dbb001436e872096f3113427d47a187d617a43d0882710092dde34b874f899e11b238fc8270e3e1d3c0798003041d2dd624286a8883b106c20e825296e71a0c5b8c9d705c12dbe26f86ac96db17dc3184b6b8d7a299a5b4c1a503f12d9e1938b65843a0c425b1c85f031221d25b0c18913092d7e1558b5d8572020a157c2c1055e020a5adc5c30a3d2d6616484510c612d5e07c831296ab069c12b472f80fe1c14412872e96a717e43534b1b819e2c6a5a8c66f0d051e7e3cf83ea95632ac403f470b900e1c2a4f1c2bf02a6278a5a7c1891189) (ReplayFast.packedGroup 6 0x144432788fb0cda193448188ff0b3a33cc44f818906f22f4c47c87e7105e3332679c64d1206144432788fb0b3a23f4336853b0aee23c41e68ad70fce20bc6668a8d11f22cd44824ca38a2223b4651890506c2299c47c847110c9328e288864f11f619b432689031946156c2b188ff113e16740c48bd319e31f9c65ac82f1519328e288864f11f619b429d864d120623f42828cef11fe167465a87e319462b5c44f857711e133be288866d0ae223c42398864996b27fc3f688fd0cc61934481866f0bbe1a5c65a874e94ff062428e8a7f191533b60c482e099d7152c0c481e299d30d2c1a68a088bc315142f0861899cb16546724ce7851e20945048ce58ce21a02671c5e30bba2822670c9ff1615337e2cb8a088d471a8c13f836c99bb315c2cb8a8c95db16742a48aec99b70b6c55882e099a72a343418c3b0b2a334624a8c56945b28b464a45118a222192573c53d0cc6177c5734b978a7a2e5a288ccd111fe193448185110b3a2dde32788fa8a23334447f864d1206212447788f316ee1a244148835105e20c44ff878f0ede1efc3db864f11f6194432988f7119e11c4064847311f21b3435c88ed120a0b843378a8b032618f432481f708c61ebc28883ab19a60a8c1478cdc99a70df430d814b08792b460a68ad096ef334c5bb88ec99a71b346694b7799a223fc5bb88ba99a31b246684b778c9a240c42488ef11e6182466886b9120a19bc5468829106a20bc66c89ff0ede1f9c44f8b770c9e23ec32888f708e6117c5458ab7092a128c4788647059e0b440c985150dbe14f43d188fd0afe0f2c5da4b778c9a240c33785770ac60f3447e86630bbe2dda668ccd111f13366414883513fe1e3c3b78c4118aa33640c3817919b60b6c31e81f719bb1bb45e28c0706ed336e05d80df0dbe335a66cc2e105b2031c06f81f719af2f141bb4cd5934e0b82669c8f910ca334623888f486f3141414f853b06f21f9c6514ccf8bbe323a1bcc789105e203c309861b0bb2177c21989050d721a2424685030d4e04dc1bc4ccd8ca223dc664c49b0d11328e28b81891177194c4674887891a112c39184f9099e22ec44384a711eb194447b48bb91ea268c664863305660abc518826f113e22ec29988fd0a82332c3378ca2999714146464cc98bb217d42fb88fd120a19bc3318697198f20ec4e38a8c998b16442ce88ff089615c439187bb8c562a5c31a45138c9627a43b787bb10520b7c23185130d0d330e51e838c998332bc6124cbf975e18fc29146f38de632f637e8064997319dc65c4cbb86960a3c1bd4cb98cf2282265bc6790d2d32d647e853b078e0f34291856b0a0a23ea659c263156532c631a862b04e6181a5e1c189178532be50c82da995b16843094cab829a0dea515ccab167628ac1c64cab82a60b0c1ca4ca9852a2e8a653ca1915152f4e29d8ad50a2e2f4c4784ca5831e0b82651c6a7120932864f48764993f04c45594c9d8f121c640724c95853e2e8a56ecadd06f91a163428a050c2d0c6618c8311063e03e209fc13f06ed2cae4e4868093bb1104210460b84ea05c411342b3858e0aca2bdc57b116a15dc5fd457b8cce2fd42bd89910ac22fea2bdc50f03ae32544cb8bf70a761484305857a92c704dc27e460b993a0eac1d68505018a258442c860b05ea0be4474891b0312050c14f8ab70eda1dac4d6872b0dde26d43c48afb03c6145c1b98045037e168422f8105021204c403386ff0e0d182e062892d0312182c48d8143053e2adc3b589ad0dde1e240f18acf06e5182e49681890a0a258c17087650ed61fb44ff89b50a2e16844658b2b12060b34305834306c20d7c59d899f13ba11342ef86630cf61a8426785008c17258c17781bb168e0a0c30583930a4a2774331827d1476267a595c359063a29ac5954c9d8a0a031449681890a32326e3f58c998ede0b8264bc9b7156d32562b88bfa8e1f149429181bf0e1e0f22649c44b07c531ae2cc8c6a992317dc26f89dd0a01281e5038688991f2a345028612989b16740c48ab70ed6269c4d687b70f0e20bc6264c8d98fe16ac645c9b510621a02644c681140a1842643c59d0312321634089d705b1320e5fc8c8193ae290263fc5ab177d1c8e3648a0e81e70c14183858301e61c8c3d44c7d8b4a0a5457649fb853e27ea09cc0e90272041263dc3cb0a6214d45dc827d07ea180a63cc8d70ac2238a4e6c49b139931de3678a0e98eb17643154c7387760e7a621c955188531c61e5894298df0a4455c49e7857a279a626c29f189a184a62bcc4118ad31b61fd87a298d7141c5df4c69899e2c2a633c4df120904ae1a3812b06ed1cd616a84550e6909a6134826103c5319633a89ec825704ac1834c638386079a630c5f10d49317e57181e298bb1e8c28486de98b70a4462cc14d06f9315e62a8a09027a0d341bb4c5585160d2c1ba4c53942a1c1a628c55d189f07442994c4d98821a04344837d06ea19c433984a3027a09ac5044c37986e0e2a625c29d14112006109824e85531d8415445b18b620fac4004c498cba25da623c30b060a04c40794c4590aa24c45044c43909e249c5044c41853a30fe0a5837c987b26144bb86bd13151e963d284aa9877128c2d1867e82f714240bd4c3984260a0261bc9e7167530d61788a9d0729060e02081829867052c3764c31879214a2617c041031607aa616c1eb02ca))) (q (q (ReplayFast.packedGroup 6 0x32422ebc563153d17462e883f10bad0ec61cb83b0854330141504ce78546339a693c2f71b1d338e69e808299231b3c6484865866621925d2c42919c5109e2138ba494570bdc51548878a8a221a3c9c3970f2531164ad8c449073211441c430d85a60c322f0c5591a4d016617b8058851b0a342f04cff8b9233fa5e9c57117a51436169850c96d30ae45b44ad78a7e2b5a6a0c56f1abd0fde17d83f6891f19e424749e78666279a67ecd531a812ea62ae8cfc92bf1b145d4493992be24e2186c67504120c326ccc37506fa0d140a786ec92cf259c0048d989b4f05c40ea4da588e226026d1c215062136863a482d89b3f15cc364866c9b3b275c3444d9b8752064c28c4d9992ce002c3eb4d978f120dea6cac59d14fd26be30083cd089a140427c8155135d090e2f98451079a140427c80a5085508fe282853f0a2d00960368033004a090c11f8245062602ac210811101f1364e23583dc9b2302540498616986f0ccc61b4d8f92be15bc0418d63858634aa5c5c0d50ff12da60d28b8a94f30adc4af8a790ff2014c5b44a798f9a358c53c4a2f9ada07ec0cc87f8907b1684144861285631fc441e8bb680b328bc0e582b100b200940fd4a298b4236245148a7080b3020402c8a2e9b1b072c1b282ee9b170cdc263869098f7158463d4d89831e16846a44b05866a2c126c3c2c3009e080a6c2ca53176d2ece29f85051765360e68d89029b0315cc3364d7f9386148a572c5a1031e2b946a44d7d84a20cfa6bdc36714cd35e60c782de9aef14b43524d758c6e1a026b9c65110e135c60e5836b05dd35be2ce8c8b1a9535b60fd8025040135ae15c804f034a080a6b4c6b90cd9359e15c88209acb16945464d6380aa2cea351c1cf0a661a8c1774d618cc6177c2ce853d199a184c1a1880b05de1fb40dd8d3493f30f2c55089f908d9179e331834b0bce1a626afc053035a080a666c66f0b3a33326aec57718cd356e2ce8c8e9ab3105c1e24d578b3a33c46a54d55863e277c1c54d439a86247435b89169aa71b2436689169aa3263436589149a9f0d641c64d4d8aee1aec3364d4b8b3a3526282853d0a2d2cb659682de9a7f16743378d3e9a8f198c5cb4d458aee19b26a1c6bb0d9626626a0c9110d9625ea69fc67f1a73198c69c4d3d886210bc3524d3b8b12181a69cc5df1a6f20a43f68d358a0a14f42924d338ca2194c46e4d2b80aa080a5e5c027078913de1e58aa108da14d45da843104fa13dc1f8808307c20f6c02883c4968b2f2c17046f188e625a21fbc563039e2d1429982ef04fe020c0ff817507ed07fe0fd80a103fd0fde2b181cf0ca6193c4fb82ef0a6609fc5a280830cda2c241a186510c9a0fdc1bc83590de20ae40e481fb040200941d046f1868234ac30186c90c4e2c44100803d0de22174447888d1112226444b866f13991bc637888df11ba34be23888628de334b469786f1028a1d9a378c87110da21d4378887c9a5f21cc48881430ecd34ae1fa858d110703e418b43f78606073c17785630a6609fc5a280830c9e194c328864d16120fdc35186cd0d960e041c286030402163402a809b04a6220c6958d33059a34ba699c8dd10c634c623988d69a5f34b416f89ad105e2c044b9846f1299220e42e888d110a224c44188970192169430f4d2d819e030c4384d2b90e6230c4bf897711be25ec06185a10c3d2d761388b5c9a5319bc57f4d27835a06741d085349a4b11bc4364d23934e271c16c86430d0d34864af85c50b6e24e229bc5650a6d09ee13b827b02e5347e35f8361071934760c482d101760b7268dc6710b2e1a0268cc6450a2931762838c5c9a2f2bcc5214a9389322a4a68ac18f0b560b64689c6430d011e4e36b8793075d344628c8517080a0eba687c73d0dd93436130825d0a49342e0bf819303ee1b6c684c0bd05b5341e16c86470a3134160bf86de9a07062428e4d018be633da67fc2bb159533f62f78aa08a6f0f2c29b4cfb889618ca67cc361152f0e3c54b838c92030de44804cf789be1af43524cf58ede23c2679c6710b361a02677c5630aee0f32666c53d15d5331638388350db6330e3b78ca382fe0b62412c2a30b462092633c2ff0d9a19b2626c491093e1f1a5eec3a3007a0f7a5e9c6c908960f6c1f0802700ae027c05087230a0212142154b8597ba1a625bbc49514112bae5d785df17b92a4e339868292071a0c340840909221e8a45dc29d029e0df21bcc379117514be1b08a3b0a5e0bba47fc34d11e11d9e3b382e091eb0b8416c88f3818e07da478c7070dda1b6c477c1f701760b6a476c59d03122bec3a289a7144e227e5c282d8910f16740c48a9286f30de447a486582a62cec661484995d61a222aac56313ed144631f867e86f314443268903109223bc479837905f60be444f88ed10ca155432788fb031211cc47888fd11fe221c5bb4bd185d2299a5bbcab7135a20bc064864d12062ddc5e882831495221e3268903091a126c47c8cc5110d2f4634485910c6a11c422588f896ef19344818137029a23e4391844b091a1404341866f18cd23f62a58c4c8aab0de443282f911da0bec44f855511fa2ddc29d864d120606242828ab70ed626d428b84730b3a2f422aac55b0aaa158447f88fb11e2062451643798a221934481866d0a76193c47d83790ab6158c2b088ff113e23c42ce83a714fd0de667788fd1946) (ReplayFast.packedGroup 6 0x22a445888b7114a33c456a4e01864e297c10c81d102e6067c0e48a371006094c40d83cb0d3e14e26f9c32706b22df26afc27b09d605d43fe8ad98b220c9c5af8a211646385448747fd84f60c9c52f8219146e13ac1298a3d055e086440d8175033e068412987fd0b3a0a0c0cc867d1252385c627856115b22c8e70f87e4962b20bc32387e70a2d2b664878909074e2b62494c81b0a9616745b2858f0686176470786130cde20345c28a2716451ff610c881b050625bc472891713321ff42ec8e1716ca0d0c1ba8a0b17b51ff66278561195513ae51b821914be0c9c27587fd055e094a275c32714be086451b84eb1be6266c494824d02da2c545afc2f915ed2c5652f84eb1be608641938a37125209340cf88e9162a22d44cb81a11312164448d829f1abe264440d8b5f133d357e52f84eb1be608641938a37125209340b6899b04f625cc40d869f0a6615846af4b5f8a9637445e14929864e297c10c8a37034213ac6f9899b0b22092470082831312265c5af89289a6b028402b4b5f8a9608640c48e0b0e8a289c5e18b5e89d70c9c10c8a3704a613ac4cb8e1b1322387469a8e1f86862df23a7c7ed13fe2b9c5f883c70e9d34d610c8327146e094c1418a3d123634d43c283749a6b0c9c51b821904aa094c52f81a11312066445a881b133e198c2ef893710b21fb44ff8d35175e1a740df8677099e0c443ff858f14620214054800b07f2109c4bf84c109f5387613986059036181270dc327146e086412a84eb133605b470d8a218ac2288270dc4eb04f638666af89729c2f09cc30144eb843228dc1938253147a3844275864d123138564338e1388e62422708c64d132932ae43c84ef88e62522275c327043228dc1298255062228c413d8007033e2f9c1938219146e094c12a819906220a0c52f81a10986131c005858f0bb20d0c3268987116625f42a5881b133a13ac3c2880b06f613bc30c44eb8a9627fc34e8cab0f161edc27586189c1b032443d4cab995621ea3fecdf30ff9382e0f181bb02e538165f98bc49c032d7445a4b5f932207440b9427b8ca2195c4cd832714be086451b81a104f607245af865f1c16200c3288e011c0a05cc0ba82530b223832707c98b0fca2472706c343130e26543f283591231382e10c827b1c0a05cc0ba8e010686072451b8b5f0cae19441938a5f034228f41578e09130e24644ca8e030fcb152c61087e50f0d272e4cc866f13960dd2704c6571c0f19444cd4e0583a209ea700c32716f92d7e32888b284f70c9c13d8b7c96bb2d7c58a427b946e0c9c13d8b5d162909ee32f8a37064e297c10c81a10ca209ec51f88b296c322c45b088e484f7197c51b83270cae09ec52f8219034219447008e03930e26542ce899a9c03195c1ac8dff86860d9c6f78dff1bf537f66fe891d1bee23aa6ffc99d131e26544cd8dfd8cde2ebc575883b053e289c6a589129bf722b445a88b1116e355c4574df9897a13ea6f8c8ad116222dc66688ae834306846f882549bef30843c2878713fe289c443898b0cde2eba13dc219064e0c4451b8a5f055e09ec4014df591560a7c4bd4df18b7637c213dc219033220b413d80829be717342de800a9007094c2e488029be3172c0054def9bde37c44c18545130937c62a0854b131937be45688b10a7a22ba2a7cdef0a96153c4a24def930a15344a44ded8b3a147256cc91710ce242448d8913114215342ce8ad9174537ae019839e9a27344c16d4de98186050c5254de791921ae44664de590b61ae44274de3923a1ae44884de190e61ae443f4ddf933a25f435e8994963b0fc458e4ddd934e271c6edca7705b5376606581f694bf0c9c07b8a5e9baf1b6c39d4dd586ba0c426e9c35b062937462ef8bba882718cc209862c9b9f06340fb4dcd859a35e26e5c5ab030a1d6a6e4c5b70d21371e03982569b8b1a6c135869684430d6c11083109b870f5c2364dc1842a09326ddc0f70625162e2c58310958b0e54562838e99c33094670878492a7254c0c4814d1246254442686430cea19c433982d911ee1db44d6872b0f1220bc62c8c4105060a2c14f829112de23046dd8a091b7f16a46dec49f0d1136ee1a181311b7a22341938b6706220c4c07b89bd1b7617245654dbb843236ec4924dbd894234b40824dbb842a284410e8dbb1379254e0c483431246254c4a8884d1b661e1c62c8c4105060a2c14f829112de23046de89ad105e346c34086830b2216a42508491111a28241a388f7064e0c4c3ff831101ee208410c87371b7624926dec1890686254c1708a951a5a23dc446832706261ffc18880f704321cdc49285c9159636ee22480249b7319bc68d8a8d0d0616a42488a089b6f156c0e885350d9225a443883cb1b6b11d44a04db3934e271c17082d911e6360a6d8c06f04a536be177817304ee0db26d6c18702f21b7a397c72f02a1241e2a689069a7b34f42b8894d10fa11cc6d5c65112e534f6336892d0c9e19444c489731a7a0bec17588b510fa11cc4a68a2108e625340648189132236a6569876b05c12b4e2a0850503121bbc4da8bc30a3216441d1863507c60a0c5694d8f88e221f269ec6511a79357e4a6847310f934f643e897308e625342258bf68ffb17242dc87fc824f03dc0934c91843a16e42f7858e891703dc24549af810226ba121c6bd048529e617b8a7891db152c47644318862)) (q (ReplayFast.packedGroup 6 0x75c3498a21192b193c4a24c718e9218dc31e8a8b135a1e244178cd29443308c27bc561144213dc175866c89ef1584328864f09ed2f76327897697731d2466c86930c7a062471a82d9135a1e244178a8d1a3616a45ee884f124e25546388c5708f22ee25eecb5103ae2f743288c23127e212c4a0891f19a1308e1e58bd297bb2d444ad893110aa315c24a8e3a8e93336433186390c7a308c4cd897f1322391c4cb829f192a34d416e87490ed6253437789b50796193c2b089890a962bec5ee85189a6b03246d54c95933606245fa4c238c9a308a3a4c63d05ba1d2464a4c23984632be32b89709847198c4c78cd912fa075c31e8a8b0ed626b437787891c9211cc4a583cb1552308c4ca86c3175234842ae844b12720f8431a83b51a69308e0eb836f05ae0c0414f8caf184630841be889512020d0c071832b06220bbc57d817118e6261a724c63d151626b43c4876b0dde075c1b782d70602198c4c78cd912fa19544c3847312960f2c7258e491329392e2ae844b07b5392614f8ceb159f2b3c6104e478d9234f2722cd3d132d390e239894a9c8311cc4b74da18c7a36840f54e378c9a25fa657c63d018632bc4fd4cd988e233647188e371c7f19344b94e3788e233643288e3099b311c416b86371c6e2574499885712e233645a8849f0922196c51f89871b66346c3c38c569c6f11c43278e37135a1e246128e3d0ca2254a71ec65112d538de31e82d905b6062471b4e3b8ca225ba71cc65112d938de32887fc97b718f45ed837c9c6b18dc31e8c86957f263c4a58abf130d38ce3268daa9c6338ac4b84d118c7234422d9c5b30c2538be1a483769c5b0bec3364e2b8cae266a714c73d1789389e0bf88f09c4b0a8c61f4e23829e3886151837c9c3f0bdc1774e1d8176031c3734e1b853216946474e1588fe20926dec5a31b79383e2d186889c0316943404dd99bb20b82687cd0f038537fe6d681f7017e0b6a6fec1bb16bd37ce6d687a29be3240c05d8dac9ba319bc405880d13fe271c34b847b0d052ac65588ab69b8f06041704d5f89860cac3484ccd874611a2627c58117d7135c34b4be7834a371a014c1a50052095a17ec1a305f92eee14b8a0896bb1dbc54a4b2394f6145a58eca1d046910be1488181046910b6216842f08d92bae17d81fa95ab062453d8bc294bf16846c4853d1775272e6c6808292532c7404d8be68c0b126c503424986ea272452141a184920c9c10c8a370c0a095470f81a0900737446a447fd92d6032443a45ff92de21e4275c47112f5095615785c904a506861938a3704322d7440d860507f20fc4275827b14be06846f785ff16461ff40cf824d04aa194c1418591132a26743378aeb131d1ff633e8327125237ec401859104a60a0c3fe8913122a247466689168ffb1ff44ad8855126226144b788e51396165c24a87a306ea1e1c4d382d905c203440fb47fd8b3a1ff44704929864e05d45b0824d050624a456a8bea900737bc33e8dfb189e200c4c2898d13322394655ccf117852c8e1ac8b22989f24546fe8916964708641938a37147a09340cf816d0c0a107413d80070502277c5f3492985060abc6f847fd83ae18246f78df7100616744c14605864e297c10c8a3700162df43fe82530b1e0abc13882490c091ff61938a3716ba1ff44948df3114124a651b8219064e24a40cf824d147a086452f8929033e05cc1938b7d146e093414187fd16460684275891310360744173891d1ac22452494c327146e086452f87fd1646313c0d08beb1251313e1938a5f043228dc0d0854b1be6244a5f5c32702ea093451e891303122342494cb230ffa16441938a5f16fa0d0c2758219146e06846f9824912522452591c7fd14be002c2dc832716fa0d6448b47fd94be002c2dc87fd132a297c00585b90ffa0c9c51b821916ba22c427581a1130a164432988e5049226345e1881b0fce32d44cc4ad98ca626523feca5f001616e41938a3704322d745be81a109d61ff4124867d04322b640ba881b1bf52b661a18219049a0a0c40d8df08ffb13ac52f800b0b7216441938a3704322d745be834303420a7c1248def0ffa206c329880315ab28b46fb88e1199a23aa516c9830312238a401c36f1bfa200a494c81b1bf9200e3f289828ffb09241b78a5f001616e42c88327146e08645ae8b7d09d619f40d087fd053e0864193819f02e6206c1738987133a35844c747fd947e37fa34fc54b03160eb46f6457d8ed626b44da882f157509260e481d10d3e092451088b284931a7c193821914be28dc0d081d1049228844c34249843215f415781d102e609243fe899509d60c9c52f8219146e06840e881730afa092434f82af050605d440d8df31252385c5f5469f864e08642be82af03a205cc0cf81c914be28dc0d0869f100623844728d5f1139200e34f8327043215f415781d102e6092413d8a5f146e06840ba881b1be6072427588030ffa26144b58913128a28b443a4a018cde2804610480390222b5234fc327043207440b9827b14be28dc0d0819f09d619f4330457d843207440b9819f064e206c6f981c909d609ec52f8a370342094c4018e0115b215f434f8c4e95b3086419382530b2207440b981751036072456a8ad9121e25bc591896a95b307241938219103607440b9817504a6164456a8e0f15b232aa707c8751c1711cc4a24ad5915a) (ReplayFast.packedGroup 6 0x252a010c05900ae22cc331898f154a252c239842d00b2015c4598a9b1426198c4c78aa51296073c31e89710cb6261c5ac890115b60b6c54a89e1016e030c0ba88c9112a12f423483a30d4626542af8b130576009c1e1802113460fbc0904adb80b2015c45982f7123225c45ac89010692196c4c38a9b1336284c272893312ba18dc31e8765135a1dc43c4882f060e2b6c5468b511a3611fc2d487a496b310b402c865b130e284c02b88b31536198c4c7863d15560b6c4f080b70186232444a81c9097a0c9c53587f900e6268c0944aab8cb6261c4cd8663131e073c4d6882f151a2d445218e03091a23242af82bb03921fe4013c1a503fa009c01184689537016402b88b30cc6263c53ecaa51296195c526c47312e1284e02c80571166198c4c78aa51c951a8e4c3899b0c721824701854914662a3227bc42d165113ae5268a8a80b3194402b866300b222bc4b68cd105f613ac6cf898d0c9a26442ce84f68aab357450944f78c7a2a344eb8a8a89d7198c02c89790ca211c44b640598ca2016427584f705f615546cf83cb13e513de27580570ca21a4c4548a21125113ae02c865109ee0bec2aa85630cda1a8c275896e8d470bec0e783cb0ac6175c3138d6d074228f46db462388e6250a27bc0570ca2188a100c2f90cd9016621680570ca21a4c304805909ee19344b182fb0aaa175c2b181cf07ee319c71682ef0d4609fc23589cb134607fc0ba80a909f61234100847319a625ca100ccd3129902a605180a90401258e454892988e6229202cc42d0c120b5c32886930c9a258c17d85d70ac6073c1fb8c7b0cda2c0c1778b2900b20e041c38b3b040235b4494860292c7015c311c8a908e222aa0f0c9d71519015e2168623091a354466c8e0b132a31dc4c382d7147e015c331898f03c2246431e8a7d12c6252c025847512fa1b3c25c84ad127217bc16c8da10dd61dac14185910b561bbc5ac88c903ce06ec59d8083042e0a024b1cba90aba258a53ec53b0a9a252c5d48963879611b459e84851271188e63b8cd9130e015c0f089190cc6263c70589951c82252c2a6804b05ae28fc31c863d1c9a188c05b8469074629f2311c6390c7a0b743b6876b158e1bbc4da81eb03ce145c14181bb0b222a6c21686cf12c614e42fa86231555258e367846b12c6039254dc42d0d9e14cc31a85f51535393666c80570cc6263c70589951c82392e4a58e4988ea25f2720c42d0aba0f2c55085350bea074404187f9089e0ee41ed4e0b98ee33644c386370c7a321c6a8c0571c563366328805699a718f43b4c76905b131de32d8056977306ec3b586ef03cd015e3318057177231dc4b68cd1019226e4326899098ef015c63b8bb919a625ac71a8e3e99a7193c02b4c7780ae193c0648bb900ae075c349847118ee193466989b9144225da4dcc6390c7a06242a5859d13720b72669ca2112fd31de0648bb90c12015c31c863d0a9e382c0c4847305ba1dac4da864d0a2e16744a64c578c9a246a245c4b109152ee602b81e10cc62ee448a890f18ae245a638c64f1225315e0eb84731212308c5f4c47112212ee602b81e10cc62ee46a8896d131a0be42398af1128d2ee602b81d70d262ee44b78473129228842754bb980ae0be43658a598ab619b251ec47308e2250a509c473128d27ce72089488aa718e44f9405792e228f402b8be489eb152c28b4057885a154c4cd80c90cc6263c0f0891903ae0b5c31c863d0d8e284c46483350caa28fc4c382dd08e61dac4a589b50796015c23689950a96145c2c8869109ea0e441748bd49427032431e8a12947b25c406481e1123218f45f6897d0e922324509c18105ba154c4cd81e112321b1c331898f0ed626d45d581d70c7211cc4a58057132a27ce2d0854b177d1f3e32a8a3e8e9310b451e4057879615745d4844b1552392c49c83e1076a105452c809f00ad154e31e8a8b08e225f44d6882f0cfa078448c863716362a345a88895091a055c2a98e0308e631dc4a5455383c2246431e8a8b08e225f431b8b1b112a055c4d6882f16a2123454685910cc6263c287847312962afc63b855703a226543fc85a5077623240d8851e83c318f43a48bb912ba24cc42b81e112e22a2c63889ad132a1e244178a8d16a21644204849518ae346c2cd88c9130e2fa4331898f130e154c28f847312962afc1dd81d1073d078666c8bb912fa1d2431b863d03c2123425e8683112a20d406189f283c32ee43a487cf135a20bc0f08b508f9f0b5c31e82d90bd3196c51f41e1885a2ee466c897d05ae198c4c787490cfa18f454684090f9e17a405b80c3112a196c51f898705b2290c4d681e111921e2471789010ffe28dc193815502511f3e01e804b12960f2c32d8e030aba284a2f4c63d05b61db456380e503c31d244d68789188231543b586ef0eca27fc5dc8cd908b2075c1b782d70602198c42b895d027a050c37487cf101212ac1f4847b0cb628fc4c38e350bd21a741a1837115c607825dcc651177233643788e4919a62ee402587490c7a062471a84730a9a0b642be8951109a248c4b78da1135a16442cb85a90d92156c141878918ae18b431a84790bde11144de4e498c9e2ee466ec47312d5334e5dc866308e625b2668c64f13052ee63a486630c7a2ee44ac892f10a619444b68a8b135a1e244178b510c9e128c24a8cdd13052ee666c8bb917ba)))) (q (q (q (ReplayFast.packedGroup 6 0xa3433242af8862272c4cd88b304f6139427582d7004218f45f489951bbe2f5c4c38a3f05b21dac4d689b5105e0abc6808bda97d310c44b88a0f9c6a26e632d8986855f25c44598639089626e463f88c909be13e425c84ad055e2d2449c49b9889622cc31c86370a7615044c789b90b221a1c28d848d0746283c2348b0707c52f6e1e68b3497af196c4b849cb88622464459827b09d60b5c3598655130e28fc32b8971019211cc4a584df14ce1a941a189cb132a112c2f884f9154712fc2578938939718f416e89ad0f121dac377829f15f6038c1b949b98be61574315427b84f6258e218878397da25f213dc43104f622ca334c55d15451716005878284f7195c218891912fa266c1e1814d0862215c499895d05ae18dc31e865b130e28fc6d982d917b61e1c3b289ad053a0a441458771105e232434189cb1a36123424f8491112a2824095890104f61fe41dc80d508d111062e284410c5513ae010899d0863258c3348431079a2cd4275843114b113ae23889b9086313ac21882ff1a9a19a2218c66912c610c41e68b35086229642188471137319446da443189d619a435d89630ca219344dc8a6709be294423686a5089a10c44d749b997ae13ac33486bb0ca2193c5f4896912ee22ac06489b905f22bc44bd4be997ae13ac33486510c9e11c435d88a912d60be433685711c6a25ba5ebc4eb0cd21aec328864d12e60d845338bf68cd313ac328802112ea35e43348473129d19a66ae8da489d7258c27583cd18ee2cd4275865114b211c46da44eb89d615dc63b86690d6e38b2334cc7712c619443268bd71a7a31dc27586510cd228365f4890e8cd315dc32885ff1c5a193c010863d0cd211c45458e0b18cd19a6334857712c6194432780210c6e28344b5896d1ae216746b78ab902ea0a0c1018055142134f663b84eb0aee1944326897305f635a45fb4c7789d6194401089751aee11c44c08bd185f6367a275c9631af22f441e68b3517a213ac6bc86b71a7a194463b8a3d121d31de328864f0c6e31dc52c4bd189d615c46bc86b70ca219b45e88db7089e392c487847116b1392e2b88d3d12c6194432786370c7a31dc4b48977115625e45458e4195a61daa6dbca9b1b431a9c2fb808298ef11c40a68c769a7b193469e45e1879a11b2275c5e11af2258c328864d09d62f5e35c8bd689d7194432684ea97af2f5c59a4d7992c6194432780210c7a264c45b898b12ea35e466c8d7708e22a2c2b889810ed62c362258ad292c72c344b185630ca200843368da10d921adc4f789809b432c344b185630cda2c246bbc6510c9e1934010863d133e262c4ba8e4113312c3617d896294b31944378c6f11285258e4b18db70d762c34297c52f0cd9258e5868e4b14b22c34725866d1c9617846db86510ac2258c6d08b3509be35da725cdb70ca2193435b86b90bc213ae2758da1115536de32880211c952c3617c8b0c99b333644a74b0d8cd619a4328864d0042392c6db8bd10be617842758b0c8bc31944327864d0bc1392e4ba8cd908e2253c51089809c832a2c705c9d71bc537c62b1866c9bc718dc38e45e18bc222826d0c6510c9e19342758955124e213c4b4897f12ee23f44bd4b0d8ca2193c32688ab12d225fc4bb8e35147a25ec58685f31b4117862f089169b6f14cc6d0c2e70d4d35e633486510c9e1934010899f116e262c4ba8cd90192253c4dc899908e22c5c4c045e19236243c2f089129aab0ccc4604cf999f228ea6a8c865162533662398974999b25dc56b897898ef22a44a88923109a25ac4a9818906ee36cc3c34c37986e378a633c98b0d7225da61bc6cd0d76260261ac29918b12fee5f9870097af137c5338bd58d4a26bc54d4b5985f224425a7c48d08d12cee59b8b4f113513ae2758471115113ae31b863d029a13ac2ff8471053e25444268923157231645ed85950f0e269c4e38df105b513ae4cb8973053e13aa57fcd1b1411272e31b8afe885b10b44e541a1885a068212ac42d04a92b162168ac4965310b461b427b885a09ea593c42d1aa92abe2168aae945710b45154865885a21924efc42d13bd2c4e2168bd6856710b41594ae9885a2ba255ec42d18692aae2168bd4801310b4004400b885a002a54ec42d167528c62168a30953710b45934a51885a2942157c42d055d29762168a9c946f10b451b47ff885a1ffa509c42d14b9020e2168082934710b44d149ef88e225d2351c1890b3a145a2f0c0c91371107603a824d083a00bc09440578b96015a1dfcbfb12e50ef602883b508860f8a02cc0d5077a11a202bc1b1077e147a010c42d05ae18e431e866300ae0164459898f039e00841778a130d46246457b8b3b1652240454d899b0bc2261c3308abd13de23246bc8aab0b56063c05b80c3105e22543f384bd15b7333428d49ef8cc6263c0e785e113360bbc1a1863d145e29942af82051c0627bc5424abd8cc6263c0e782ef068618dc31e8765135a1dc441783051556081453288c89557196c521898694cb2da453287f88d47284c02c80210cc6263c02b88b3039e2a944a5863d15362aac54582db12e202dc061865b112a261c25e89e108d223241d186a3132a157c15d8a2e9557198c4c781cf05de0d0c16b89ad0f120dd41418aab0bc21982555c99b135a20bc546836f0cc6263c349865b1556380c589836c8bc3178455e43c388ea) (ReplayFast.packedGroup 6 0x2784237886110da35c404186a380aa0ae4101466b9be2158c17d8b088ccb071c527443184861994351864f0c9a008431e885f10ee21d45b1843105b21dac3358b35162e0f32335c6b9166a0f343358b0c8d47137c35c864f0c9a2a1c21846278c4e378a332c64d0c9e008431b863d10e621f45b182d90ca226b4438849b165d10c6010885f10fa21e471a887484870084121887b08620bec0108639051a1944326864f1b3e21c443e8aa510ea21e4436859d0cc9189e1d38a328863008417d828d0ac6194443885d7039e21fc439866d16061934313887d03f6126c21842438042090c43d4665874e15245198de28487090c01086390c7a217c1468a2110da193c43a8b630a9a0b6432888710ed60e9c5e0451f8c9e21d2121c64d048510c60ba8cd284870084439824310fd0a3643f866310ed090e43e865110e2126c66981f58c9e2d8a0e6c3bd1271046e223893880430084351828c80430a340108431133a137c272811b0c6e18f40fa89870a3e266c0e68971151626b441784731bc6252c4ca8ddf0aea112c27c848d0d0e16442d58635057623220e6c6650a3e07d421881cd131e0a34010899d09be046c5ed846d0f4e1af42fb85750896020c12184ad09f11996218851f133607d44c3828d0042267426f84e5023618f43e18971151626b441784731bc6252c4ca8ddf0aea19923e1c51f03ea10c40e6898f051a00844ce811b17b61e9c35e82b30aea33ea3d3c4311336261c14686390c7a2654701853d1bc620d4417876f0fce0b6c28a80b701860e8c57c88948a3f10c40fa89871232215c499895d051a00844ce84df0c7618dc31e86b30cae299c4b8834306ce0dac54d80c91516240404287650eda26b43b8872b13aa1e24183830508e6252c226850109f204dc4d1848d097e12bc1b9889508c624e412d813901da0eac2bf8a0883eb10c41468021133a137c272811b0c7a19544cd865b12e20324545876d135a275441787a7132a377c72185690c7618dc22584f9091a118c34383a30b22147c64981f50c691e9e31e8431123219544cd865b12e22a2c4d6882f0f121d943b880c910ae24cc4ae811b0c6e30ec58d8d750d0622542c885a5092a23243d381a71202359c3ff47a78c6e18f40958d7519ca20945e6837502960d1450446658d5626a454d46618d661a92275c13d11e107362758a0f0236073c290843100420b5c31b863d12ba24cc4cd81cd12e22a2c4d6882f0cc2156429985f3132a30ec3418ce5092a19943d141cd8862266c42b89330a420a3401081cd12961e9c32d89870f8634044ca47c38c7218f42a48de3106a20bc3b787e705b60b646cd80bb02fe1b9a0e6c11b051a10c4010863d039a0b6c4d6882f0f86196c6f18986839b15940e780b7018622544fb8af9039a14cc1d983d5134617e449c84dd1bf11f0e2b284e5132a377c2f9844b13521f0c0414a0f823610c453e49639c8625c22dec5bd1271243671382d8851b0a344b148d5866e28aa263c6b519f112de25b84c712711d8e2e68938851b10c446a828d09d625f44c786570cb60f0c08d82f706c21d8c35f82c51b6e347c2ba8a3b00aa113c31a8d630be20f8c12583b30ba91d8e21889870236266c17b86370c7a26547018d6f1aea063c41a88c90ede29e416d81cb018622544ef833315d11d8624881968a4f03dc334428d89d610c448c897d121a149c1e186090862053442b893312ba046c0eb86370c7a196c2ba89870ec602dc06380bb051a26b416c89e102ea05fc46480050dbe0aec3b08d83106a1e3c62c83770686097c1538085141e020c02987f9039617dc61c4a0f83fa0bac101428d8c6e20bc3418d83091a1b7c234816305191d8e0a6811b03ae18dc31e82db0eda26b45638789105e31641bb86810d06346c12f84090b5612443d48763054e023e04780e48a4f10c446a898f09d624644be890d0cfa1b5450780c701760f0c21889950cfa053442b89330236075c31c8637079e196c4c38e030a7a35bc6f1817f157220a441a80050dce0a3c3f6878f0e7e1e741bb81c107920d0c5ec8526941f10c433e86370c7a0b6c4f3c9ad105e2746340865b1c052356275811b11aa157c2f98a9f0235272e661883491ab13ac218897d121a10c408d8995078618f432d83cb0aca11b44c388d509c2378c49c883507662cf43b78b2508d124362188e2a855f1384690411b823610c4459411b855e046c351c43100422cc44ce46698012002c006462580160e7a210c6390d450abe218897d08e20aba19ec9e70ffd0abe218897d078610c44b88021133a046c32b82af132a19a44c78021086226741b089710cae0abc4ca865b130e150416b8a3f0d7e266c1e786390c7a28ec6db86a90be202142278ad505b2138449c85910b5216ac3b6876b0766232439589b500e2146421084c5112a030c0a28a250032019c4868d10855f10c4507899a851b0ee41cf427b8ff201662628058823b15f416c411b84f61394275843105ae008431b863d116624644e5899b055e2a2c23989ad129620bc26f828d132a377c22584f90a02123434385910f76159c4c385ab119233dc533827f0be218941b3811b067a056c04e89d08237047408d89d0851b18f454589ad105e1e243b587b70862215c499895d004218dc14f8c3b18423394620868306fa04b42468495026e28243d184fb0866)) (q (ReplayFast.packedGroup 6 0x23bc6d646d386960d3433789511246213436982a3178a193c47a896b135a20bc6dc46d398b22ae43c38595134e271c47a89028b6319bc4a88923109a309467087850f0e13444ff89a7138e1a645468b510b0210243d487a311ea1b4c2d8817d031a330437345b198861e8c2d8817f0326065c660c1f701763302621c189030216c2369c59d0baf193c4b540af9b3e1e0c2eb80af0da625fc4bd8dcf06860d241bc8c4302ea37d44558e0b1c6a230a713c9c719e63782705c2fb0192291401e8e0b111e2ef425380e51bba1c5a705c32716ce33fc627cdbb0cd1310e0648ab70eda2b1c621814b011e292a621c9ad105e2d4424a8a8d08121d944ff834b069a19bc42789550dd2310c3ed8c4e9b9f19bc4bd884f124e25540648dcf1c1622ac7138bf9156e0de40ba8e4b11860aec6bb89791c9a0ddc1ba814b027a0a9c2f3883b138e2a342c88c7a9c9b19bc3c2878713fe271c6ee8699151a125425185e50b62064c6f04e4b9c4e2adc71ac18f17b9389e3378765135a27fc3c4882f0d320ddc1ba8a8d16a209840a5813d0812160424a8c429c17213c493895515062adc6fac18917b9373e4478bbd139f129c4e74c7b8ffe0b044104a838cde1d944d689ff0f1220bc34c837718aa31045468b51027a1c1c204858113d712543e346d39b3e1e0c2eb8471015d13b63c2878713fe269c54182dc815f21cc43e887909da0d0c1a6834b0da615cc17d80af06920de2057c7cd108621a44378d8d01060acc3fd8085009e27ac05746d389362d4441a878f108621a4437885f117631ea276c49b09da2d422ebcd9f0f06175c1a1834d0696373c369860912fe37d432782fb160625dc17789790b3a06ec69bc5df1a6e2a326fac84f124e255430488ab1bea37fe6ec8179030e37c454688350f1e1dbc62088f09be303242d185951bc21e1c62088f1141226b424a882f16a137864d38ddd05b6125460e4dd98cde032455b8a4b135a052c4178b51187633945bb4dcf8f06367c2eb8343069a0d2c23886d38c121b4c4378869108621cc43e849b16a220d43c78dcf10be388c63dcc7b015d373e32782fb1b4e21d41778877037634fa63dc18718f5175e6cf87830bae11c42eb897f1b9e22ac33786090c9e2c0c4bb89790b3a331c5d74dcf909e249c4aa8dc591fa2f72581c2fb1605369e2b18e2c8baf21cc43e866f09362d44414883513fe1e3c34c8baf1842176443b85d710bd367e326878294930a440c08a4906e535e65fc8349135a1e244d0475f9516373c55b42a78ebe0a9a6bbc563039e2baa6b3c7a903161b9a6a6c47110f534f60e789fc8f071e0c43d4d259b5a34460fb82d88807100c204851c9a1f1c8407a4d0b93c216ac6ce47738ee62a1265fc5df0fda27fc65f4d0993c2275c5214d078e0e1bb468587a099f705f436d44ed905220d44ff878f09da2c2a67cc5d9050618ca678c1a305c92c0e2b18b0283fb06940fe4cd38bbe297a661c2ab1b81324e2ce854b0cfe1fa46814ba7829212844e7433b86762e9a63dc66f09361a0c41a878f18aa1dbc3768dff015d31361e38528881f103c01983de8317062c62649cf939e2d4263bc291049131ce3378c3b1749319e2a3894a98a706843fc4c4d875a1462146c0730252047c01a8487051930e6626870697d319d457c4a458ae62912332c9870ade0f7c3328c7281272a543b289ad0ee21e240494bd98cde0a4452185ab0eb6092441a834d06961e3c1be80870e5d2be61668af89647190c31f8b22978f0ddc3c2878713fe269c54182d8965f1e3c3b78b2e94df06045248a6e978325cc5e088351a512f063b7878f12a221344918b2e966302143ff4b2f8276293e52782d11a1104ee62a813b06ee29841be4b25894237724e0c5050a8231fa0a7c9c118aa19bc5a88681093e12442d88a09029e29f2276c4ed06ed2c362828986941f283c7174b098572020a57ccca115292a7e18882ef150f09d46d340938cf60b347178c0d02561cbc1a4809306e929f6148837c94f3314c1074a61853a2f1209dc13b028e1bb2527cdad0f4127061a6813e8f43376416c42698f4231544e08268946737143d086969443210441d876f144e341a507ca19152927de0c0854d191a16ac323811c93530a445e340af8cde126c34188350ede20a44ff82d905c202bc16780d10db61b7c3838bc509aa2c2a0cdc19b03521fe22e5c2f3039e066c6d7436b8bfa0dac35645c1842a020a121c0391a1d0086010824310f5169e2d38063047914be164863489932bcc34044218ff20744177428d882a1322121c2430b820084210828d06c2299c01088730042108417c865110e221dc31b864d0cda21f43278d2510ea15dc2b88b631ade21e2210c42105f214ba210c2f90c9e19b4326853b0ac6156c0108879084221f22e0c24300421aec146824300421aec36586cd0ca221cc4388c7b1a491086010887f10ea217c210859d19e116e646485c90b7224e22dac5c10b6a24e225bc4b7112906760d6819d0ff116ee2e585bb12711f0635b86b912f5090e010824310f518ee31d86390a2a1f0423147c396d20ae453087f88f4f12e449c46af811a07a2218c1d10a69090e121843105f61abc328802110e219b42bb8cef10da2cd423788728d5f1abc349802110fa3784333802105f618dc31e865110e2126c34188350ede0b640ba864f10ea) (ReplayFast.packedGroup 6 0xffc1a5829f0f0e1d142758c4506fa177404687c7185a1cea0fac683106a1dbc0fa82e08b0f0e5c495854b1b2913ae3c387450d5e0df21ffcb9d0cde392c3c389c70d06339424a8ce885eb194c431409191fe024445a8859126e25844cb899105ea23a443e85df053e0ffc1ba8a0b194d0ffe06485df0a8a0a7c1a5834d0a862f142c3876b0f6e184c30c83ff197213aa2c3cab11515150e0a58c41008a3272275ca0d09ca0a7c2a285df01920d2c1a684eb02f2061c0c48181178a1c1c3dc8dad03ee23c422a87650ed627a43db850b0b6513ae17089a70f55024647f8a0d09ca19bc04888451146229c45888af0bbe0bd444e885f01920f945d7884110761e3c3b789c71bba0dd41bb8bf9041b30ec24a828f027a08321f2c66f06960d341f282a3178a1ba43ed8437104a2a3441489ff09ae2fc2106c82505461c1c50a829919ce1f1c41488350a16161c3b7820d059e2a2a21bc0c9092a13ac5b943e5869a0d2c06485df0cde150c1f284a30b463774342883b086e30245f84543869a0d2c6ec80c90a86052c1be87870f122ec438c801301c9150e1a6834b1bb2177c3378bc50dd21ecc2758ce90b2a339464788310a861edc3e9c43d0c2d13ae06484950d0620d4417876f0f7e2a2c539801d03ed024647f809110aa256c498898d05ea239443c80c9016302c45418a6f15162adc16781871c9a0ddc62a8c4109d502c63378a0d09ca0d2c1a68acf09461254058829d178a33a437485e50a161f6c60d80c90cde2e8a058cacf092a128c1a6834b0cde02c43e9814b178a33a4374850b0fb6304460dc18702f236b40fb88f108aa3282608c0c90cde28342728ba385c21d944ff8bea8fa72b3c24a834d019219bc50684e506fa292c3c28787030e27fc4d38697151607dc3e984d681632b3c25185e50d2a02c2567c0c90cde1a0c6ee88350f0e287e3b78c411516306c55b40b1869a0d2c1a480c9173a19bc4ac814b19d21c1c24a8453143e1a0c414883509061dbc07880b1151525661be8a4b0f0e061c6f040918cde23fc17a809110a6256449788e310ee03245018a831402308455b85dd0f0e061c4e38c3b1bc1280e14f834b069a37fa048c8ff05ea02423d5c745101a2e8c0f58619008a1eaa04ac613101a289c4e3851508be19fa048c66f053e15144fa8095012127d66028a031821025614f8daf0a8a177c647866f13ea0d2c1a6864f053e2384428892b1be1024614f85450bbe323c2d185950cde27d4431884310d221bc62287870f16271c3db86830c32125467487a3012a02445678adc988b0a7c64785a30b2a2e7450684e506fa392c04a808d0c3220544068dd10e961e8c0f58acf830e36b405f8bb091ff38a456786530c9e227445788b10bbe22d433788a7114621143498def102222b46fd8c8f151a064c0bf82a3051e20a441a89ff0ede23fc5d74acf9c522b3c4298959125e26444c6865311c623f46684bb1938e33946f04acf9c522b3c4cb86530c9e2394064866f1262256c42a8def130a2d8417089ad0afa2a0c3c4882f0b2e16a41a5834d18821a0c24a8c44939f050c4e74acf9c520a7c5d883791bee194c47480c90c9e2b3c4c44ce18a8a33826fbc6530c9e37da6f8cdd9030e05e46f84df78a8a177c70d866f1c9e0a7c6b0869311c222444628df7064e0d0c54f4e4f93f627264e489ec9c53217c714887c9c970a7c62a8c2106fa0d343974e299c5221da71ac4c1025138a643c8653053e15142ef8bb106f20a7c421886910de218c5ce8a0110ba323c1a185a510c20c9c54f4e0b9c520702567c18905c21d944d687ed0f122b3c5cb4b9d8cde2cbc41a89ec93eb0a7c4fa41ed839607b40c8c6330c6a16dc303401f80c20644021801f173937b62ba82b31a56072c0fd4d2b8aea0acc69580829b9f02241534db98f9a1fe2645c5491915346668c8462833f06bc0cf87f899170e9c2ce8c8b1bd90e661cc839d0a4536c624a86829b5f177c29e8d5a9a6f182c5abc3f516ad333e2d28cce99c306142d088029983066c4594c438a0a15045df4bc182961c1a506c69306de11640348a0d1777237c529c65312f9291659088948f0723243c18894941b1a4c1b784591a9a01a43298d2e8da719bc31986350bb21644369869892a736c43ff48ef8c9e23823c1c1a116411c6e0e38dae8da7294c33f45c1873a0e5c28d892a8b6311c446f406980d22834433458188e2243a133c24f10421702057c2670a4901a63c18d9f015e21c44b48973029a16c41a1834906f21b4c4b7806902ea1604454871b1182063c2eb471b85f6291401e88ef111a030c694871b01c923be5b3832719fe36ec4de458192e6254c2eb406990e225a44b985b106920de41a5834d12a2248c426806911520bec6c68581135a1e244178c5916a2127c24888ef160733cc5dd48ef92a221340a782a68b0321c44a88923109a23d4274cbc5029f0214041406992e619bc4a88923109a2f044a980690eca26b44ff8789105e2a345a8814f0b02139c34b409983ee115c4f440698cde053447a82e10e022f140638c41053a01143c287870f162ae44ff89c716a2240c24f8cf30b0201a434b84e901311b4e05787831b3e21c44b489730b620d0c33789511246213430486d311de22a417d864f05de25ac58181bb0b3a34dc4b648ef853e061c62c8ab90f0e16544d389c71206))) (q (q (ReplayFast.packedGroup 6 0xd0c13f80830bb21a640ff884102ea32622e2c3e5041b19bc1068baf03eb20dc5fc40918ca6023434981f50122171447489910192158c32988e906de0bec1fb81cf05de14cc1a1827f0106180c1b681ff0b1216340ba82e1135a1e244d0837511960a0c19389528b8b02440fa8653011a19bc2ce85c5151a20a441a82fb13fe1e3c3b78c05156e05d434e869906ea0ddc2f18283027a35dc33c469d86860d2c1a682ef039e19e22e2c59d0122194c04688e30ac619bc17d81cf05de14cc211c3430bb2331c34c4091884607d432988e9011a0bec4b0893710b214f42e2869d10820244357469d8bbe2ebc34e8643099e2a2c3b28cbf0da70f1c23646af908220fc239876f0f6a253455b8b970aee05d40dd8aea8b8b0d0c1a5834d05de06ec5cb87f50f1e1dbc2e241f590fa1abc337859d151a20a44ff8c05011a283427282fb10ee0fdc0e7884301fa0bbc1a181f48d5f108c43e420d819219bc2ef8baf108220ec3c789c71bba0dd410683768d0b04f45e0467990a624bc47185c5956e2a2c0c9817f08c307dc47885b31c41108e04681d702cb14f42ef859d0cde2a346ab8daf191220a4151828f08461fb44ff8b970d3200e40b28e0a84ab1cf40e040b180121712049c4bf0b9a1a42046c64d141a02347238a0d011a095404980b112522f4c1e58a0d0d9224a432788ad089615c406488a71146211430488af08c2273c44086850f0e269c4e38ab714863932230c66f0d260d0c1a4834b069a0de4230883513da2a3452188810b22226c5b38cb088c3032445388a3108a1e3c3b786f515162adc16782d1032607dc41c85b3011e0df2058c85f012709543378a0d011a1b2423085710896193c0498bd30cf202c44958189156e1dac56983cb125d19e66028957183e2102058c3cb141a112c2b886c90c1202c40c485a3156e3904429409390de21a45068c23141a112c2b886c909ca210c5b1887510ee2e745ec809315a6217443083790f1620c43ff8c550d0a2a345a88d1b010a0d342d48b7688c309542308473127e247c4258c950b47062455b89ad15061e24417834b069a2b3c6208d1b09462dda058c0c913062144058446190da023412a864f08c214843378a0d0c121394421886910de2d8c43a8b9d01262f642a683a710ba0de44308a7f144213ac2d48597092a09a434c8547966233a2230c2550c9e21dc2a3846089d719bc3b486830c8e20bc3f3851888c321dc5b188750a0a0e9c28c87eb0fce1dbc41782e108c22d4212ac2550ca6227212aca0d011a095461185a284ab0bd4506808d0b462f4c1e3865311c619bc50686c90c9e23842a08505191a22e446c884711a6112c2b88679110a095427587ff119e1a143c287870fda289c4e387350a522a345a88d1b037a16a424a8d668d0b0ddc342813709621c8a342c44b0ae21b241ba8377050604dc215872289d7112c2b886c90582055427586d284ab1b241a1834906f20c9c6dd82548cf3050c4f68829106a1fb43c7852319f20df22d1c2f50ca634c212acb67064e236c22284c100ea140c4d1821504a913ae246872281230a0c609408d811a22d44cb84eb0b46024432789890312070a30cc1890a96032414f87430e8a1d1c4ff89a7144e347416e86430c8e0b3c34c818b0dbe178c6cb85b3827a30ca2c3c44d0ffd070e6108a19156d02462d184eb011a265c45a80910c9e258449b88590a4226240c4854b069a0d2c064829f156e161c2a187650ed61fac5e287070dde1cf46008ceb185e19e422981c303ee204a2d1c08d125913ae43e808d811a22c442a895b126221e432988e509d62a0c55b864f16c113ae472893112b62154458834b069a2b3c25184950c9e13aa2c3c78f143d13ae472893112b62154458898516c22adc4d68789105e310457f408d811a13ac329889d0b0e193c45388a3108a19bc40888ad151a20a441a89ff0f1e1dbc34c837715162adc2f1813d02960b3c0c988f08b0f193c1a6834b102222b454688350f1e1dbc5458ab7059e0b440c98e25107113ae337829f09d627d42a5864f12ad13ae046866f012213ac06485a3140230842ee8787134e271c6ee8a8b156e30ec24a82d10312193c2c388511be5168e29083ff0c9e161c4288a0283d32e141bd85e3027a052c0f48c73092a19fa2cac29f0a961e2c3db861b0f0e289c0bd87890e8e19bc5c285e303d219fc24a8c3b0bba283427284730f521f1c3a087ad185210f20f4c54b053e20d4417878f0e961f9c1bd817b027a052c071824303d1147e1cb839d0a2913ae28f829f06ea1e1c4e384eb1519147e046851f012113ae2ce84ea8a3f14841ff84eb8c9e13aa1ffc59d07fd13ae32988e087ff0a7c3378681106a1e3c1be8c41105e1f9c3a5834b0a9605ec07181e900723812046c86f011a217a0fac66f105220d44ff878f0d322c2c1ba83770bc604bc151872e811b023414f83750f0e271c546859d0a3d0236421808c81e3269c4e382d919ca3072046c34d06960a7c0488a0d09ca0bd44348b9d01e2128c2d18a070e5e0234476851e81e303c42a5851e81e321a429081f501a202fc078849509d6269c4e38ce51a4a1e8a078ca0d09ca0ffc5ce834d06920a7c3378683105220d44e3878f0e9613ac622837d08a61a540468483185a1b7407841f590d219bc29081f5092a13ac4d38bb1030e0b82275ca0d09ca) (ReplayFast.packedGroup 6 0x8361a180f5006203c42a38a0d011a239c44a80c906560c4432a8205130e08341b680291192063c2d08b1d05c100a61958dbb0ffe068436e8b65057200a21b6c32b1b760a0c14c88c903421b745b280298ff21d8c014420d930e2574499885711ce0d0c1b788b306020a7c51f854b05de06ec5438275168e108404182cf05a2003c0428c1881eb0db42a380c501fa03c41ff8021011a08343c2878713fe269c16d864301ea2ebc4c78473154a252a07ac0f101fa0db41ff8547018a08343c389a705b60b3c3238643017e2adc393878f004202344ae893310ae050c01883030686017c464832906220c4c10280e70206041400b84a5092e1b9c32a87a9130e17742c9871280bf0d3405f80c502861d7c3908bc500be040c084849701e908362a38143041a0dda1ffc8e7011a198c1ff420d86da03f4078820d0042198c47383ff87ee238a106c34d0686151c0a18cbb018a00c40788a0d011a13944738857126625741be82a305322f1437488c90fb60ca418980e7041a210432a89871a0e1db43958105094a125c65c8ba517d50db61b680310c9a151c078803111ce22cc3e781c286db00c42a3836d0c9a0ffa1b6c0310f0e269c326836d0a8e03c4062814311ce215c499895d11660a3466d8a6b09d10ffe4fd88b286db151c07880c5028600c4194864d051b239c45989a9119103c632c80318a8e182404a80210cc60db447388e3006222740e785630a6a0f2c69840318c1202541b6802111ce23a414f803112020d241ba8787138e378c477403186da182404a802111ce193c1b68609012a00842a3863711d2393c44283ff01e222e419381a10cc6238c4738459085a31e446b83cb0fc21ffc02883e1081e0f7c22680a700620a32216c4730a8d0ffe304809500420db447388ef0c1202542a3802106da2364474866307fd0db630480950cc618e42a3869306de194c4cd898f0d3a22cc0e782f305de066c21685cb06da1fe413f827113fa14dc6b689871c06252c29d8626885b0bcc0e7842d03fe1594721469d8c120254329899b053e1a74480834906ea1e1c4e38d750e5f1974701469d8ca6182404a85470c6e266c7278895053e24cc42b80210c721cbc07888c90d3a1e0c0d089871c06152c3fc819f00e61ffc04284731296014401a83a30a2a1fac3f3878f105e203c1bd867f0c2604f424a8c728e5f182404a80210d3a151c30480951336198c39789868a8f151c01082f510f51c36229870c8b3f0eac2cf8d188f570a1c581402587de00920f6c1f103d9007e060801e8f430a54670474780422fa23a1c1890fc91cf60108bc88a27008428946dd864e1b720f6c1cf03d9007e1d4801e8e7714f4401471b80422be21cec39d18b9165629e8a2885fb0cb417e44618c8a118a1f2c9a105321e143c389ff134e0b8416d818f0c86282c4c38baf07c902fe05f826785a20b6a106c76f0e5a1e8416d8103002e07da04ac08d012a266a097c447015502560468995011a215c4ae82670b2a24cc2a3820d131e02540e7812f151a167439d412f811a215c4ae8933041a19bc414883513fe1e3c585869906ee04bc2f1846087cb263c2ec8d3c84cf0d341a583490686165433780950d26023450684e51266215c4ae890110f60f944c781cf0e3623242308a8d13da1644701889513fa069c1938b671c2e099a230c95d10ae24cc41a878f0ede2a2c55b846103261cee2398abe88c30b3c230471b869a0d2c14c8d651bb220d40c6817d0f1e1dbc61f88f08cf3052c151837a8b2b151c33c89cf01e20254046869306de239c464889503460ce42ca82f305ca1c6c59045958cf203c404688e70a8e273c04a82f30b291b760d08dbb0622085410e87f913461b7449c46798cf2025236ec0731c6919e61a181d7011a239c1798adf131e0594306c65d130d165644a832511921e0c67841e9905220d44ff878f0d3218341ba40f1853220ac6b24095811a266c0468095132a02340f488b30cde023450684e5184228043c28787085217744ff89c716162d4461d84951266215c3e380f10fa2301c26b41e9811a22cc04685471266215c4ae8a0281e30a7c337837d0f0e271c6728b511876256424a80d1017e1e8c6d680f0812b19e404a808d1329025604a808d116502562a380950dba0a7c337808d1266215c4ae89871c06152c397859503d11cbe4ae83fe812b1b7404a47238cba239236ec08d0d391abe6208b7716a11a7632e88e6812b025433cc08d1335025604680951329171625185a90cfd02562908def011a261c04688b30b3a14142ef866f053e02522a3c08d10f5053e2ef8d5b053e0592046c64f0c9a0232048ca43031e2dc2046c091141a2f440464091811a194c0488997130a23943378879019219e44c6865311ca19bc498895b10aa02340a785470eca26b44ff8789105e179c1bb8a8d16a2346c34285a913d5151e046865311ca053c4e78893019219bc498895b10aa2fe45458ab706f20b3c1688175031e064c72686df118e0dd41bb8a37064e0a0c2d982570bce1644663414f85f619bc498895b10aa0d0c1a4834b069a0bbc1bc81cb029e26b441789ed14862a345a88d1b1126231c2d484950a8d053e498895b10aa2a2c55b82cf0326053c47840918ca6023450684e501222624428892b12ae23843378875019217144c186798ac60bec0e782ef0a66)) (q (ReplayFast.packedGroup 6 0x10b65d785e7054d0e961a5834d178a28243af89d719e509a60d08327174107262d7859b0f51016e5418a6f05c223240ba80498b8631ea013c0270cb6012402d8970804f01244a5836d1c9201241b6893310ae25744a5899b130e009c48083a503ae09a40e488e684d30d243378021061e0b340238e2f181e0dd40a582610b3a09a41478a8d032605fc67a883484c30a9c130825b0ee61a621d2c02712021394024899b129622cc34e89870a9a0db41a4866f12ba215c49988e7147e0c3c1668473074a18dc54a8537181e31541ba811d0eca1c6c2cb87710a12102418241c98c96012402dce4306d9009e02d81d70092261c4cd894b12ba215c499836d0d3a239c0138423112a10b44b884bd008e232404ac327034228dc53589a3171604a2023ca43031e092441a82870a8e1e3c09e837680872a9c24b40278092261c02d869d11ce00844cd894b12ba215c499836d06860dec4648043131e073c0e487f9034a009c44a83270dce33fc04a805912e1009e007836d1266215c4ae837b11920d2c1a681d70286030c2398971004e05fc23d87870e2e0df407280470ac60a9c4d6859d1969009e1b682691bd226541418c910abe051c013404380920db4499885712ba266c4c3805b0d3a239c1bd88c90686075c272894b085a25c402184eb912a053e0d0827b0dcd010e010853f029e0dec1a5834d0286030c27580c30286010c3b3449783420aec24b86e706ca020c228806f10321fe2373c32716ce36ec49c449783420c9c67f81a50ff1108e24b83a886f70d2c1a68a43031e20d42a3878f0ede0df447a85b280b70db402488b3130e266c4a5842318ee232434e88e7147e11cc1bd83a912e2265444a8327097a28dc53587ff1346114416081290156035402d44238092252c1b688b30096261c2a6895d10ae24cc1b7834306961a7418088e7147e0bbc21181bb053a079c5e28745134e164a34ec049129610b4325c65f12e118e646488950f061b72187c637059a0084337878507360c3a31bc14301862f3a187c2cd0692008433787850f0e1dc44ff89a7138e0c1c58589d3151a2904099848101760c3a313c02100d1012632780488c331e3c3b78c410b972f142c9c8f51b5a02ec66d458781aa04a22b1c34d069623c22a3ca43052e20d4376876f11e913ae23d87870e2e0df40728047054d11ee0bf8193031e11ea274c5c90c6912ae455897905f62b7a24bc17f0326063c0a180c306ee1e1c23dc9a7138e0b6c5468d1b15260b440cb42698b3a15245468b150239010e29f850509d205941a5834d0cde010c02382a7178a37a447a858704d215f2211cadd03d616cc3a289a711e910866f48b2f053a20d45498ce88753050c0618b448093194424b8021011a25cc4b5804911520ea41f2c96d0ac619bc010808d0d260dbc03482fb17a2073c4b782ef0a66167421143a980420234454816512de0084349836f17a201a2134c5a90a6d0126010869306de01a4046896b03120dec4b786c9128215341b6804b1246254442683e512da156c27583a9009209a21d4c3a503120dec4b7866f13ee2304491895100421a4c1b7806909ca0db41d4857f19221e94480847f06920b345c38a9487530084349836f00d213944a88923031215341d2853706f625bc33789f711820ea453f8a210b22165c3d2847908f626f4210869687532234246892312a2213427283a30752151c2558479137912ae3d284ab0a0e161c3e54547888a172461344eb8a9a06243b484eb16a20b3c16883a9106a00143c7874b0e7e315463143e5804202344a0896b074a1a4c1b7806903120dec4b786c90a9a012c337892312a2213427285051956165c2a3848d07ca14dc2c943e59246254442683e48b271e9423d859311ea161c3b589b51b35164e4a8884d00421a4c1b780690b2604dc2d9850304b21144508459395ba29845e34587804223d40fb8ca08a8f15340c4866f0ed213ac5a882cf05a20ea441488350db61b7c4ff878f0bce31043428cd687cb012c0c4814301860f943248afc8a6f192408e87690b2e11f43d243a58a9a0e942d48a7e89db16ac63744e98b56345a24bc36d0ca634c446e436d86da21ea0a3c4ad0f4d01262a6834b069a2cbc24c84a9106a346c6258a93141201240a38adc8843111463a440f859a2402204c291053a29e2134c18906f619bc0108b2f106a21045468a930d3216a468d826887ff06241bd436d80620db21f2c54d0cde008459787eb106a192c28b8d9b1526346c2d48c1c86f719bc2a58c870b3a191c5798a8c86db218c010808d1ae505963318164861f1024079420d8a82332a07ac03b007214a2078c4b11271038e29d8567161a148a018c65310f500a60188021011a038c01485471202215c4ae8bf917fa19ec6bc82cd0eca050c09e877113fe2a141838c030d321a6c24086850bba1c7a018c0f106da00c2071c02906922402014c0f100620ffc10680f501e200c42a38459141a023447388950192038c01483e5119100a6261832b0ffe00a40aa806f05720494094830f01ba00bc41640e38062283407a808d112a130c2a380f111ce032410688b3053e29bc4648655147e11cc4a580e306f613b426787ff0b0e055427d40e3811a00c42a380f111ce08344598655130e0a7c42b893312ba18640718afa841b00c4078820d07ff00841b6c64d11cd) (ReplayFast.packedGroup 6 0x12636185c706522d940498691167e24e2023c6590087010c32d836d011a015c4be814d0086266c337895d10ae24cc4c3804911ce011c464809106ee2e9c3c3830f112a36cc48081a1147e053c1b287f905da020c45982e916d10246046836d1266215c4ae899b0092239c02388c90086015c4be834306920594275890080af015c32d804280af02341b6893310ae25744c3899b0092239c02388c90042010c33780570122108c44a805b12020c3c166837706ea303c0a5826106da02344ae830f06ea0ddc4998857008e0a3c3428a1503d1024602b808d06da24cc42b895d130e266c02488e7008e23240108027008628fc1ff83a9132a225422584bd00b624042a38a0f0eca04dc4ff8c6909f5016e25e809480af02341b6893310ae25744c3899b0092239c02388c900860d0c1a4834d069624040a788950286030c02b805b06fa37a423d878680b70234459836d1266215c4ae8047119222542f389950576009c2ba844b0186050c010866f06de0a9c042808900b620d44208b51151a12342c8862f0bb21a5c267815b09f5016e3b7872d05c20b6c084810303260b4424c81f71a1d015e04688e7130e257442b893306da28fc30c88350841011e1bd80468093197c021c08d1336010c4b88057011a00a44ae885712660db402489010cba239c01080c901222ff418789d3059a04f40a583750eca2a0c1064049811a015c1b689cf112a00a44ca865d11ce016c45980911192069c024409186da0324046895d10ae24cc0488787134e271c6ee875f19e6125425187a281230db4046893310ae2574337802106ee0dd424b813d02960a1c21b86ec80bf0ddc1ba813d02960a1c3d586ed106a1dbc3af405b86da0324010808d139e2254014899512ba215c499805a80af023401489950692240432e88e700ae22cc02f8895012223240d382bb0b86066c1938aca81230db4064808d12ba215c499809102960a5c1be8a4b0f0e06346ee84a31c4d02461b6834b069a19bc046895d10ae24cc5e286e9086e1d7c0e481e080bf0db4064834b069a0d24014866f011a257442b8933028627b425388350f1e1dbc396837d0212017c6e74057811a009c01489950692240432e88e70ace257442b8933173a225404888c90336068402b83ec81230234499895d10ae0db456784a3092a03244d4814b0749010e046897106da2f94046898712e2266c09d88e7011a24cc4ae885706da00842d188b3019202440148995004e112c3378aa5131e09244e7889505aa0ddc1ba8043027a052c480842d106e274a16ac36d01920084014808d12ba215c49987871c9a3352021c08d1192010c4594249811a24cc4ae885706da00842d188b300522654064809111920aec01385750cde1a4c1a18349069a0d2c4808249112a066c1938b6700ea1724129862f042a181a124c0c9028627b425388350f1e1dbc396837d0b96341a106c2a70ee2096c542419b811a0d0c1a486e7120104ee046899b0276009c046897100522654225898706da0ed44c786630a0a273c44a820d116615d4179819b1202092446481a305760ce40fd82e5038e2c82124c66f011a257442b893306da290c1248287105220d4417877113fe1e3c3df8b0b06ee125c342849508a6120440b830d05aa037c36d83ad14e5066e45982f303360b8c6f6420d86da198c4e7850509ca023401489950cde257442b8933004e0f3c63b85410a6e240410687850f0e1fb451389c70e6a062c2e28b511a3612543d1879b0dbe0f24577420d8a8214141b68c4118aa0dd4607820d1052346c1f2420d804e0f3c046885712ba1ba43ce83c90fb6198c33787710fda27fc3878529161617940de84d708121204184413b804e02344b88029132a112c4c38343069224041da898f027622cc1798db9035237b209dc5050cc60234337895d10ae009c1e7836d0a82083431c814313da031441488350fda1e3c37a837d02761e6c1e480e503b614a21dac3cb0aba10c41ed83e10ff20ed45e5419b85e60c940cd82e48a6f232444a844b146e06843ff8155058202ac02887f887cb19bc046895d10ae24cc1b685c50d5d0236328808c82cb0d2c1a6814d0e350236326864f011a194c2b1408d87ca009c329836d0a6e0084046897312d60bec0b28b1712dd175e0d0890087cb19341f243b3876618921f2c3e50ca623a4010808d1b550f961f286530ca2158a2e5c0890211158e1b6836f0ac60234010869c87cb19441b68653004e14dc010808d1152172c4b683cb17a60f944b745cb804202342eb8021011a248c4268951004e0db41ff8cab12de164422585710d922b4c31a878b0ed60a0c62085cb06e91c6e69480c30e2620d40c9817f0f1e1dbc39688f118b2022451247139a52030c5b8470b943229f234ec5b111b901a6010865100d118de337871c83d30b3433780210b3a1c7441481e90ee227fc31b811c88432a3468d84208c6f2a1434c817f1855179e337871d106a1dbc3c7814308460df465d834d0546341a210c5a908410f962eb81658cde0084046892312a2213438e88350bce22a40b283e48bcf1e3c30c8c208a6f009c46e8029011a239433188e317a2308a013c0270cae0db429b896284d32e2c134456391ba0084349806911b9151e0c48a948a6f193401344978cde27341bb8375027a052c143870b0dd21f540e484d714a9))))) (q (q (q (ReplayFast.packedGroup 6 0x24041518bcc85c70fe44ae88570192009c26084fb026e0b54151837d179a1e1c4808357134e1ffc3bd875f11910b5606480270dda2acc33a8bf9179a10dc4d682b3905e339a119c343046609dc4ca42498aee35a2119c34316d5088e00088e7068609da10fc93310ae257449c83f91411076e2dd88c88393268c26089c482e335bc4c341558d7a3682069cce503d228246738c3e80030004013837a800300041a18653120219d401380d3112a050c0628c65094e20d43c7872d021201745f284e5000e055408a860913f622cc0d18ae105e635c40418601057216242c6825081a72f94480867503920ce4272867d004e299c06980070d7a0a7c3978681140a05c20e4c675004e05520b2c2b302c9055646484e5022a001c2ec85a505321a0441887b70c2607240aa88b283932b844c7853d0c1905c608a85d90c26034c0aac54b0c19034e4598cc105e60b940698db880030004329895c816b122407c404d89460f92000c001029a050c1a1830900020dc40a6814b027a050c0138343009a169418182d502162acc131815503c233cc0f487c70db21eb437e816f0eae203405a416f847208d400b806482ab098c13585a5106a20c43ae87b7047208d430b80170802019437f87ad016b11cc05a412f956a1a9a06cc3a5022902d603e826b0fa501ee03e826b0c2e184c1e8843c800311c400084a7018a076c1a1802700f60df406c8a070f0e16942d5859b0e4e1ef44e3810903c227b403086410492118c239879e80f7076c14882970002129c06283030686009c16a810b00f607844f686890c8208cc0e481090df61ca423987190f7e03941a6846280f7097c25380c5106a1cb464f81048003076c000837d0f0e271c0f08cf301b202d42d28605004e01ea085c933124e09dc49d407b86fa1e1c3ab834302160c441028239046a005c18182e30f521c0c3c0807b00c904565b7897c82170c9444c888f04ee225206cc4a30b5e281a03dc07d00f60d5a05ac343004e11c4026c37b14a60cec003cddf14cd00060ed8291052e0a64141822d004e000423883b5068611641bd8a5306260c440b780b7022a0134003821f0446036404180f70226042c0058447015600f407287170f7a271c34186890c8216445f08462809b2ad41d28a4480030ed412f8283045a0b5c1a18459091a126c24a84a305aa0dec1248313062205bc1878cf30f8e20142f58a5308e6117c22d8001061a2ad413c8007010603640aa88270e462c7a000ccf30f8e1e641e48a530fee1ea43a080b701ce35d434086430c7e0134007800101b207046dd8113021604bc07287150e2e1fb4513852b0aa2145405a8171043e088c0058abf0106111c3e08502825f003c102803d0022004c11d87590fce146c05a821f0446002c0978082816b291432787d8809b1ea437d80b7009a039438a80b51362058c3298a44861f0ed4189822d06f605bc05b831108b220d441886f50eba0394239803d061e0c3455a82790b1a001c04180d91b76044c08583ff00150c3e1da8311040a0c3c008836c861f0ed4188820504920dec116804d0dee1f1c2bf86710c160d9438885d9061d0ffe0558443088e250a0b7c3b506220ffc0b782e50ca60bcc45943ff876a0c4455a830e87cb16bc34443b5864a194c44a43a58f821a9a1bdc65313390db6009823a86cb141c2858653157d0cee3e08a66861f194c6ef86a6861b16ac1868cf718910c3632e8b1e8493249c49d8b6b1261076e1a1830f04921e1c0ed825f06f90926062802708e20d2a0edc303061e129c0628343004e11c416a834b0f0e0df40ed88350e5a0414084820d8262022455941db804e0d0c18780c5060611c41a5878706fa1c5c16a8473094e27b453b86890c7e19043388249053a0a7c55982e3041a04c4191810501ca0c44392872903be076c0208205016a1efc186840508c50926253868903c203141818343067629b412480e7020a1ca43df8463072e1b8c3d1877d0df20d5c03d80e5069b0054026434b894e1c9c08280e714da23341a4c8c31bce299a19dc65311910cae33984950e190ca63298782861f0d0c2388308861b078453b816b13610c26329863912f90b8e329893285ab215c42d884f1bca299a13bc6b914cd09260f485a90491098632988b2849319744c58c3d14ce25da106c8cd11862dac46341e98946383a0f0c6731b61066e16982091509059602a80aa82770bcc6f6409584ee020a048c2cd1942274a046c04900af03440c682e080931b7c0fb817d05b1010e60287c7181628ca013c0430cae009a023c6470a35009e01386550085009e046897100522654021802706da012402388e71b3e1b0c2258091156e26b43c48095112a130c19d850309f2232409b837300ae136c690409586da02344b8804711ce010c6cf8029132a009c361844b01222adc4d687890ed626d43b68ac70eca1fb40648049130e050c1b983b5131e03942828283004200f404a88c90b8e18d4318853b0aea176429281db116502565248057116616442ba8b1880af0a0c14886350aea22ca024c36d004e02340218971005226541a183491202011c4738d9f01921b0c225809100ae012444a4093878e0f7202bc6c300ad0126024844b0d86239c0a18de9051a0a0c2ba86351a4212bc556409191ce261c51f818f116623242ba8a4680af0cac6af8dbb1a41) (q (ReplayFast.packedGroup 6 0x36dc282808501b20ddc1ba805f027a0a0c6ee8473147a1fbc2b8844f0cda18cc17d85d91156150438740d98f0e269c5138bf9064a036202fc4a3092a213c4aa89270d6e00041ba805f0506230c3118571089e08cc5a4866882c7113c0b2415588e225da078c0e30d7a137c6808cf714ce17dc0788b35079a0ba458b40f18002239c42b895d126603240788143094e020c0428367120219d45fc82cd0eca1db44d687710e561e244178307060a042409c83730d0e03b412d8583081a2822078c6bd18c22254078815481c71964329899b0ca62f9426f865301c6263c54c8e4281c7194c071885712ba24cc4ca81c90cba1964701898705ae0004282853d1a9214540ba83ad08be1a2441a878f06ee0dd4610814305320a3c4598895119216cc17983390e720b940ca81631641072600087eb0fce1e3c417828c81c7194c5f286bd14ce0d9c67b85f70bb2137c6308d010cba194c0008987131e24046db8505010a1144078889502860314239846d0a0213e44a583c705d20bb4518809f013a2c44459854101c60724148830f1381072631e84a7120219d449988571192067c0e485910b5208aa0e4c4a70cea1a1c31d8835105e0eac1d6872d0fce05ec4dd40e38a82129c06281430cea1414499895d10ae0004071852312721fd43f784790f1e1cb44e38373021204e4343828b081a337a078c9a3039203c44e2432586ce0de208bc11706ed0c3e4d987ea861b2f94062800102860ddc3c3830d132a271c01384e50d66266c2538c650d12377448085a511ce0d9c1a5430d8d7a2f9213cc44f159906360a180011336063433a8d7b1201055654d815484570944102822b060a058c3ba87770fce1cac0c589ba81c719d425380c5028600041f7841508560f742ba8567078e22cc4c380e30fea1fbc3c7872d138e0dcc09c82790d0e0a2c0768597043d0b5622285f30abe104c355862b14620b520c6c9c906ed05a65fd8064812319d404840d3912a265442b893312ba0324272802701a61e1c4d389c7156e2fe40f4890117620d9c007818d18a60d22069c85712662574000837706ea268409e828f1192034c2d989ad11ea02fc5458bf902d21b7c480800f18a50c2635e8b8085c70d9c177428d86ee0dd409e828c85ab106c27f428d83d20784673425591920a646ef4001804e000412a899f04fb19344ce427982860314082425584aa19341a1825504e711c4534897c84ab0d0c00084710295088e2c682790c01078e2a5818503c505de0bb81bd0a1907f60368250829725fc13b899a821712740824001804e0004085885b12ca23ac49d84711302052c1a2834717f226b412c899d038a26620a5c10b004e0d0c00088eb120a267423889810192008449d896510b611cc4a781c5133207f445b88fd02960b544c588cd028615ac44c81a1064e2d9c3ff8dbb12ce0ef43eb41fd920a0bec6c6864f154a15dc177898b1326020c0dd859d0a7a1414226805507c20f8c1e383a30a52270c28a41c58192009c22c864f0d92262c5e888b719b233b42258bd30ae20f2c3b58ad31325042e0858343038a11c44aa8927109e07f41a2834717f21dac4d689b5105e095406ccbe508e2009c22c85ff01b21f042f985f10d5236dc0e6897909c222ac3348223046609cc1a441fd821607145f28471109e249c4aa80c90686009c480827d08e6250c0fe828d0296230c16a8bbd064e2d9c62742d5853e0df452582c18f0e061c4e381e917610a3648088ab09560bec6c6864f0aee1f3404189770b3a14f40068d6b0692063c2be8ab683fb042c0e2847108e6250c13e890117ca213c493895506860b04146414b8b4a032401389a903fa04f40a58cb285830bec6c685770f9a020c1de800c851b3714455427d821607145f284710686009c22c85ff01b21f042f985f10d5236dc4bc84e10cd20734455822304660d240c08ab70ed626d4139c9c117b908ce22482c109d1088e2b886f083fb06042178a1d156d07362b98e2c838b000408585b081a720bc0f0885712ba034a085c34304ee042a087c6b91b4d042e013834309ca042c119822310ae257408a810f116623f40e285f90bfa11cc290898712962afc2ab83cb03a2020c55481cd0ff107161b78001060222cc26f895d10ae08cc11180c9068611cc4a581c507ea17ec2c682d503fa0d1c0968901051a207c5b380f883fb032401382730a862aca0e2c6090686180413e82ee821f0d0c27281150bb2137c4ae8857004e042c11981d708e6252c552898f038a0fd42fd858d05aa07f41a389010622207c08780f885ab088c064834304be0d144808311103e043c44a8143094e0df408bcddd0f0d043e087811716f2020a0fec22303fa09ce5fc89ad04b320bc12ac1e101a507f611184e5004e24045598357103e052c151877b0efe039c1be879b0f921e341e484d9065609520e2c4df046611cc4a58aa505aa263c0eb85d912ba215c3048223000219f41a1836f1272180423c8aa904b2020413e827904e60f1c12a834712020c4440f80f7090e056c1a084fb07ae0f640e281fd14710956010802701a626b43f88a8b17f2191c16783570a5609543bd40d38f1220bc06942d5846618241a183ef07e210fc3008259010209e416a834712020c4440f80f9022e043c27d42d587f20fbc4ae88570466088c06482e3112a03e40a1881f05aa) (ReplayFast.packedGroup 6 0x25c40b3807082430b3433a89d302aa1d944d687710f1220bc18383751c2a1a02038c007116601c4090899b0456239c499895d10ae08b4056890106ce1aa41b3800112e2053c26f889512fa045e06184a1022d048600089710242059e09b8143029a22544be84bd172504864cd89950456239c090889501860d0c4ae88570d261aa453384cf12fa12846ee81550f0e1f74711837d09e20a3c3078ab30d1204c441a872d10d504864cd800112e20d0c4ca822b11ce24cc4ae885706de1a9c3548a6709c225f40a789010cea0d141a3810f016e031c05d812116a616342c485fb131e020c03782b904a205d40d38170824324041668675132a24cc4ae88571272131403a8121010a1c1c36d865b130e272c38e412182c20482087c9d302aa2f344d6849f09220aca038c0071166266c11588e70002059c0a180c301fa0aec1b7810f12fa057c250811706861a9c3548db70be2138449c8071089208cc0f980aa82cf092444a40ad859a19d41bb87850f0e1dc44d389c7060a0c1c4e98a9514821a040b38583015a11fc06381968493001c459822b11ce038c48082cd0cea24cc4ae8857045a0004087897d029a09241bb87850f0e1dc44d389c7060a0c1c4e98a9514821a040b38583015a031c3b040e386ce038a124c00711660d0c0718901068e0d1411588e7059a0004087897d029a18244b8893312ba215c1168db7010a0a9c62c8bcd0f0e031c32d89a711e2328c4c340e3864e1b9c2e480e2832b12f40d08268828f15d40d383b716b5001e0a38651028e19340008973000e051c45483f712da2234460864f12d6194c46e80c3031e0b843b589b51a9606544b74147800e22cc0a3815b800232ba0a3c00112e222540a188c91336051c14c85a506fa1e1c4d389c70cbe239c0618d12828f051c4cd889502862324000897112ba215c3498ddf0942197c47380c31bba045c3c3837d052e0a1c0aa8ab3026221ac394872b135a20cc6ed41559482275c4e94147933622540a188c906de051c14c85a506fa1e1c4e38689091a12844be84df09f213f4053815a828f22544cd8001132a043c4be84a112e2050c464865f11ce030c6ee81170f0e0d0c1be828308ea252c2ba81470cb6261c2d58d9d02a9051e5ba84cb082210aa087c971166a043c1e685f309be2f7c63082d51271043e26f830918c2051a003c0070c9a001c000810f03931944460410f800e0004087812b8ca222a2087c0070ca2001c0008973032a001c327800112d625bc00a8969039234ca00ac10f05f609245ed4007800225c432b88c90d26266c11588e704e6261c003818f0b5600044b8893312ba215c24684bd098a12d4691897d12721e1c3ee814d025615fc62c83771a161a2414b8287156604c409a86430c8e19244148835105e120c278876f0fce23d4636851a800f23244cd822b11ce09cc4c3818f0b5600044b8893312ba001c0a681550ed626b44da882f0d0233cc34486430c7e19cc24f851b0f460e8c3ca847508d20ebc05b801515f905560c785ab000225c44f08d1505c2191c41780b70fce2b6a003c8c9133608ac473818f0b56001c08dc9010cea2a2454a4007933608ac473800106ce25f446485ab1266257407e869309be299c003811502aa09542ec825914be04dc4c784fb06d617e408d808284e700045eb425b8f4619cc481412b859a19d43408ab9105220d414b82870ee21e3c3b7812b13a62a5438380c7017633ea12cca0706fa1e1c3c589c70f6e1a0467286170ce60ff43d2422b8002192a0e4c5ab186a0a643c38ab9134e190c4f041c58b56070e0c7823e831b063c6b74165832634120aac4dd0915052e69585ce81c7068418883ed042a2c245f3405f809e069401a4001804e017c4ce80e30c9a194c4cf88eb029622dc239894f00022a944c9400180be009c0718999133a19344cf893b10b625940e4864f1316167432988eb019200046a485050a7a05fc0c9851507562ec43c3837706ea19e409e828f04b226b4478414b8192017c01389991276259442d800118420b040e140e380be009c4ce8da500be009c32981c511d503662198610812303644968a5a80bf017c071800101b202440a58787134e2fe4480836717ee1934139414b82961934612897c829730944bf409180be038c048845909be052c54c83bf0c9a390a0a5c4df01e203640108459029629a4326866106ce26544c785d91202141429e8bf90eca1fb436985228297137c272899b02962cd435c8bd481e303c4079c64d175503c65fa899a81b324b447340918c12017c048864d0d6e3912048c05f17ca182435e809101a71934722409189be1af4630899b15460c24721405f81c6000422c805f01222f942ff864f02aa167423885b1124e25544278743039222ac17d8d71010619ac2ce8979199a352c6c4894302ea230c2bb86a28123017c33e845909be024413b8b350d721a9413f8083135e14b4174866c8123017c33e80e311ce034c186818c80bf03c45f286b700be1aa40b280e30c9e0554304800108e216c406c8367124e25544bc802101920ddc1bc85050456050c09e867517f20b3404885a90eca114c22a877101e5017e0b2805e845703240ca88ab178626dc67641958d6e07320b2c6b70ab617cc29986a705ce19b202fc4e101c6193c0aa86b70c12000423885b112aa213c4bc80210192))) (q (q (ReplayFast.packedGroup 6 0x251c239887686830d8435a86a886770d641884297930626342ce8296867321dc48a80011c710a5e287829711c622bc6f78a2d02390cae0d28cc2864b0d1c1a28c3914810c3e27b838a857b0e541c782bd14250b0617c8d5085730ae4160427f86b209fa164c9ad105e2c02153c31f0592054c4ef8a13054d0b261c783950592284a186caf50dd62792184ca6b164d0bce47982e085cf00cc1f142d9889e02042ba86331a7609e216ac9df027a08540868252858325b4238887685770b3418540998042026215cc651131d0ace33984910cfd0aae2d2892083070a540c142a7856a0e32151c4f707290a5e329898e844f0c6c188414b89ee1f340dc831116ae03e405a822707de17840a58256821f0614087428d80e6161a143c6bb0d5109fe17b87cc84ef0c9c09e812484e7009c0038992815b271c5138185015909a60b288f484cf02ec133425980d22462026ccf3009a07843d1402d805a10641e2425580420b3433d89e884a306b46c3424983020a5416f8a1d047905c62508170845708ac4e042338cf60c1c54280e901d624d206fc0df045716ac411420d8b563552101c3b9076507f61d782110eaa1e5a0f9c5ad047a101c28e41eb8ca2267208ec11d1646191c26440698ca2243c0348866839b05d40c78a1b040501a62398917121215c4433806912121944239890e80d3194448b81cd0ca6234443380690cda243c06482fb0c9e22845e989130796062448b844b00d236a448a41e3804214142a08d7f1785073648888670ca216020d9ca3505bd065e313891c80d3194c4688d53122e1adc0348d42832b1fa44e041718b4a1a220b3c44f0c65056e1ad8da282670d4418381330d35051e16689e0828708743a48252827b0c9c4ef82151ba5011e2d58a43106a20bc3b787e7008e0b62097c02712ea000443f4127869e0c14132869882432dc4546411785be1f9c32384f4822b0fbc1fa85d2821f051425085ab0cea1a1c41a872d0eba2e7c4df8207050a08d2081c3ef07ea1752071c29503c5037e2a68c7e815b16ac55d408f830a16ac2768c5b0c7e1e1c513851a81130bc41774071836600bc0158333023d017e0c481ea802304bc40f4007800e19340084015896a049a003c0110ca20044000897300e202dc32988dd1a5a031c05d8011000222a417d80070ca62374446805f12020b3433a8011000222a417d8923109a2544003822d002a25a40a680ad06860d141a387cd011e1adc4b78925034a022404181a505f6248c4268951010a0ae46b587071aee15b436d896d12d605fc6b7408980020aac0e5808915d5023e000801512d2248c42689510c9e07344b5896f0b3a1c7455c883505461dbc486405f86ce36340d083271b76020c4928073034a0ae4410805f105a105c39b4071800225cc0038011000222a402d8923109a2544116801512d2053403886b712de023c0568347021d023e00a896905f624041b38d8d0f9a020c4928d6b011315dc6da407180020044454801512d20534003805b124621344a8822d00e224040568347039a043c4b7407185f60d9c6c686a915be073435384e10c022d9c10e80f9103d016e0008d32802f16744b5401182b60042009c5cd0b79004603888b31266257442b8007045a0dbc4cd822b11ce0044009897d0daa0534056890101c6045c44a40138022266c00380710456239c00089711266257442b869309ca377c0098137028604f444a81951202037c090401380e21af4008899b000e08ac473800112e224cc4ae8857045a02b41bb89010f0e0d9c4d389c7002602dc06186dd1129004e4cd82db0c862742008c99b000e01c411588e7000225c43498011026e050c0a68371112a25f46ef81950d7a240433a8013016e12f459a84df0cb611a46fc898708660f54576894a8027266c33a897113ce274a008c99b0456239c499895d10ae1a4c008897d0026030c2508ddd02aa1e1c1be825f002e20d453b82db0eda1cac512820d10d5005e12f80c30ede1cb417082db144a21ac1678017011204c44784013800e22cc038836f00221b5444a80e312020d1c1a2899b0cea25f411588e7000225c4499895d10ae004c06380bb00b6290424f84910cb6261c6c1839d0dbe115c0bf874680b702ec06382cd0c1200840008971116624cc4ae8857045a20a441a88330ee21e3c3b787df06fa2a54153809708ea252c0a3898702fe016c1f48a5715020c2a02dc6e10ee22dec382830b13d2141c5404013868e0d14038836f0daa1824003822b11ce257442b822d13a62f343b682a7158e023a008c00700e21a4c27286bd1bbe215c4ae8933133608ac473805b0186004c48084e506861a4c08a85d90021004e4e9834702aa2f344d684a909320aca008c4e50456239c0008971045a0c0c32d899b10ae25744998013106a2a4c6728815018600044c38e030e3a1a24403864309521f1457e82db0f521db4381872b08ee00441e9861680230a3c1518ab30262040c00880668027030c3c7876f0dea1cb41be82e105b6039414782a3059e0b440098ab30dae04c437e8105020612a4033405b933608ac473800112e222540b380c7017622542728343133625c4499895d10ae196c08a805b130e380c2ec890104b219d41668345068e0a8c662871c82cf196c02d8987120219d44e989d70e3901c60ad8070829f06940fe40718002) (ReplayFast.packedGroup 6 0x103625c800487fb1304002433d897e0012195c6bd00090c2625e800485fb130c00242d58d9e001213bc4bb00090916361800483d71b3400241b18d8200120abc157000906be35c8004832f1b1c002415d94ba18ca017c6b10d8600ba097c86f03620be4437812f0cda05744378373127e11cc0cb412f825e06bc00241b1921600040cb415d90de0574002895d035f11c40cbc65112a10576437815d12ba1944327895112ae00044858197114e3574239893e832f0004485895d0852109423981e3127e16744ad82f9162d04be4ae86b90d9a04bc4b2415d92ba19344b0412f804e242a08fc0291315036e328812e805f00bc097802703d5034625080c316e501c62ef87e30fce27fc40782a0805f24643288196805316742a5802583120472002c97d0ca225a40028418801b336c6d680d11a21001619588f90052260423d831d06ba2df4006832b11f200a44c0847b063a375452980291302001435d897c800b1084012888f11be00bc19588f908f625a4253802913020bf44bd800511562d2c43980db02ba027c04e807102ea06c455b89770b3a152c375407192d21084017847b065623e410e831d05fa19f401a8257082e173c1dd8a3c805f1d2423d4025865623e423d8025067a0cac47c847b0052260418e835d16fa0034039802500e2085410e802f084219f41208277103a2d32038c31d081900be18e89df0e923702012c32b11f200a44c0847b063a0d745be800d004a091440d402588f606c40178749035e01cc18e800505aa04a40388025023d00a619588f905fa25ec4b4847b0052244418e83fd0612108c44783590e920b541c5442392fa194c46f89690842001445584a7019e108c5a8430992fa194c46f8969084219bc00288ab0b220c2444780cf1446108e41a876f1bea0b82184c32b11f225a417e897b0052244423d83fd06b20c743a4830887fb25f44b482fd12f600a45ac427788f601cc18e812904ee008c07b808316fe19a2195c87312d20ff419588de87fb0bf44bd84210cea001445582cd190e11fc4bb414386ce0ff208fc47b023e050c2934413837a1e64618432b8ca62f9217ec96910e62f9417e85710c450bf64b4887317ca182421b841317c9070657a8448827b18a459440d785fe3512002cbbb08420014447813d12d2035c47c8675059a2c6a09ec65112f9035e00280d702ba02744be8443122211ec18e82f7056e0d641c683f716be111c61b81bb027a20a43f68d4717b904f623d84210c6e2a344bb859116a904660d3824e81af110c488847b063a0adc08c400588f6110c48882b70666001447c80d7023325f417f8b9081af11ec0d0833313be04f4086832b0019001623d844312220ccc515887308f6110c488800511be194c17e80d7092d00164398421059a00143ba8771135a20a454589ab12d2132421140058886244408c8005070e12aa002c2cd084221cc493884f085a26ac41488350fda27fc3b78a8b04ce274c54a8969018e196c4bb817f000a1cfc4be817f02ea008423d844312220adc0eb8447186e300c0e08d4704e51326210859d088e25f2216c47b0886244419982b7099611ec221891106660adc2c88be713be00340cc88008233108423d844312220ccc15b80b713a626b441789ab0b222f9c26484d7023210b412b44d788f6110c4888333056e132e17b838a8993164416684210cea11ec1998343060a08142648252895710841a1847b066612ac264c06f153912ae16686750252047c2468b888887110c439449797ca25a223dc47b1775122e11186ac891334dc19d447b918611ec4bd897d10e62f742448437031e10842d2811d0a9614f445581cf0886244461b8b5f1a120b3447c4489831e10842d2853b023911fe327897c88f721cc4be8609088e10dc2b88a58886f19b4328843716b111e60e782f7162211de54e83f688af129c34444498dd60b7a223ccfd0f82009c4c04443804e260421fc1d7000d10de000896888630d2c352441d85ee10721dac3b50b1d10be1d986c5058a16dc1da862c8337066c119442d83320032211c65b12ed106620c8910884338dc4be441d86420d6418882a31a9e09b45574419800221ca1e9c9ff0e9e0dcc1e9441583ae0bfc48b8879004e001c4cc426f871e09bc5574413800211c467e441184320684441440d8e920932088c6511329005e00b896e804b0c9c208841b00e604443a4841d04ae269410a8025010510263fd8001124a19443fc440586b2100652e839087ff17dc1b186aa85b3148416c414b8a42052a111c52104450646290819084e735dc13943fd8a422a7a1fbcadf04e50fc6218827287df2ccc13943e98a422a1a1f2cbad04e50f666d3827287af2a9413943d5992209ca1e9c9f904e50f465508272879b2ed413943cb975209ca1e2cc5104e5074e0e9827283a3074413943bf879609ca1dec5f504e50ede2fc8272876b17bc13941cf839e09ca1d9c55f04e50e962ac827286f3159413943738ac209ca1b8c55d04e5075629081d486db1484300436b8a7209ca1b2c53304e50d6e29a8272869b14c4139434b8be609ca1a4c5210af10d1629083cc8673156c139430d93c226dc6c44047831e011a15cc5ab06190a5e33a8e0084e7263c71c8297115e21dc1398915057215544bc429783ae19344c882b912f20ce41a282f90c9e2c5c14b43459c72)) (q (ReplayFast.packedGroup 6 0x26e20fdcd85052d070e1a18361176e267204cc8e708b2008417b887b10ae24cc28285ab15ee2404166867503861f8c3f587e70ee227a43b7882f1b9a1a1c06180c7017611f404c87090e4238741048c468387239c0c785050a1e08b417b81c30a2e252c29d81fb1ada082c60a81b6848f06c416a899d1aae265210fc393071a055c19f41ff998207fa10dc99b06620d1a0ffc09b11660bdc0b9887b03f2197c4b8808908e62a7402a894a82e722cc27b809b92320ecc43d408190f602041d9891881030dfc30488b301020f5c4a5817303fe174432b809a84170bdc54e84f7161d07fe459837f0136197c04088c902e6261c17b887b11ce063c1fb841f12020d844ce8a9d010a0d0c4c385490b42239c01082cd033a082c0ff87648417051c47341ff8cf61dc44ff8305060e049c09986990d36081410580e70bb2133c24084b30b1e087a0cec98711ce24041668021133a182442b893313360fc454683450a1220a406380bb0ee227fc36f8127026613f20b9c2f7039e0fdc1d28a9d033a07fa04dca4d10f5020617b84770c120f041bc894b074a0adc17b81cf10f602045b482ef06c21fe43e181990436027c04d80a302e6180c1b5846b08f2091c562868b0b9e12ac20d847e88f3095c1c0847500090fc64c386091336380c28b87e913550f0615b82f7039e28ba1bfc8b3132a21ec1d9891908f2252c23a837e8767009c003899c86ff0ecc0e782f7058a0b542b28d6d07ee0dfc3fc801d07e202a4235800486931094222847a835b10b41a44035878206b401a417f82fe26ea2c3c36706220c4c05a848a8b072a7421b844a869310dc1a44581805620622bec2cd15c915e616682de8adb0b544ca434591ce24044cd8e030c3d02361a284ca809b271c046804c868f0bdc0cb855f068d159617b82c50aca0b541c6456585aa157a2b1c50d127915562d58554883f0bdc0e78af680f302ac31a841f00f111860f582bc819b03341d68461031515560c7811c8aa710a4225401d953a2d04041401b803a006c170408d817e0232293c2f10aa910c6212843085b3111419e89bc8467108c26c8232858f0b1c16c423387fe020a00cc9ff0ee219bc2d08185052a152c63e8c8d1b96154c635817b03e6147464786470c8a022c601801902662e9429382330ab6126434a84828ac313dc1c9455f953a0564151455d8ee2066a2adc0eb01da14c21a3c4f7071904fe1a3813e812b095c127809d01291566329897086470d6419182f10e920e322a8c159010508c621484490899073617c86cb039a083619c866c839b08340e688a9068634cc365864f12d608c444682a711ee0b3416088c115aa16ac4b9833714ba0e32118c64f12d608340e688a91a6606241a186cb1a5a08c4326897305c21dac4da8bc31382164446082bf072615444a0857108521eea2a8c20d06860734454864f12d634cc696818905c21dac377854110e2012c57181e6846334cc10681cd1152193c4b5818910e215444ba87131c7d07361a188711a6615444ba86cb0c120dbc16285730726193c326896b05de25cc0e589df010622340ac809f039a1c4a106c6cb041a3604454420d90e234cc010855112ea1b2c327864d12d625cc0c485410cde155c4a08345009608344468d2d0e260b843b2876b13fe1bbc4da846d03ce017c5e184cf03760a0c2c886a105de176454e84370c6108362a8897512e619bc69986cb054e23dc1668231041a2b522abc6cb15e10b0619982c084630b3402584e511822b0456a87650ed61dc437783050462241a2aaca5d0636353a2a8c2f90aa21b2c33645518ae22504143854388ea21c2143c42306c20a1a29cc67513b112f62ba84bc8a6f108c35442bd863a0af41c68159142514d633a822a89af10a41b883bf04be135c22583e1167a2f2a12fc2d504bd0f2e1df83cb08d902e607580b9020914ce26784c284b70ebc3ca84fe825f04bc12d419b825e066a192c12f0649090e0978242809b04bc026410f825e043a119c12f046514c609789b0873b04bc1ce42a5825e0a92296c12f1b3114ae0978d828a5304bc4784527825e1bca290c12f14110ec609783b087d704bc1f5451b825e1b62286c12f0dc5142e09787c68a0704bc3d44501825e1ba203fc12f00fd13fe09787a289fb04bc37644fb825e2aca0eace0d12e105b60b681d489f3106422544bf832e12fa279c159153913b60dd808889d71fcc204c00b00121022274c42d07b9139643284e38e920e5226fc4230861137643080011179136e35f82c50719136621681590009135e1df83da8997108c236412f92ba04bc32988d887a30d2c1e843cb86e210a422483bf0796080c1ed440d8832103422644c9886e2942261c3bf08d913062118c60897f0cf434844bd885218d225dcabd02b2297425cca9d071912c61b884af8852112c12fc159010629741de863280f7097c03d42b983020ae2093c67b024d04ce33d8132895b19d4643401186ce0042151c2f705450ffe35f83fe805f1b1401744ab89ca1b420b0c4e502c1057e272815e892f139427140058a02001223fc4fb000911ee27f800488a313f4002444d89f20012225c503000905660ac80048893136c002444789620012222c4af0009110e2568004886f1144002442d889a0012214c44b0009109626e80048847137c002442189e6001220cc4450009) (ReplayFast.packedGroup 6 0xbdc1ac81b905de072c20e80a304fe020c161838b01f2122404e83f3034a06720c6c4d1196d02be13580ae82ff0a6c5474173914a2b544a240a385ee028c1ac830e82c7063c28e414f8d8a09dc257414b8656130209ec1970d2104ee338867309fd025e30980970c2104660ab8394805b00b41f140a984de0e32051c33b13be09d457b4097812e0a9204dc6bf07fe154423d4099988214a2040c1bb172a073a03cc32b0a6d01b60b284fe809f0efc0cc4035806a2184464865108e2230201ac8c9006a19344654035919200d40f5886100da01e4336804f117e15dc2b58373113623142ce86530ca222e44608b3b192e2f0a03cc8c905f200d2036c8c9006a07ac4638201119215c402788be80a70bfc6c0404f919221843288473118100d646484dd0391006631b8829106a20bc3ae87e700310046459808102e6026c04c81cb002200d44ce804f0aa2014c0ba81a303de07c40d581a9130e086c17b82471aae0e4c1518995153a0cbc21b807880a7026c45980990396013c01a899d002206ec040887b0cb2266c029890100da19742b28987005e2652036c6591336267432f8971065a0cbc464889518ca20bc3f3806d130e349c721406d805e16ac4ca8ad70276252a035c6c50321013e027801080a70044459809b05ee007404c81cb02e602041ac831b164e197432c838b198202740a5403581360044459836102e60bdc04c81cb006a013e43d801f8cbe2fb2008c8b30132026c0b9808110f6007c4b880530152004201ac1b1027900460e5808305ee0d846dc88e70042072c0dd804f0022131c1c5899b13be154405388950b0e12840618901148220a441a87ed0ede15e423a81751296358c6a083b90a76261c1ee85051899004604282f706c236e4007899511ce215c4998011045a0cd4199831d1ad601b44cd88951202030c01a86a90726133c211813709422c0441a883308ea1dbc39687df129615e42788d41086a05fc4c3403583620e2458081450942206441984330fbe11d4278894b099e370a008c2f706c236e4027899511ce071c0e588c900221ad40d8899b006a0cfc08c8b9b0916028a01ac04f17162c9c03580351202261c33a818c823323244cd88e7112a05c423a882f129611ac3f38d890cc9004617b83610d520e4c27089df01f2004432b833e81530d8400f8971038e072c17b8b990d7e136c04180a7013e196c054857504f237b412582e7036d02a647382f7003e25c435f836109b6072c5cc89df0106196c4c3850510f622540618021038e06ec4a5853f1b72046427080b5147617642f8852512721fd43b780a9119200440c78579120102a618e80a882331afc4f840a9959217240a74053916602040b9809b0132007c0e3887b012a014c05482f70ad209443fc405380a6072c17b811907860b542a882ed072504f62a883928233046454e8381058d04662ba82f701520b1c6b1844f1b720e242c040a985ee0072029c8e7133a25c40e381cb05ee159432b899b01520f0c2ba8119112a030c0a28d29106a1cb4512805d02c60e2c6dc8053077204f41f14163953a0e1c0b1411985ee277c1c58a9d1bda0154227858113c606da054c2f705da0e3204ac8b3010205cc04d80990376007c718899d132a00bc5eb8986805f34e431b401f91ce072c0dd887b0192007c4cd802f132a02544ce84710aa202a4239894b023224040d38333119216942be861f130e05d469341a79336225419f84a71a7e261c0d38d2682330bdc1ac8b271b7222546a084a71a7e261a054c2f70716157c1a1835912020b340fd81191191025643d81cb012a11c40d840a386320fd41b6409586c20bdc04a8392805f21ec0e582f7005e2e6404ac4710aa100be0178d4d05a900be43d81cb08e20bdc2a88393153a0b1c721401f91ce21ec05180c9005e10744808095119202a40e582f7003e2e641a08ce3014e0abc31a401f819200bc20e8901012a232405481cb05ee007c0c88393027b029c04140a9859a14ec2ba85691296261c28283a70279007e4ce802f083a240446a88950cfa215c4998343153a0214163894b003e03c204ac2f7066a2c142e38aab098e2a7404a80a703d9028e43d81cb05ee02a4480835908e2028a0cec68b04ad02a64ca867d10f6239c06482f701520d8435a8b05119215f407840a9839602a41a182f71a9a028a0ccc49708d902a60ce887a814702a40414099916605cc04d808103fe02644b888e703aa387c43d819906860d841ac8901014606764ca88e7133a07d45db40a386b224041668a9d05ee028c0178b11130e252c282853f074e04f446481b315560cd42e38175012906667218359153a02141b082f704162c4402a853b0ade26540fc8e0302ea067209ec18f0365026604c8e2a815305640cb8392814700bc2b485bf015218d200fc0c3059a14140c7853f05be007c2ae8764813307fc47388b301360bdc0b980810132232470f8343153a0d841ac8901059a0d1c09e81590232112c05480a3142e06b208cc361133a19bc1ac8901068619f41c082d5132a070c420883b0ef2271c1828681040a164408c8e02827b232433e82f7068a128444a833309ca054c03784ab02522e2c517819902790d164ce8901059a19bc1a288c8868f0d6448082cd06c2267433782f711922a741a1848d068b29044148771060a081453240998132)))) (q (q (q (ReplayFast.packedGroup 6 0x197c44e4269916608b6016820a844b132c06d421f8ede15e2006c76510520032107c2c702e506ae17f81aa841b111413840db933a036c43f865113dd036e06d899c823f0c240b940db90fe047c06d891c83eb19243208a8905b5047e08f88b705f607ac3288d4519b1077e166867503e904be14f8c590f0e269c4e3859319ca36f4097411f933a00b44cc837b11d609f44cf81df023d070625380cf0381077e327899c83030a540c085a682af055c0b941cd8a8e24020c3c2d50aa200d20bcc20f0575026654a818702f230346078098801b02fc0f081e919ca003427f41a5938e289c63f85ab0a21064616a84b082e722540c88247005a224c0b988810c9e00a44484173834a0bfc0b941a582e606940f58d4511161944446847310b906ae15b8346834b1944446847110b905ce4448027113210fc42e413b805a21ea08cc59d0e3a1fa427a40df8a2e13d4069c549114902d609880e510d6077c39489ad05c102ae18782c31b761022029c14d18b2292c3c380bb134e271c13480b4805b014c016860905f2036c03440538c1202ac03486cb01a619f40b981ab0cde04ec328864f043621d40e680530cda217c19c86530a0a06740c48a5d17661f9c41781190b56037c511848d10ba0a9c0ab8583043d04660b9813b0c1202ac034864f10ea1b2c328821b039a19b419c805310be194c0ce818917661fac3b781a502322cb20e6c609015601a4328821b08de05ca09dc609015601a409d847302e506ae0b98609015601a4016887f0ca211cc10d41738c1202ac034855702e621b430480ab00d21944238821a82e7034c016894f0cde247c425886d0c1202ac03486cb0ca2193c10d80530cda2514452853b0672194c282819d019206240b9888b094e0ae417086eb034a165c2d4806d0a2505ce30480ab00d21b2c029866d0672193c4a28653033a034c1538119120216ac1668172823318240558069035a0b1c08c41a58c1202ac03486cb0ca606b415e840f0339034e30480ab00d21b2c069413b8ca2073205ac52b1b7e04ea055c02d01b5027601e805e805b00b405a8609013a01a4328816d0a86182404e80690ca200b40b6846f0169027e36f812e805b00b422786b71b6d016e0618b24805b00b42b886b7034a020a02ac87d000225ca016c6b703561adc32785710ca200b404f80a507c618cc31a84e11ab2105c2f88008805b1adc2b8864f07a2194c02d86510c120274034820d0c6618d42ec8591044a0f1c016805503c607ba016c02d0155015602a81c6844b0f841ed80511ab108362b880a108d60f8205ac4230d6e02d40d5c5710cda0ba4354416d90da00044a040b5811a06aa04ec09d0ca6016a04ec2f9016a1adc0b682d70c9a02720b6c6b700a502d635b820c813b080417c8a5d1732347c51d85f70c3a020c4ef809d06c20be435480b505de0fa40b6881f1af9082e10588b083df25ac0f78912805f07640174035844a00d20ccc22d033104561168114843f08b410f434788c200d215ec2bd00690c8e1918034868b104401a434189c600d219fc3d500690a36146803482b7056c01a4103845a040a009c01300690cd63738034833f067c01a41a1834200d2199cd6b00690cb6116860a864f2c4c01a432595d200d218ec74900690c6e4af803486332d9401a430f96ce00d217aca6b006901be0378034842f085c01a4213842600d2120c24100690ab61568034843b087401a42e7845a1752039c0730069086610c8034856f0adc01a42cb845a0b2a129c253006901d603a8034845308b4114424f849e00d212bc25700690b1e199803485870c9c01a42c1865a00d2149c045052500760ba8d630039082e1058994857f175c01a420b857e245c105843f10f10afe43c82c1057e10546a284ee8583194410d42bf90f22654000891708e207aa158ce11132d0abe1588d46842b085401a424d849a00d2154c26f10f90a9621485670c690a3e1908312850f156446e427f80fe0aa213cc2951959013e349804e81470c8405142778a5a0a3c27e4275877e0daa138c44908a106ce219844a80db191422e845508a601b40d9425f88520dc412f426f8c9a21ea128c4230135092e2e18034848f194c0ce4225857e0c741c8421b839a25ba105c999004e01a20ffc027122507ee33785ab0d0d07e6222833d127107d62d28c848017002c00483a083e3320454a41ef800221d20f6c0210cea0e6c19241cb852a333a0e4c36f05ea219c010849b0cde0bfc34188290c9e21d4237886d0aae0f4c43c41c7800e217a0e1c429065611320dbc19d11cd068e24d867e833b068c43184731a65016e43181a3033a0a1c02d88d0835b0afc01a41ab8d6e137a0d4c31d0069069e25081a68347068c4688d330002218a0d3c149140d06962fb863304e21a9a0adc31d02b5068e46b81a305f2155a0d1c8e511ae193447481a318f215dc2b5889d11c216743338d33034a23ac33787a10e9e00d441482c10cfe129c44241a586c234bc29b41a385f2193447488e50cda193c69986bb03d62384475849b0b3a19bc33f88290e9e298c23683cd07ea125a0cec46f1a6504660f5811883332ad4112827506c906463268896814f0cd401a4095935a20bc4d5406b85ee131c0eb80950d8a0b14151838d06be2a74053806b0ae6004204ac2f7098e0dec0eb864d012903e60618ca48147) (ReplayFast.packedGroup 6 0x1e01380db000e0a1c03c8053002a05cc061805b09421e1c0aa8ad1010a0342029c079029a0a1c01380db000e0a4462d89a9053e0a9c3c380c701760b3c2d7859b0b4a271c03e8085013d005600a828700a60004131808d12020b0c0d08143051a0e7a046c00104c6023432d808e813300b44a4408d80f20534143802701b60234003408f850e01e401380db011e001a00ac00104c6196c00a408f930e2144495802d025e261200ac07906de0584052801502bd0236014808503b9005603c814d050e014c1d1802701b6001c00082630ca2119c2328857130e07740478901058606841b38335002a0fb203cc287053201e401380db000e000413180ab132901e61b7808c80a7026403c80530002098c0618b4f02a9026604c80530002098c0b9830908d1026603c80530002098c04c8b4f1481026601380db000e20a441a82390f1e1dbc5688099010b215c016885480f3009c06d800712020214061817300f2053405a848d0286316c098829e8287000413184b5098a102401380db0586097a098c787138e29da05ac053000211a413140799202009c06d8007000201e413140859202009c06d80070002098c04280798ca201e4055c029137101e603c8994810b04c40168143004e036c003829d0f1231641458c2506de075c16b830110ae05344d489010002098c1b382e303a60744041808509f602d40b9827b01550a7601380db000e000413182d7135a17a4170414386de009c06d800703ae0b5c016830110ae05344d4890101a205cc1618142826304c4000811104c504c601380db000e014c000826315a21e1c5a78ddc81a3009c06d800700b61e1c62c8c2518820a2c27d80b580b61e1c6128c590e2e053401380db016a001a029c299056a01f405b800104c6265415c81730cb6014a03cc36700f1014e42b802701b6001c16b836f130e28fc04682e100a603443b689ad07520a7414586710ce61cac417886b1b7e04c429042b9856a265442b80b7004e036c003800104c60dbc5c5865b130e02340a681dd13520afa15ac02701b6001c0008263005226e414cc0010ca2098a143c0011c0e098a126c0010cae098a03ec933005a24c202cc25f01b500ce32b807d04c50056039801500b211a40048033043a0932140c105021201842ad426b85e202a40444267858605ca131c9710c9e071c438425f86ce0c620e3c96b004e036c4b8802d087e194c0ce896f038e00a4719425186ce036a122c32b01b508e60108675059a0e6a01cc0370072079a0f6c0c31b8d07762a389ad105e1e243b282cd1a3622ec0f6837682d70614284820905a605ec0b581dd046908ce6dd817284630efc1ee402f8c6e20bc3f38d61005e3522094c12902e508a616a84d6844321d42a5887883eb06a418841218b4a04820f7c449000907a617882d509750786227852e81f303e40db411b836e28fc3898173103a046a0e1c54f005a252c2a68986834f12d40b9417d8cbe06da0a5c65f050d015602a891a8093099c17080c700910236016891904fa036c43d800112e202340be8151005a052c206893882fb00b413e816f8846036a046c02d04fa036c48c8425011a21ec00089710886070a046c02d02a209f406d808d08610546016860905aa09f46ef414f805a252c239887a807f00b432b826f12e200fc7214101903a05ca075c229050100fe01f8445048a08c2058c0c50186237203dc2ef03a6020a036c02d04f900fe03d80db005a09f4122802d007e14ec690806d058a02c431a894b083224e4217853f175501b60168d21007e14ec12288b300da19544c3854d1296053c26b406d848a00b42a08c67130e2974152403f80da03ac01f817281e30ba41c840eb848a0bf419b8dc8807f01b401680110cfa03c42db8659036e195c0168971019e008442b89330afe01ec06d818902a2240433d82cd0af21d943b6876b0ee227544da816f0c8a141428483b5040a0c14185834f06a203b4075817d08c61294080855b0a4200fc372417d874e0eac1d683b082df095422e851882a3091419082210aa21012096c02d002102c616284bc80db00b46908939005a091425f8331036e0c844808d8b02e609bc061865712e20cf418d802d048a19544c3818f059a0b7c3b589b501361d941fc8857126601ec06d847300da13e44a582550a0a097a04dc5070b32145a03dc423016201ec122809b09921aa2058c68d00f602c421b8a5100f102c60a8826f00f6195c0a58245025a15441a48251067a0b6423980b082a301ec1228232825b0ad45b6408791420004454407b80f600b448c407b80f601f6000826e80f700b4657404d809a015e09d8878809b21f42d2829910d2210c0268787101a0dd41be812d03c220d43b7875d00ae02fc024870100f6069c71184fd04c609ac0b784350c2d01ee0f088350ede015c4348843017e01243d78731105e1efc3ae8299009a1e1c1ba837d025a20342d2845900fa054427e84a71a5a098c0fa84630472101c03d407d83c220d43b7805710d2210c05f80490ea21d7414c804d0f0e0df440685a508b201f46c88087047a08e40c7817d0b0a07bc10889d30c9e07520f0c299108621a4026878706ea0df409685a5004e3394344829703d2078422b850d09361ccc3be815100fa0d5a026c9a700990a9e14f837d0c862caa14fc70b13c909f6013891884e3)) (q (ReplayFast.packedGroup 6 0xfb2112c251046507fe2ec815f014a2b62037cb8d00dd07de0ab8287072103ae08280e7062900060758000808b06242a5859d038101062d5818f0a960a5404c810311da1d64022804b008208f420580650e021e540fb83af053d071613c81c481a700b4079818f156e1dac4da89c101a6037e1b9820081a703cc2d5818f13e6034c32380de836303cc4a581c30361034e07985ab031e27843b589b50b821bbc06989f303fe22a4654894083ff063c4f0876b136a16ac04c84030136058c37780c908e612541d688a50a360a4c65e824883630e9c14f416f82de06c426c81e104990006000805503ae06be3288010810f194443d400180d2015402d800110f606bc17d866d19de089203bc26700ed015602a88a110be001c1388086838f271c344405580d200cc03480f300aa06dc00381c710f9015607980550cbe016a0e3c0070052015a02ac06908b2000402a887b00ae06663298029036d059e079854b0561034e07981c301a6082a079c0f3130d04860aa8167033103ce0ff80f3054609ac4c3802701ae244a079c8ad130e098c151826b01e626240e388e1024200b417c81eb130a1944336896b06e6129c0988875029e320c0d488fa8547251443a89870ca2337206bc1eb01ad09f612882ee84d7098c075c1b101d50486090898703ff21d42388e3c8243048413581c711c207fc4c38027005a244c15a815703d620d443a865105461dbc4b5828717f223ea090c1ff038e238459b898704d607fc0e388e101e6262401689850ca21ff4090426b930e38f413e81c711c20ab413581b102ae068417b856084370a1c10d42ad930e098c0d081b103fe071c4708b37115a00b417c8985055a0a5447d8ac10ed61bbc336853b18bd0ad60798989163e2a32156c1570362072c143838e8533072c143831083ff261c32881fe8373083c17c81b880ef01dc04141ff83fe25ac13ec47110e907fe4c3827d035e07ac0ff427d930e071c470826b041e055c19342639226071c13188e084d7244c131c00710e908e60e58238849f0a4415a40eb82de03aa0a7c34109e6053a115c331029a071210dc157080107ee0418153072107be13180750251071e3298986838b068413541b98682054c18e84b8829f0e341c782ad0aa101de10d814e8057094c127802b00ed06660f0817382be055411c414f842a0c42081c9ad0205052e41a882f0ede040e3f3889e8133063c59c4053883600b40a880531272162408182991202123401f802d1336014c04c8987013e19d4081841b12720544008822b02e5040e01f802d1336014c04c8987013e1644246860904fa040c4a5814b036e063c0e28b390a9a0dfa029c02d00a609f4081814e80a70a2c2428151007e00b44cd859101d6066448c81c7049a06dc1288053120105766e38010820700fc016899b05aa1644246842903f606dc08180990ace196c242848703aa14e448081ef09b215445098a5d168618ca081c03f005a266c0fd81b70b2212340ae84870886040c0ea8539120206a40dc415d805a261c01f899b03f606dc21482d508361644246809f1272063c2c48b390a7605720a7c02d0886053c4b8425b845600420fdc2d50852071c0fd856702b907ee32f841b007e09140f48103099a09e20a5c2d7029e052a0e3c03f038e106c2c4865d05cd071e2c4841b005a182412582451272015c48c81fb0886071a122c2c103d107ee016860900ae000448c41e183ba020a0e2c99b1296261c0db81fb0fd207120ccc24504b503ae0d0824c815309e40f4408d834208e2005c6c5057a0dc40548321014e078422080eb06e20f14046800b069902360cc808c81d7078405480a706420af436283f514ba059c04181d3078a0d7c07541e181521a3c1de82bd06e21b140f040a9857a0efc15e837106b61b1417682eb015107860f08082857b195c15e860900290af615e802d12e10af6237803e8573123424e82b584f61a420b3c37102cd01be0378124854f1084261406980d2246214fc18914f6340a14ec5d90bbe0a6612882388453099c10c834501ee0c5a034c0690ca2016a034cc7100d2219a0b9c22902de096a034c06902e6167462b417385320e8c329817311a22284239890900d203240c4854b053a2f0c27a8373077e191c1ef835b05ba00f45dc429d8ca605cc45088d10312325a14cc65302e62284034854b11a206240648c9b1a05067e2ec83ee82e7219c709817308e2219a0b9c64f1226194c468802100d2193448d859d05f6351461b866f07a620a454640fd833e08e203bc0fd00ed049609281728247048c0b9429185fa05ca146c3fd02e50a2e223817280df01bc0b9407380e605ca06ac0d502e5054e0a98172850f0c7c0b9427b866e05ca13cc32f02e501d603a817284c713140b940f781ee05ca089c11302e50436086817284bf1a4c30140db8d5a036a12dc6a501b5093635480da84731a9c06d41b18362036a0d7c1af01b508a61db80da84370da406d41dd86c6036a0e5c35d01b506861b080da833f17dc06d41618be2036a0afc34b01b5055635f80da829b1ad406d41438d76036a098c545039504be16684ac81a30b3418640b5879608a2055c39704b502962a58278813f00b42dc4099805a16d2047c653033d02362db83b480f3086c02dc263121d014e24684430a72033c1314007849a001a00ac0991295) (ReplayFast.packedGroup 6 0x1ac4808359043501ae000802704b2265416680b5036101660db80a30082116407989c10fd61dbc0c781d505c101060208059195e018e328807880b3010402c8995006600fa02cc64d008100ce2388056801701e44b840018066002c329801f000100ce018800b836e022402c80c300c60004250814501e600cc005807703120b843b6872b020a039c0d0806b0002018c079818905920b8203bc0c3028a1284051859d0d1220d4396810501ce01da035c06b120101de29c8901039601ae0d4831280cf043418a4059801600cc03180f3011a01640358067028626540978901063a025202dc0d50ff10166044808d01e6018c00580330002016c238812f12020be4114820f12e2016411280771272054c3fc80d503dd016e01982f9001600cc1078995034205540d6839102a6016c041408d801600cc056820f03420c74046838c815b00cc055c2f90021028e116801080d7083c0aa81ad00d502664e38a271585022604480f300c6002c01981b710f6015c04c80451ae5026643d8143037102260448087810e21c2044c0330112000442f887b028611bc6a2886c812b083c0e5838b02a601da044c85f05fe21ea031ce0900c625cc6c7800080cf083c18e806a80c700043268bee80ab1cf427f400b80ce018c14a80f30a9616840c2805500660dbc0008095001612840b880ad15ea21244148835105e203421a87710eba1f9c05282350a3e13d45f1817b04ca18fc32285ed100a202450a850b0f02084407683070906134c1aa400b8016197c005803304f2018c000809501e6019c14a854b030a015404c814312e2126c23781a512961d1440682ab03fe10cc0d082f1011207440dd8a4503ca0b9401e8deb1b26036a04cc063000202540798067052a152c2d081850016015401985590936069440682ab02fe02940ff84350472240433a82970232372c41a882f0a0e1d743f382350d3e081c03285ed0f221bf2031c00b15b203cc04a85ab00ae021403e8067030a0154019800102aa057c11c89010cea026405184a1028a1a1c57a8829106a20bc3b8872d0eba1f9c05c8b9f02d62efc08786450182013436f820709fa03a41838107026a018c241839c814700cc0aa81c50015026602a815f0066019c06881c2812b002c040c2d7012101064cd802d132d002e00080f3036e019c020800b010202542a585a1031e052c0b8887d0ca211c44b940818c9a002e0208067036e002c4cd8001094203cc2d58055006602640e1854b132a057c068400b90ae24cc0db804100ce03cc0c780550066000400589950b420a542a5887b028a11d406180f902061dac39487590dde26d411a8181030605ec0b18c6b040a020423889010156124c14040818066072c19083108083019c07981b700aa00cc00080810082050c071890105f2028a071c03301e6000402a81b700ce02040208095025e152c14a85a1031e21f40a381030eca1dac3ac86ef136a05ac11e823503e6038c0c18293040e05a204ac02d00ae11c471d40419266215c4cd887b012a24040e58173132a11c402040d194ba048204ac5ab012a051a040c64d195e3534000406780ce22cc000885f08e204aa033c055006600440a183d880ab02040338033000203cc02a80bf030a15040688143126621ec4cd8e03132a270407e82950fd61f9c3ae874b105e203c14b82b3014a05fc30d89010bb610d40e582270a060814381823703060192068c0f30002019c02a80bf05ae2b64068809101fb06540b840d180660714033408d8286004202ac08100ce00cc00080f3005a05544cd812d011a01542938900811b05540e2406b871a01ac1ca408180ce08ac019406b82a60782033c03301e606dc03580670a8202040468d890fd61d2c06880e31bfa2402046c02d0aaa265a040c5410aaa266a033c06b036e00cc00080f300ce19340a685410042141443d81ed028a030c3b2876d0ed61fb439589b518d62efc2c885ad034202342ec8525037a0204480828f0cae039c0858970810321ec0f6876d0e56030c0a288571266195c14082b912e1019e01981b701e619340a680670c120344480808d04460a62033c27b029a265403381a1011a058425b86910c4207ea035c0f3036e063c03582690b4214f4040811d116902065ff806b81e606dc0108033000201ac07e8011028608b429e8d890fc61f9c3f6882f02e221f4061857d12022d7c14e808081fb06dc008814305fe08b42d08d890fce20bc0518901135615f469a887c8147072c1438a97047101ae0db803301e601ac096820b04de028c061857d120101ae019827b00d5019e0a6805b83ba03f202ac4a10a69013611d80ff061500ce034803300aa075c05f805503ae00443288067036e01a4003804d00b5019e034803300d2019c02a800703ae06dc05fc6530021019e43e805700d2015400080f3006206dc033853d017e021c02d40bf90f6210c434859d0936332441a878f0ede388c05f82fb039e09f4480813f03e1019e0798069000201540438031036e167402d849b199220d441788310ede1cb43df87e70f6e147c548816d0292033c0e0859f144a064c0338701017e210c0b2416d80b600c40db816d1202167466488310f6e2a4441787e70a3e20d43b7878f023a02fc421813f827e059413b416d84ce08a402d846f10f605b42bb8059044a0bec03b84eb0666))) (q (q (ReplayFast.packedGroup 6 0x6bc0c481c300023824337836f000a007c03e808500ae0054061804b05c21d943b6876b135a1dc44ff8ac70e561bbc4da882f00be079c0dd825d0066240402184a9093200f4282823f037a366c2cb855b07d629d415d403d859a03cc0c480210079010e09c827f0282172a01ec0010cde03cc55d8d1b152604cc2d4804280670d645af899505aa00d409b80e4803f03cc0d780291c1100760ad81868037009c034401980da006c000802700d2001407982b70022194c11681b70b3a00642a4801d083e09cc4808175029626aa00ec43901e615242ce80010cde177c6444019803e25041eb801f12820084079859d01e614f42bb82ff003a006200fc00108e2072200dc0110c9a363c4b9401981e6141400085df1a921cec3f187e70fda27fc4078ae7073203d4686818d14e20f2421a843b003d001600c8653003600cc07980050a9615540db4005800a194c00c400581e60004019866f036e063c00d8d6f000a00f42a48554807b06dc013806900c62292019c0190ca2001470c864d003300640be8033003603cc01480108067382400cc0051296006c00080f312e200643378011030a322a00cc005129625c423982a8800b00143288018800b0064079801b0b420004002866f0e3a20d441788310e961f9c3db803306e6011c0c282950a9631f4052851d086617641d183e50376079401e83e2808f006c00080050cde0064013806901e6011c06b8064808f0064035800480670004337801b01e61c7441887b7105e1f9c41489ff0fda006401380690b42177c282853d0cc627046b78daf17e203d46c48c89073220f428a829b045e06dc1fd871104c2109c06b4005803200040138069008e07ac06f801b01e600cc00285a118861fac3b7804903da0aa2024c2470031011e00c8e33003219346c740338032000401380690066035c32688b48067006402480910002198c079801b0a7a14142ef83cf1b12011c2ca4019800a0f3c079801b0b4200044998857006619bc38e8835105e20c43ae87e70f6e013422c8011030a0a542a5801902f602946e5823518d614740f985e300c207f2026c033000219bc00d80f3000a1c7441887b7105e1f9c41a875d1052215c49983cf0b4225c40088185052a152c00c8c7d173e1a7c0bd80a5046a07cc04d85e304221d443a986df0f6201fc1f580ef091e10f2019c99b0cb2266c32b8005036e006c008829501e606144cd8001004e01a42d08971019e01343ac8235040a00cc02c80051266215c06780f3003616840c28295009a1d6411e8061046a2e7c3ba8001059a15e4103820903361dac1a886ef048633aa019c01b052a03cc0c285a1036e25c4067804d0eb208d41028857126600040138069006601664808321067501364d68116800b00040138069003603cc002866f00b2013406b819900cb09840db818f0ca21c74454883510be032464c404d80360014079804d10ae24cc000802700d201640ab800500361824079897100ca09e400881d70f420064480807715ee0d640e881d30716291416580a105ca10b46f5823080ef25c40328001004e0bc4034406590ae24cc000801b000a19bc07985a1036e063c38e8835105e20c43ae87e70f6e004414a854b0d3e05ec63582ab014a00643ad823503e6178c045806504221d3437e405980b2194402c800500ee006c079854b052a00043d085a1033e323a03bc059000a01ae329801b000219bc07981b7031e35bc035806d915211c442f406b804e01a4031c1df083e240202cc01b000a03cc5f7804d802200a40be40059c1200040138069009a055c02c864d048e0004013806901ae07ac06f8021003603cc45a854b052a0004013806903d616842ef8bc30fc61f9c17c87ed13fe203c6a38615037610cc5af82ef000a24041a184cf0cf61a8202cc04d1336004432c801b01e61824000802700d2065c1278115052209ec0ab85a1036e01640ea806312020b34124805d01f60492031c27b003618240cb824f00020d6419d81f70b1609b4196825f04e9016600d80f30a960a5400085a10bbe2f0c3f3880f03661852026ce0905522fb471984710551012632683d71169011e669843b086a1f8c14487ed13fe2b9c07a8399031a0f2400fc7990f3a142c280867709aa2fc200dc01b15b2006c016864b003e0054239813a803f00b400f804712e1010616a8157023e154a00fc01f009200b400080410cde03cc02684a704b602d2026c01f009202a400d404980da0002023c65f0035007e00d8ad900ae006c016801e8083020400dc00101e606dc00d80410b5619bc023822d00ae07b44d6882f1446018a023c001008219bc07985ab036e006c0c7807d004e09644ca80110092011c02b80f90ed626b437789b5105e1a1c24684990952064400a81c3009605ec63581e7120e13fc1428bf2808f000469480471069012607989c10fd6011e3b781ed10f500ce079818f178600cc10f87ea806702f406582cd000219ec079818f17861f8c3f5877102ee1d7402686df173e081c0cd835109f9006e01981b70082028c07985ab031e021403e8001148620d43b7875d00ae34740248d09008e15540a38751059e006c2a6879307ce101c11e823b050a0842019c001004e096402c81b70146010401981eb08b2075c069805680b306dc02080a300b200040138259132a353416a80f30b56) (ReplayFast.packedGroup 6 0x3cc00780150016152c0124015802a009c000866f01e6004c1b7865f036e00840c481f1005616742a580310cfe026405d80c7105e1d14406883b0fce00e4150817b0bc6375c07081e68057240400fc0050cbe0024000801f0b220444016811b013d007e002820f003b0d6418c8651003a083c4ca801f035a016c10c83150226094a00ac0270012004c079802b004a197c23a84e7002a16743288009000200cc4a540158cbe06dc0048001010a00540178034804b003c07989710016194c0ce859d004900d632880338236013a015c009093e12442468027000219bc009800f000a03cc0e1854b0016021432f81b7004206242998651132a00bc015857f067e28cc4808b5d108100be0108009093e1244000866f01e6165c27f8a33106e00a2015c00f01e6152c00581c30012001400089950236027c49c820300ea2772014c18905e6276a013c0110012194400c401f804607bc0d38938803b083c0a9831d1426020c10a806704a5000e3828003016605e200bc67d001e38cc4b84013810e003e004847104de21f4004847101e6003c0098653033a06240168009093600043378057044211bc2ce8c9310da068c04c83a3105e20343f3888706e60fbc1df85d901b20f6a009cd4d0011003e22c80190013007400489711c66002400e800512e2194c0ce80210002009c03481eb00f200b442680f3002e003c45480d70356250447b8549059a26ac41488310ee227fc3db81270266025c2ef83d8801f0074004897100f2194c0ce802901e50026000802700d20014004801f0026000401380690012055c002887b002200ac1ac800f005e06dc51f80c9006200f401a89948063000433780f30b3a19fc41a882f0ede045a017c02f0645003e000801d004e01a401583590606004442b8933002619bc33e800902ae001410780f3091a12542518023016e0ca40db8a3f063a0e4416a803d08be116c701854b1a061fac3b782dd0c8e00c400780dc806303cc2a580010a2e1f9c40787e3004227fc4f482cf05a214c42ee82a08057004443d8013001203cc4808033006206dc06489d30a7211cc3b2876b0b2216742cb85a9136a00aa018c90110f60004337867d004e01a40ab8005041e091417889951c06053c33f81c7105e20343f3803f08e6252c153803080672404008887b0026000401380690012055c002820f01e6123401981b70192274c23989ad129620bc31b803d132a06b4214839108f601bc54e4033891a240443d867d0002009c0348157000a083c12282f1132a380c01987e3101600dc01fc0f30a9600042ef8d4b0c260a0c0ec838b06860aba019c0050002009c0348245132a1234480887b006600de0188e42806727fc3f6800101e62edc6a3834309d900c61788157041e0104019402f82ae083c1948023051a0a2c49c821d03ea023c1c182e4804704a4091807301ee0d143fc4013800a000401380690012004c00fc1eb0371004e0028001004e01a40ab899b032e093c1068012801300040138069000a00240d48023003e129c000802700d2001400481a901e621ec00880c506b200bc0db8a3f008a00f44ca82e1030e00d43b68215026e1cac075402f8002009c0348359094e00140d480f306460bc401e8af7037634fc019401f8002009c0348005001206a400f802383d60be40a7401f8352266c0cb82f506b20cec2a88391063209040fc813c801303cc000802700d224040218009094e008c0db8021019e01140e6853900fa021402b803d0eca1db43b585910b2e16a423987ed13aa26d400a802b05f219b429d8373019a141412a845308aa007a015c0150002009c034803d010a01f40798189000a26540d680b5085214142a08631031609542ec845300a9008e480800900860004079801d004e01a4002865300620b040158473129609141788ad9029e00bc019808f070e0e1454e82e5085a305c0118b8e805700143298001004e01a416080090cfa07a470140099202010c000867b01e6009c0348005055202440108189039a0b343b2876d0ed60e6c563872b136a002402380a7007e065c0b3829f0a2e05ec283802b01e60eb41d580c5026e117c082855b006e0392004c0050002009c034809105ae03140eb8591008e029c0cb813d097e12342228009005700040138069000a053c18e80f0801300040138069000a04dc2a8815902120c74015805d0426085c12b80090369011e000802700d2266c0f5857b0401010e0798043094e02fc0db80cf0a72167405140438002009c03482a9008e00140008027008601a2023c8b513360bfc0f5857b0cd9010e05381970156053a020ca9d085a01bc23f4033864a056403d401f8a62142c209401d8002006c0028033003a01041078157003e00f41938994803f197c00f81b6803b197c0db801f02220014019865f036e007c00e8901035e015c079818901860b843b589b50dde1db439587650fda00f4042802106de06b42148047091a110c029842b0c6214ec1b885d90a0a148c2928519078e06fc1d183dd00860272023c429031200840eb81910aa614142a08bc30a3216441d1863108d2176458380930a45007601e81a906b2053c17c801d132900ce0be80050066047c1078157003e00f40dc8995035a0e441ac8a9d086e01bc23d403d83d615b201dc5df0fc61f9c0f189ff101e00ec150403381e6)) (q (ReplayFast.packedGroup 4 0x19bc641800d092a128c3b889ff02662fc4672856280030d640004013802e004a001c0090005001e00381b68007000c4a5887b002b0014526400182ae083c0808319000224e41468075063a006c0114003803a0f3c00183bf03a607443fc8083002a0144274401d90f600145f6401b9706095a009c2d5085206b40098634800f21ec00389188003076c0004019854a0002001c003157d005e2b38000802b0eec000401384960002007c65d0001002e32a80008013193c00040058cb60002001c50f0003003c00289711c7e003c00289710ca60674004801910e203cc0c4800300121c4c00040058ca221ec07980010cbe06dc0d78189000600243898e088007000400d80031266003c32889228007000c33e8e09002d000e001899b001e36aa001c01306de0004079866f004e0054002865f000606dc0c481f1001616744118886801724041b7801f000b03cc2a080010cc619bc007884d12e2002c329819d0b3a221c0978070800703cc01380150a820004331866f06de197c0db80030b3a221c097803a800703cc013865f036e062400a8541023a0214002865f036e002424f849101e6009c00a80010cc614143378013041e16442cb8003003a2402001c0f309fe00a43b289ff0ee20fac3a9850d001e001400082cd024e000c12a4015804e) (ReplayFast.packedGroup 3 0x3c0008009000d0006004887b000200544a54001801600244cd800f000200640b740018006001400c800106de198c337801b0026215c499887b036e25c40588b51105220d43f689ff0ede2ebc5f88011026a15140068b1b149e191c3bd80af06a5004e33780050032000443d8995036e00f44b880b1002605744d6882f1446164400b401b800a000425389708033002400e40018012003c001801d133600040088019132a04c40b7401982ae0544214844b00a6005e52e8018800306dc43d893310ae0014009897103aa26540088001120205bc006c00313a626b441782cd0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457980 : (runProg 6 (evenMask 217) (s2457980,get4 s2457980 0) p2457980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h75 h91 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2457980 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1021,(R u37 Z1909 37),Z2855⟩,⟨⟨(R u71 Z321 71),Z3960,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R u37 Z2291 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z661,(R Z4062 u60 60),Z661,Z661⟩,(R Z1446 u76 76),(R Z2486 u108 108),Z3375⟩,⟨⟨Z875,Z4152,Z875,Z875⟩,Z1636,(R u37 Z2703 37),Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1064,Z1957,Z2889⟩,⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1201,Z2345,Z3237⟩,⟨⟨Z700,Z4080,Z700,Z700⟩,Z1530,Z2594,Z3445⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2766,Z3663⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,Z1106,Z2049,(R u57 Z2924 57)⟩,⟨⟨Z451,Z4008,Z451,Z451⟩,Z1224,Z2370,Z3300⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,Z1552,Z2651,Z3506⟩,⟨(R Z938 u27 27),Z1758,Z2791,Z3712⟩⟩,⟨⟨⟨Z264,(R Z3941 u76 76),Z264,Z264⟩,(R u7 Z1139 7),(R u44 Z2130 44),(R u122 Z2998 122)⟩,⟨⟨(R u44 Z561 44),Z4028,(R u44 Z561 44),(R u44 Z561 44)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3323⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4128,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R u91 Z1586 91),Z2681,Z3550⟩,⟨(R Z991 u28 28),(R Z1869 u108 108),Z2813,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u37 Z1913 37),Z2859⟩,⟨⟨(R u7 Z337 7),Z3965,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1186,(R u101 Z2317 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4067,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1471 u30 30),(R u57 Z2497 57),Z3385⟩,⟨⟨Z879,Z4156,Z879,Z879⟩,Z1648,(R u101 Z2729 101),Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1974 7) 37),Z2896⟩,⟨⟨(R u71 Z370 71),Z3990,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1206,Z2349,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z704,Z4090,Z704,Z704⟩,Z1535,Z2618,Z3454⟩,⟨Z904,Z1728,Z2770,Z3670⟩⟩,⟨⟨⟨Z160,Z3907,Z160,Z160⟩,Z1115,Z2053,(R u57 Z2928 57)⟩,⟨⟨Z456,(R Z4014 u60 60),Z456,Z456⟩,Z1228,Z2376,Z3307⟩,⟨⟨Z774,Z4110,Z774,Z774⟩,Z1557,Z2659,Z3512⟩,⟨Z947,(R Z1787 u43 43),Z2795,Z3739⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3946 u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1148 7),(R (R Z2165 u105 105) u108 108),(R u122 Z3091 122)⟩,⟨⟨Z602,Z4032,Z602,Z602⟩,(R u91 (R u75 Z1373 75) 91),Z2437,Z3328⟩,⟨⟨(R u1 Z819 1),Z4133,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1594,Z2686,Z3566⟩,⟨(R Z995 u28 28),(R u37 Z1885 37),Z2829,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),(R u101 Z1933 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2332,(R Z3208 u125 125)⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,(R (R Z1495 u89 89) u125 125),Z2557,Z3395⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,Z1656,Z2753,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1080,(R u101 (R u71 Z2000 71) 101),Z2909⟩,⟨⟨(R u1 Z404 1),Z3995,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1213,Z2359,Z3292⟩,⟨⟨(R u7 Z719 7),Z4095,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1539,(R (R Z2641 u113 113) u123 123),Z3471⟩,⟨Z909,Z1735,Z2776,Z3694⟩⟩,⟨⟨⟨Z180,Z3927,Z180,Z180⟩,Z1125,Z2057,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z460,Z4019,Z460,Z460⟩,(R u57 Z1245 57),Z2385,Z3311⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,Z1569,(R Z2672 u60 60),Z3521⟩,⟨(R u91 Z958 91),Z1830,Z2801,Z3752⟩⟩,⟨⟨⟨Z289,(R Z3951 u76 76),Z289,Z289⟩,(R u71 Z1163 71),(R u44 Z2236 44),(R u57 Z3110 57)⟩,⟨⟨(R Z620 u5 5),Z4053,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u91 Z1421 91),(R Z2459 u64 64),Z3337⟩,⟨⟨(R u65 Z849 65),(R Z4137 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1614,Z2690,Z3589⟩,⟨Z1000,(R u101 Z1892 101),Z2834,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1054,(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,Z1197,Z2339,(R Z3233 u64 64)⟩,⟨⟨Z689,(R Z4076 u60 60),Z689,Z689⟩,(R (R Z1499 u89 89) u125 125),(R Z2565 u58 58),Z3434⟩,⟨⟨Z891,Z4164,Z891,Z891⟩,(R u37 (R u1 Z1672 1) 37),Z2760,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1100 u30 30),Z2028,(R u57 Z2920 57)⟩,⟨⟨Z441,Z3999,Z441,Z441⟩,Z1220,Z2366,Z3296⟩,⟨⟨Z759,Z4100,Z759,Z759⟩,Z1543,(R (R Z2646 u113 113) u123 123),Z3491⟩,⟨Z916,Z1753,Z2783,Z3706⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3935,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1129,Z2117,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4023,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2407 u43 43),Z3318⟩,⟨⟨Z804,Z4122,Z804,Z804⟩,(R u91 Z1580 91),Z2677,Z3530⟩,⟨Z971,Z1851,Z2806,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3956 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1171 71),Z2276,(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4058,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,(R u91 Z1427 91),(R Z2482 u108 108),Z3353⟩,⟨⟨Z866,Z4148,Z866,Z866⟩,(R (R Z1630 u30 30) u64 64),Z2694,Z3596⟩,⟨Z1017,Z1905,Z2843,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u37 Z1910 37),Z2856⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3961,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1182,Z2299,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4063,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1447,(R Z2487 u108 108),Z3380⟩,⟨⟨Z876,Z4153,Z876,Z876⟩,Z1639,(R u37 Z2710 37),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),Z2891⟩,⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1202,Z2346,Z3246⟩,⟨⟨Z701,Z4085,Z701,Z701⟩,Z1531,Z2615,Z3449⟩,⟨Z901,Z1712,Z2767,Z3665⟩⟩,⟨⟨⟨Z156,(R Z3895 u76 76),Z156,Z156⟩,Z1107,Z2050,(R u57 Z2925 57)⟩,⟨⟨Z452,Z4010,Z452,Z452⟩,Z1225,Z2371,Z3304⟩,⟨⟨Z770,Z4107,Z770,Z770⟩,Z1553,Z2653,Z3508⟩,⟨(R Z943 u27 27),Z1761,Z2792,Z3713⟩⟩,⟨⟨⟨Z267,(R Z3942 u76 76),Z267,Z267⟩,(R u7 Z1143 7),(R Z2142 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R u44 Z564 44),Z4029,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u122 Z1334 122),(R Z2432 u79 79),Z3324⟩,⟨⟨Z811,Z4129,Z811,Z811⟩,Z1588,Z2682,Z3551⟩,⟨(R Z992 u28 28),(R Z1870 u108 108),Z2815,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u37 Z1914 37),Z2863⟩,⟨⟨(R u7 Z338 7),Z3968,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1187,(R (R Z2325 u105 105) u125 125),(R u122 Z3195 122)⟩,⟨⟨Z679,Z4068,Z679,Z679⟩,(R Z1472 u30 30),(R u57 Z2499 57),Z3386⟩,⟨⟨Z880,Z4157,Z880,Z880⟩,Z1653,(R u101 Z2736 101),Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2906⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,Z1209,Z2351,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z707 7),Z4091,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1536,Z2620,Z3456⟩,⟨Z905,Z1729,Z2771,Z3689⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z1120,Z2054,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z457,Z4015,Z457,Z457⟩,Z1231,Z2379,Z3308⟩,⟨⟨Z775,(R Z4111 u60 60),Z775,Z775⟩,Z1562,Z2660,Z3515⟩,⟨(R u91 Z948 91),(R u107 Z1799 107),Z2798,Z3745⟩⟩,⟨⟨⟨Z284,(R Z3947 u76 76),Z284,Z284⟩,(R u7 Z1149 7),(R u107 (R u75 Z2214 75) 107),(R u122 Z3093 122)⟩,⟨⟨Z605,Z4033,Z605,Z605⟩,(R u91 (R u75 Z1375 75) 91),(R u44 Z2440 44),Z3333⟩,⟨⟨Z833,Z4134,Z833,Z833⟩,(R u91 Z1597 91),Z2687,Z3568⟩,⟨(R Z996 u28 28),(R u37 (R Z1888 u5 5) 37),Z2830,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1050,(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2333,Z3211⟩,⟨⟨Z683,Z4073,Z683,Z683⟩,(R (R Z1496 u89 89) u125 125),Z2560,Z3401⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,Z1657,Z2754,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1092,Z2011,Z2910⟩,⟨⟨(R u1 Z405 1),(R Z3996 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1215,Z2361,Z3293⟩,⟨⟨(R u7 Z720 7),(R Z4097 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1540,(R (R Z2642 u113 113) u123 123),Z3472⟩,⟨Z912,Z1749,Z2778,Z3696⟩⟩,⟨⟨⟨Z183,Z3929,Z183,Z183⟩,Z1126,(R u57 Z2070 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z483,Z4020,Z483,Z483⟩,(R u57 Z1253 57),Z2386,Z3314⟩,⟨⟨Z798,Z4115,Z798,Z798⟩,(R Z1574 u27 27),Z2674,Z3524⟩,⟨(R u91 Z961 91),(R u44 Z1836 44),Z2802,Z3753⟩⟩,⟨⟨⟨Z290,(R Z3953 u76 76),Z290,Z290⟩,(R u71 Z1165 71),(R u44 Z2238 44),(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),Z4054,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1422 91),Z2464,Z3338⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4138,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z1627 u28 28) u30 30),Z2691,Z3591⟩,⟨Z1006,(R u101 Z1898 101),Z2837,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1056,(R u101 Z1939 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z361 71),Z3980,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1198,Z2341,(R Z3234 u64 64)⟩,⟨⟨Z693,Z4077,Z693,Z693⟩,Z1527,(R Z2566 u58 58),Z3437⟩,⟨⟨Z892,(R Z4165 u60 60),Z892,Z892⟩,(R u37 (R u1 Z1677 1) 37),Z2762,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1101 u30 30),Z2031,(R u57 Z2921 57)⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,Z1221,Z2367,Z3297⟩,⟨⟨Z761,Z4101,Z761,Z761⟩,Z1546,Z2647,Z3500⟩,⟨Z917,Z1754,Z2786,Z3707⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3937,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u7 Z1132 7),(R u44 Z2118 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4024,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2409 107),Z3319⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4124,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z1581,Z2678,Z3531⟩,⟨Z976,(R Z1865 u108 108),Z2807,Z3757⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z3957 u60 60) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4059,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R u91 Z1429 91),(R Z2483 u108 108),Z3359⟩,⟨⟨Z868,Z4149,Z868,Z868⟩,(R (R Z1631 u28 28) u64 64),Z2696,Z3609⟩,⟨Z1018,(R u37 Z1906 37),Z2847,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R u37 Z1911 37),Z2857⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,Z1183,(R u101 Z2304 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4064,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1469 u30 30),(R u57 Z2490 57),Z3382⟩,⟨⟨Z877,Z4154,Z877,Z877⟩,Z1641,(R u37 Z2716 37),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1971 7) 37),Z2892⟩,⟨⟨(R u71 Z368 71),Z3987,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1203,Z2347,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z702,Z4086,Z702,Z702⟩,Z1532,Z2616,Z3451⟩,⟨Z902,Z1724,Z2768,Z3666⟩⟩,⟨⟨⟨Z158,Z3899,Z158,Z158⟩,Z1109,Z2051,(R u57 Z2926 57)⟩,⟨⟨Z453,Z4011,Z453,Z453⟩,Z1226,Z2373,Z3305⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,Z1555,Z2654,Z3509⟩,⟨Z944,Z1763,Z2793,Z3727⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3944 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R u122 Z2160 122),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4030,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R Z1335 u89 89),Z2435,Z3325⟩,⟨⟨(R u1 Z814 1),Z4130,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u91 Z1590 91),Z2683,Z3563⟩,⟨Z993,(R u37 Z1875 37),Z2817,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3827,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1044 u5 5),(R u37 Z1915 37),Z2866⟩,⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,Z2329,(R u122 Z3201 122)⟩,⟨⟨Z680,Z4069,Z680,Z680⟩,Z1473,(R u57 Z2503 57),Z3388⟩,⟨⟨Z881,Z4158,Z881,Z881⟩,Z1654,(R u101 Z2742 101),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2907⟩,⟨⟨(R u1 Z392 1),Z3993,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1210,Z2356,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4092,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1537,Z2626,Z3458⟩,⟨Z906,Z1732,Z2772,Z3690⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,Z1123,Z2055,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z458,Z4016,Z458,Z458⟩,(R u57 Z1242 57),Z2380,Z3309⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1563,Z2663,Z3517⟩,⟨Z950,(R Z1814 u67 67),Z2799,Z3746⟩⟩,⟨⟨⟨Z285,(R Z3948 u76 76),Z285,Z285⟩,(R u71 Z1158 71),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z609,Z4050,Z609,Z609⟩,(R u91 (R u75 Z1384 75) 91),(R u44 Z2442 44),Z3334⟩,⟨⟨(R u65 Z840 65),Z4135,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1603 u79 79),Z2688,Z3569⟩,⟨Z997,(R u101 Z1890 101),Z2832,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1051,(R u101 Z1936 101),Z2882⟩,⟨⟨(R u7 Z343 7),(R Z3977 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,Z2335,Z3231⟩,⟨⟨Z685,Z4074,Z685,Z685⟩,(R Z1497 u125 125),(R Z2562 u58 58),Z3432⟩,⟨⟨Z885,(R Z4162 u60 60),Z885,Z885⟩,Z1658,Z2755,Z3635⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,(R Z1098 u30 30),Z2025,Z2911⟩,⟨⟨(R Z410 u11 11),Z3997,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1217,Z2362,Z3294⟩,⟨⟨(R u7 Z725 7),(R Z4098 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1541,(R (R Z2644 u113 113) u123 123),Z3477⟩,⟨Z914,Z1751,Z2780,Z3701⟩⟩,⟨⟨⟨Z186,Z3931,Z186,Z186⟩,Z1127,(R u57 Z2074 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R u57 Z1254 57),Z2392,Z3316⟩,⟨⟨Z799,Z4118,Z799,Z799⟩,(R Z1578 u27 27),Z2675,Z3525⟩,⟨(R Z966 u67 67),Z1845,Z2804,Z3754⟩⟩,⟨⟨⟨Z293,(R Z3954 u76 76),Z293,Z293⟩,(R u71 Z1167 71),(R u44 Z2241 44),(R u57 Z3112 57)⟩,⟨⟨(R Z625 u5 5),Z4055,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u91 Z1424 91),Z2465,Z3339⟩,⟨⟨Z864,Z4139,Z864,Z864⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2692,Z3593⟩,⟨Z1008,(R u101 Z1901 101),Z2839,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3853,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1058,(R u101 Z1940 101),Z2886⟩,⟨⟨(R u71 Z362 71),Z3981,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2342,(R Z3235 u64 64)⟩,⟨⟨Z694,Z4078,Z694,Z694⟩,Z1528,(R Z2567 u58 58),Z3439⟩,⟨⟨Z894,(R Z4166 u60 60),Z894,Z894⟩,(R u37 (R u1 Z1678 1) 37),Z2764,Z3651⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R Z1102 u30 30),Z2033,(R u57 Z2922 57)⟩,⟨⟨Z446,Z4002,Z446,Z446⟩,Z1222,Z2368,Z3298⟩,⟨⟨Z764,Z4102,Z764,Z764⟩,Z1549,Z2648,Z3501⟩,⟨Z921,Z1756,Z2788,Z3708⟩⟩,⟨⟨⟨Z247,(R Z3939 u76 76),Z247,Z247⟩,(R u7 Z1135 7),(R u44 Z2119 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4025,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R (R Z1312 u28 28) u58 58),Z2411,Z3321⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4126 u60 60),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1583,Z2679,Z3534⟩,⟨Z977,(R Z1866 u108 108),Z2808,Z3759⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3958 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),(R u37 Z2281 37),Z3158⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,Z1431,(R Z2484 u108 108),Z3372⟩,⟨⟨Z869,(R Z4150 u60 60),Z869,Z869⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2699,Z3610⟩,⟨Z1019,(R u37 Z1907 37),Z2850,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u37 Z1912 37),Z2858⟩,⟨⟨(R u7 Z336 7),Z3964,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1184,(R u101 Z2311 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z676 u30 30),Z4066,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1470 u30 30),(R u57 Z2493 57),Z3384⟩,⟨⟨Z878,(R Z4155 u60 60),Z878,Z878⟩,Z1642,Z2722,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z2894⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1205,Z2348,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z703,Z4089,Z703,Z703⟩,Z1534,Z2617,Z3452⟩,⟨Z903,Z1726,Z2769,Z3668⟩⟩,⟨⟨⟨Z159,Z3903,Z159,Z159⟩,Z1111,Z2052,(R u57 Z2927 57)⟩,⟨⟨Z454,Z4013,Z454,Z454⟩,Z1227,Z2375,Z3306⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,Z1556,Z2657,Z3510⟩,⟨(R u91 Z945 91),Z1765,Z2794,Z3733⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3945 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),(R u122 Z2163 122),(R u122 Z3089 122)⟩,⟨⟨Z599,(R Z4031 u60 60),Z599,Z599⟩,(R u91 Z1372 91),(R u44 Z2436 44),Z3327⟩,⟨⟨(R u1 Z817 1),Z4131,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u91 Z1592 91),Z2685,Z3564⟩,⟨(R Z994 u28 28),(R u37 Z1876 37),Z2824,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2875⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2330,(R u122 Z3202 122)⟩,⟨⟨Z681,Z4070,Z681,Z681⟩,Z1487,Z2541,Z3390⟩,⟨⟨Z882,(R Z4159 u60 60),Z882,Z882⟩,Z1655,(R (R Z2748 u113 113) u125 125),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1077,(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨⟨(R u1 Z395 1),Z3994,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1212,Z2358,Z3291⟩,⟨⟨(R u7 Z714 7),Z4093,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1538,Z2627,Z3469⟩,⟨Z907,Z1734,Z2773,Z3691⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,Z1124,Z2056,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,(R u57 Z1244 57),Z2382,Z3310⟩,⟨⟨Z778,Z4113,Z778,Z778⟩,Z1568,Z2666,Z3519⟩,⟨(R u91 Z952 91),Z1818,Z2800,Z3749⟩⟩,⟨⟨⟨Z287,(R Z3949 u76 76),Z287,Z287⟩,(R u71 Z1161 71),(R u44 Z2234 44),(R u57 Z3106 57)⟩,⟨⟨Z612,Z4051,Z612,Z612⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u44 Z2453 44),Z3335⟩,⟨⟨(R u65 Z843 65),Z4136,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1606,Z2689,Z3570⟩,⟨Z999,(R u101 Z1891 101),Z2833,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1053,(R u101 Z1937 101),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,Z2336,(R Z3232 u64 64)⟩,⟨⟨Z688,Z4075,Z688,Z688⟩,(R (R Z1498 u89 89) u125 125),(R Z2563 u58 58),Z3433⟩,⟨⟨Z887,Z4163,Z887,Z887⟩,(R u37 (R u1 Z1666 1) 37),Z2758,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1099,Z2027,(R u57 Z2919 57)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,Z1219,Z2365,Z3295⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,Z1542,(R Z2645 u123 123),Z3488⟩,⟨Z915,Z1752,Z2781,Z3703⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z3933 u60 60),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1128,(R Z2086 u43 43),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z485,Z4022,Z485,Z485⟩,Z1288,(R Z2404 u43 43),Z3317⟩,⟨⟨Z800,Z4120,Z800,Z800⟩,(R Z1579 u27 27),Z2676,Z3528⟩,⟨Z970,Z1850,Z2805,Z3755⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3955 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R (R u44 (R Z2244 u43 43) 44) u60 60),(R u57 Z3116 57)⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,(R u91 Z1425 91),Z2469,Z3352⟩,⟨⟨Z865,Z4147,Z865,Z865⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2693,Z3595⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),Z2841,Z3794⟩⟩⟩,⟨⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z1060,(R u101 Z1941 101),Z2887⟩,⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1200,Z2343,(R Z3236 u64 64)⟩,⟨⟨Z699,Z4079,Z699,Z699⟩,Z1529,(R Z2590 u113 113),Z3443⟩,⟨⟨Z895,Z4167,Z895,Z895⟩,(R u101 (R u65 Z1692 65) 101),Z2765,Z3661⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,Z1103,Z2048,(R u57 Z2923 57)⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,Z1223,Z2369,Z3299⟩,⟨⟨Z768,Z4103,Z768,Z768⟩,Z1551,Z2650,Z3505⟩,⟨Z924,Z1757,Z2790,Z3710⟩⟩,⟨⟨⟨Z261,(R Z3940 u76 76),Z261,Z261⟩,(R u7 Z1137 7),(R u44 Z2128 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u44 Z559 44),Z4027,(R u44 Z559 44),(R u44 Z559 44)⟩,(R (R Z1313 u30 30) u58 58),(R u107 Z2414 107),Z3322⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4127 u60 60),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R u91 Z1584 91),Z2680,Z3545⟩,⟨Z982,(R Z1868 u108 108),Z2811,Z3762⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3959 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z657,Z4061,Z657,Z657⟩,Z1438,Z2485,Z3373⟩,⟨⟨Z873,Z4151,Z873,Z873⟩,Z1635,Z2700,Z3611⟩,⟨Z1020,(R u37 Z1908 37),Z2853,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457980 ok2457980)
