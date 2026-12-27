import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211583) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 99135754491495030974873608) (lf 9076870068535266164902)) (node (node (lf 918820095555379332) (lf 3506539) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433647) (lf 1008921229322190992) (lf 8523735143)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 16711606453) (lf 123709622509721) (lf 8523849851)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 106115691405487) (lf 105784551419033653416149022) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 51132995625029) (lf 1657385142991847472)) (node (node (lf 10330573015638421438472) (lf 1695924) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 94905178124558541550665754) (lf 14832853203) (lf 9372081034554964132026)) (node (lf 1318945) (lf 12953575601) (lf 53332555735073) (lf 3358995))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 7315628109) (lf 15772442795)) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 990910679573217476) (lf 2023603)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 1423205656064114716) (lf 68725987057749) (lf 14093884496544902529086)) (node (lf 123708011454609) (lf 55530505183301) (lf 15504023779) (lf 3490079))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064422562) (lf 1712335) (lf 59930162339885)) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 9076798001593970114710) (lf 16712130791)) (node (node (lf 88521223397517) (lf 16913006716) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472877) (lf 139103053717709) (lf 16980385985)) (node (lf 1351717) (lf 125908377182341) (lf 1062977070778040484) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 9961593105864873607174) (lf 3375473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 5704933395) (lf 140203773485287)) (node (node (lf 6715326495144419672198) (lf 138549740404776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953493673) (lf 136903762026697) (lf 8523833451)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 140200686117039) (lf 123710025195679) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 1794253) (lf 1117020816129196200)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (lf 3288703017) (lf 12544200349672429731908) (lf 974931)) (node (node (lf 7969714099905612644488) (lf 15302295652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7010609527555859234970) (lf 16846151899) (lf 1711436586065559612)) (node (lf 18143888220177) (lf 1581233) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 14832771277) (lf 8389501035)) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 990910679573102740) (lf 1859795)) (node (node (lf 981871590655615122) (lf 16644522042) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 68725987057693) (lf 17114816751)) (node (lf 1335331) (lf 46734412128261) (lf 15504007331) (lf 3506467))) (node (node (node (lf 24740152582149) (lf 3375461) (lf 24740152582149) (lf 24740152582149)) (lf 59926403915789) (lf 1712209) (lf 139104127590605)) (node (node (lf 117108525670533) (lf 125354526933016) (lf 117108525670533) (lf 117108525670533)) (lf 34638307680279) (lf 53332287348809) (lf 17114783959)) (node (node (lf 88521223348365) (lf 15033172035) (lf 88521223348365) (lf 88521223348365)) (lf 139100905971869) (lf 9298167940976811344076) (lf 139654621561024)) (node (lf 55528357437477) (lf 1630279) (lf 1892455) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 128106595147913) (lf 7047258185)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 14698586323) (lf 1144045712696787118)) (node (node (lf 1253401) (lf 16644407340) (lf 1253401) (lf 1253401)) (lf 16711590041) (lf 136903761928345) (lf 16980599019)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 1925339) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 12544200349672429617172) (lf 1007667)) (node (node (lf 50031738724379) (lf 17047126142) (lf 50031738724379) (lf 50031738724379)) (lf 9224218816401005428890) (lf 9224371956933029675162) (lf 16980599005)) (node (lf 106113677910173) (lf 680003) (lf 8302034753247350751392) (lf 3195163))) (node (node (node (lf 22541129293829) (lf 3244383) (lf 22541129293829) (lf 22541129293829)) (lf 102815948431523) (lf 13758931085) (lf 8389501029)) (node (node (lf 46731190509587) (lf 13422362631) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 103367511405016791359471638) (lf 2023543)) (node (node (lf 33537319477269) (lf 1572943) (lf 33537319477269) (lf 33537319477269)) (lf 139100906021045) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 11208532131) (lf 117111747322053) (lf 59930162274341) (lf 3424553))) (node (node (node (lf 42334217674757) (lf 3506533) (lf 42334217674757) (lf 42334217674757)) (lf 130303739125901) (lf 5436416017) (lf 1135037413930598604)) (node (node (lf 7822122132367603810436) (lf 12080873500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578662) (lf 53332287332377) (lf 9372063017957162926262)) (node (node (lf 8117414157133615939732) (lf 16644636744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148511) (lf 1826911) (lf 3252619)) (node (lf 99517413499043) (lf 98531217821735768159698950) (lf 108203214782563847118569510) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (lf 12819226791) (lf 14698569875) (lf 7315726417)) (node (node (lf 10330320810210796666888) (lf 1474627) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116992775226982552) (lf 6241869907) (lf 17114816731)) (node (node (lf 14966579355) (lf 16644882534) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751548574) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (lf 15637749925) (lf 5436448781) (lf 16846266603)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 121510330785941) (lf 13651140118577370775602)) (node (node (lf 10404369013426501156891) (lf 117659958689846) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570860061) (lf 53332555816989) (lf 2089087)) (node (lf 106113677893785) (lf 1728707) (lf 6778806307) (lf 3391773))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 663631) (lf 8389500973)) (node (node (lf 46731190509573) (lf 2031751) (lf 46731190509573) (lf 46731190509573)) (lf 99517816152213) (lf 8191327264458147414166) (lf 7986798679)) (node (node (lf 85837127537679366701088780) (lf 15033958496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115557138605) (lf 139103053766813) (lf 17114800321)) (node (lf 12013854883) (lf 125907571875973) (lf 13134568226422339960868) (lf 3195179))) (node (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488486564) (lf 114912724066449) (lf 1135037413527748780)) (node (node (lf 47830433718291) (lf 12080971816) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730988573316399126) (lf 119311441764553) (lf 2040041)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 53332690001951) (lf 3326211)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3195197))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 286725) (lf 286725)) (lf 6641602578041397330052) (lf 99135754527523827993837576) (lf 9076870067985174806694)) (node (node (lf 918828891648401540) (lf 3539307) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 1728595) (lf 7449927727)) (node (node (lf 118208171532435) (lf 125355600674856) (lf 118208171532435) (lf 118208171532435)) (lf 16711688375) (lf 136903762043081) (lf 8389615723)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 106115691405471) (lf 105785658228184424664121374) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (lf 57727112241189) (lf 876635) (lf 136904835899561)) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941189365801) (lf 51133264076869) (lf 1657384043480219696)) (node (node (lf 88520954929301) (lf 14228553812) (lf 88520954929301) (lf 88520954929301)) (lf 94905178115550791936065562) (lf 16846135515) (lf 2072701)) (node (lf 18144022470681) (lf 12953575585) (lf 12986944728738600517712) (lf 3391763))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 7315496973) (lf 9224444023324234498218)) (node (node (lf 14161191059) (lf 10200743943) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 990910679573217428) (lf 2056419)) (node (node (lf 120407060603027) (lf 12886425658) (lf 120407060603027) (lf 120407060603027)) (lf 1423205656064000028) (lf 53332555767837) (lf 14093884496544902398014)) (node (lf 8265006124671624773784) (lf 55531042054213) (lf 15772459235) (lf 3522847))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 1695943) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 1777753) (lf 16712130775)) (node (node (lf 86322065875085) (lf 17047224446) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472861) (lf 121510330736797) (lf 16711950529)) (node (lf 24741763391523) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 128106595147973) (lf 7047274569)) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 5839151123) (lf 140203773452463)) (node (node (lf 7896026202252887867526) (lf 139649252048936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953493657) (lf 119311307448473) (lf 8523833435)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117023) (lf 140202833862871) (lf 3244301))) (node (node (node (lf 78582687194285503361908741) (lf 3440973) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727112224777) (lf 1925325) (lf 1117020815994978472)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (lf 3288670225) (lf 12544200349672429731860) (lf 974899)) (node (node (lf 1269787) (lf 15436513382) (lf 1269787) (lf 1269787)) (lf 9224227824150620029098) (lf 14967070875) (lf 14020088513050138345532)) (node (lf 53328528777241) (lf 1581217) (lf 15101321437) (lf 3473689))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 15906513101) (lf 7315742765)) (node (node (lf 1220629) (lf 1572871) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 1761367) (lf 1859763)) (node (node (lf 981886983952621714) (lf 1572931) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 68725718556749) (lf 17114718431)) (node (lf 6644080675) (lf 55531042021381) (lf 15772442787) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3391845) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307651620) (lf 5436448841) (lf 139104127590573)) (node (node (lf 117110136348821) (lf 16644243480) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 53332287348761) (lf 16577781975)) (node (node (lf 121506840682645) (lf 2031683) (lf 121506840682645) (lf 121506840682645)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3162371)) (node (lf 55528088969221) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 128107668906181) (lf 7047258153)) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 14295916691) (lf 1144045712428351662)) (node (node (lf 18143619768341) (lf 12215287862) (lf 18143619768341) (lf 18143619768341)) (lf 16711688361) (lf 9150593986187708924056) (lf 16980599003)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 109412288176133265261609002)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 121510599237843) (lf 811091)) (node (node (lf 32437673615379) (lf 12886392886) (lf 32437673615379) (lf 32437673615379)) (lf 1548349) (lf 1810525) (lf 139105067180253)) (node (lf 123705863954589) (lf 811075) (lf 1859683) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 15906611405) (lf 7315693645)) (node (node (lf 15944596496389) (lf 1695879) (lf 15944596496389) (lf 15944596496389)) (lf 12148170917) (lf 103367511432038939215052822) (lf 8523800679)) (node (node (lf 51129505521685) (lf 1695936) (lf 51129505521685) (lf 51129505521685)) (lf 103916399599773) (lf 123709890977949) (lf 17114833145)) (node (lf 11476967587) (lf 125907840344261) (lf 13134568226422340206660) (lf 3457321))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (lf 130304007577741) (lf 6510223377) (lf 1135037413930598572)) (node (node (lf 7822230218758660702340) (lf 102265050841116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437512784544503578646) (lf 48933972287513) (lf 2040055)) (node (node (lf 8117414157133615939724) (lf 15033172047) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705591) (lf 53332690034775) (lf 3260675)) (node (lf 125905692565667) (lf 127008023060679) (lf 108203214782563297027211302) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 2214731785) (lf 3506547) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 8043744303020015894674) (lf 1657385143260479568)) (node (node (lf 10330573015638421454868) (lf 1597620) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1116998272919339160) (lf 6376087579) (lf 17114816699)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 9371810785588483047582) (lf 53332690051105) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 6241755205) (lf 15906726059)) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405347) (lf 117112149942421) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 125356540198966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570745373) (lf 68725718605909) (lf 69827243663423)) (node (lf 106113677893777) (lf 1859779) (lf 7181492323) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (lf 129205167022243) (lf 647239) (lf 7315497005)) (node (node (lf 99516339626131) (lf 12080840728) (lf 99516339626131) (lf 99516339626131)) (lf 12685058213) (lf 9076798002144061571222) (lf 7986798647)) (node (node (lf 85837127663781805736280084) (lf 15302393956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138589) (lf 123709890928845) (lf 17114603713)) (node (lf 15235080355) (lf 125908377247941) (lf 130307766132901) (lf 3244331))) (node (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 123709085524113) (lf 1957999)) (node (node (lf 30238650343447) (lf 12886278184) (lf 30238650343447) (lf 30238650343447)) (lf 12819292327) (lf 136903762043093) (lf 2040025)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (lf 69823216672799) (lf 69825498701855) (lf 3350935)) (node (lf 99517413499013) (lf 1646665) (lf 9076870068535266394278) (lf 3244349))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 918828892453707908) (lf 3244399) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 5839167571) (lf 8523735087)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 12282306713) (lf 123709622493385) (lf 8389615707)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 105785658223678075989245982) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (lf 57727649128487) (lf 12175328519692063703106) (lf 128108474212521)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 3288719401) (lf 51133264076821) (lf 1007735)) (node (node (lf 10268876937) (lf 14362771542) (lf 10268876937) (lf 10268876937)) (lf 94905178124557991190806554) (lf 14832853147) (lf 1711436586065690716)) (node (lf 53328528793629) (lf 1581245) (lf 12986944728738600517664) (lf 3375385))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 100344827939109294114897932) (lf 1941613)) (node (node (lf 10403111059) (lf 1474567) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 972894631594852500) (lf 2056403)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 68725987057741) (lf 14093884496544365527102)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 15369789603) (lf 3178785))) (node (node (node (lf 7379454317793297612932) (lf 3539297) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 59926672416811) (lf 1827023) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 53332287348821) (lf 16712130743)) (node (node (lf 121506572230805) (lf 13422362691) (lf 121506572230805) (lf 121506572230805)) (lf 103915996946589) (lf 139103053717661) (lf 139654890193120)) (node (lf 55528088969251) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 110514274869385) (lf 7047274537)) (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 102157552558725185994768402) (lf 1144045712696983758)) (node (node (lf 7896026205551489900678) (lf 12081004588) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16711688373) (lf 136903762026649) (lf 8523833403)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 123710025162911) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 1794243) (lf 1925227)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 12544182333624451366932) (lf 1007715)) (node (node (lf 32437673631771) (lf 2031796) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 14698569883) (lf 1711436585126035516)) (node (lf 53328528744465) (lf 565315) (lf 15101321377) (lf 3490073))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 14832738501) (lf 68726792478821)) (node (node (lf 15944596496403) (lf 1572999) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 103367511432038939215151174) (lf 1728691)) (node (node (lf 1286173) (lf 1597632) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 68725718556701) (lf 17114718399)) (node (lf 6644097059) (lf 97926090784102505085681668) (lf 8634112179769926238370) (lf 3375401))) (node (node (node (lf 42334217707533) (lf 3424613) (lf 42334217707533) (lf 42334217707533)) (lf 90673421184014633310388236) (lf 6510223437) (lf 130307497500845)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 48934106505241) (lf 16577781943)) (node (node (lf 121506572181645) (lf 2031811) (lf 121506572181645) (lf 121506572181645)) (lf 1564735) (lf 9298167940976811278492) (lf 3195139)) (node (lf 10773348923200854310916) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 128107668906121) (lf 57731139051561)) (node (node (lf 1140957193) (lf 3359091) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 14698602707) (lf 7449976913)) (node (node (lf 13745439023113) (lf 12483723322) (lf 13745439023113) (lf 13745439023113)) (lf 16711688345) (lf 1794139) (lf 16980598971)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331913224) (lf 1679437) (lf 16040960235)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 864788446912512144) (lf 119311307530437) (lf 811059)) (node (node (lf 50029859659795) (lf 12214362166) (lf 50029859659795) (lf 50029859659795)) (lf 33539064438813) (lf 53332555817045) (lf 16980353213)) (node (lf 123708011454623) (lf 1614019) (lf 6913040483) (lf 3277083))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 14832738445) (lf 7315693613)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 103367511432038389123694614) (lf 8523800663)) (node (node (lf 33537319477261) (lf 14228652116) (lf 33537319477261) (lf 33537319477261)) (lf 139100906021037) (lf 139103053766869) (lf 17114833089)) (node (lf 15235063971) (lf 125908377215173) (lf 13134568226422340206628) (lf 3506473))) (node (node (node (lf 9887797112474236461060) (lf 3359079) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130303739076749) (lf 101553310987325458780586000) (lf 1067481769849749676)) (node (node (lf 1237015) (lf 12886179868) (lf 1237015) (lf 1237015)) (lf 11437512780695877238806) (lf 53332287234073) (lf 16712130777)) (node (node (lf 8117414155484147122316) (lf 2031695) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216705583) (lf 69825498701915) (lf 3285391)) (node (lf 125906229436579) (lf 7896134315035445444742) (lf 135805324288167) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 5435957257) (lf 3539315) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 1744981) (lf 1657385143260479536)) (node (node (lf 10330573011789929414664) (lf 13423247432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1531963) (lf 104576584825608357357961242) (lf 16846250171)) (node (node (lf 14966579351) (lf 16913465468) (lf 14966579351) (lf 14966579351)) (lf 12953575585) (lf 53332690018337) (lf 3408145))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 7315497029) (lf 16846282987)) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 119311307415701) (lf 2023651)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 1423171021246398492) (lf 68725718605853) (lf 69826438225983)) (node (lf 123705863938193) (lf 1613893) (lf 6913024035) (lf 3522845))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 778319) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 12886147096) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 9076770979996205891734) (lf 7986667575)) (node (node (lf 85837127663781805736230924) (lf 15436611686) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472885) (lf 123709890928797) (lf 16980582625)) (node (lf 15235113123) (lf 117111747289221) (lf 130307497435301) (lf 3309867))) (node (node (node (lf 95118293049477) (lf 3506535) (lf 95118293049477) (lf 95118293049477)) (lf 8707709974640019669132) (lf 1008921229322191048) (lf 7449960551)) (node (node (lf 47832447000599) (lf 109962437656616) (lf 47832447000599) (lf 47832447000599)) (lf 12819292311) (lf 123709622509769) (lf 16712016089)) (node (node (lf 4228128799) (lf 16644735060) (lf 4228128799) (lf 4228128799)) (lf 11732696719070832476190) (lf 69825364451415) (lf 3424517)) (node (lf 125906229502117) (lf 44535120437257) (lf 8781695141208057757862) (lf 3277117))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 99135754527527676485861384) (lf 7047274597)) (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (lf 7449468971) (lf 6107603027) (lf 110621361574202983892762670)) (node (node (lf 118209782210711) (lf 16644374568) (lf 118209782210711) (lf 118209782210711)) (lf 16711606425) (lf 136904298930389) (lf 8389615675)) (node (node (lf 6375596055) (lf 16644751446) (lf 6375596055) (lf 6375596055)) (lf 140200686117047) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 1679555) (lf 1049465172316979368)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 51132995510293) (lf 974947)) (node (node (lf 14563942553) (lf 15033860192) (lf 14563942553) (lf 14563942553)) (lf 138001528610971) (lf 14967070931) (lf 1711436586065690684)) (node (lf 53328528793625) (lf 12953559201) (lf 12986944728738332016672) (lf 3408153))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 14027432133) (lf 7315742821)) (node (node (lf 14161240211) (lf 1474695) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 990909030104334484) (lf 2056371)) (node (node (lf 120409073868947) (lf 125356808634426) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 53332555702301) (lf 14093884494345342271550)) (node (lf 8265006124671490523280) (lf 55531042086981) (lf 15772475619) (lf 3326241))) (node (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (lf 59926403964965) (lf 1958095) (lf 139104127639725)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680295) (lf 48934106603545) (lf 17114783975)) (node (node (lf 121506572230797) (lf 14228676692) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971885) (lf 139103053652125) (lf 139654889996480)) (node (lf 24741763391493) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 14430150867) (lf 1076488969238724782)) (node (node (lf 7896026205551422750854) (lf 12886310956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711590057) (lf 136904298930377) (lf 17114833147)) (node (node (lf 10805829783) (lf 16644833376) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 140202699612375) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 1925315) (lf 7449976939)) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 12544200348022960848916) (lf 1007699)) (node (node (lf 32437539397651) (lf 16912908412) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150619963546) (lf 16846119067) (lf 16980599021)) (node (lf 10625756950164884652048) (lf 581699) (lf 15101305041) (lf 3522841))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 15906480325) (lf 59930565189677)) (node (node (lf 46730922074131) (lf 1597575) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 103367511432038939215151126) (lf 1126035161941164210)) (node (node (lf 18143888236565) (lf 13423345736) (lf 18143888236565) (lf 18143888236565)) (lf 103916399665309) (lf 68725718491165) (lf 17114587327)) (node (lf 87650737709102135901454371) (lf 97926681115943859833552900) (lf 1876069) (lf 3408169))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 90673421238059478307602444) (lf 6510223433) (lf 139104127393965)) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 53332287332425) (lf 16577650871)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638576148527) (lf 9298154428528259072156) (lf 3227907)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 8560262142083443769540) (lf 7047028777)) (node (node (lf 2214731789) (lf 3391859) (lf 2214731789) (lf 2214731789)) (lf 16040452267) (lf 14430134419) (lf 7449976881)) (node (node (lf 18143619768329) (lf 1573044) (lf 18143619768329) (lf 18143619768329)) (lf 864791196094234776) (lf 6376104027) (lf 17114816747)) (node (node (lf 12819095707) (lf 16644866148) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751548590) (lf 1843297) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (lf 11879653543) (lf 5436448837) (lf 15906726115)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 121510330785989) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 109963377180726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 68725987057755) (lf 1139548160517701820)) (node (lf 88521223381137) (lf 1630403) (lf 7181475939) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3342687) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649251) (lf 15906480269) (lf 8389501005)) (node (node (lf 46730922074117) (lf 2031623) (lf 46730922074117) (lf 46730922074117)) (lf 103915996995733) (lf 9076798002144061571270) (lf 8523800631)) (node (node (lf 51131384569877) (lf 14362869846) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021021) (lf 121510733455517) (lf 17114800353)) (node (lf 11476983971) (lf 117111478853765) (lf 13134550210374361710628) (lf 3522857))) (node (node (node (lf 9887797121270329483268) (lf 3408231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6936768500368374268044) (lf 123709085556937) (lf 1135037413930401964)) (node (node (lf 30238247673875) (lf 16644276252) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503480342) (lf 123709622509781) (lf 16712016089)) (node (node (lf 8117414157133615890572) (lf 2031823) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216705567) (lf 69825498701911) (lf 3293443)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 128108608413863) (lf 3522875)))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (lf 8486322024707362447494) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 51133264076883) (lf 1657385143260282928)) (node (node (lf 10330573015638421454856) (lf 1474639) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 94905178124558541550665770) (lf 14967087323) (lf 16846119099)) (node (node (lf 8191210140627843104918) (lf 17047683198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581247) (lf 53332689952801) (lf 3457297))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 5167947789) (lf 16040943787)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 121510330671253) (lf 2023635)) (node (node (lf 120407194837147) (lf 16644489270) (lf 120407194837147) (lf 120407194837147)) (lf 1423205656064114732) (lf 53332555767885) (lf 14093884496544902529118)) (node (lf 123708011454621) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3440927))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944578930204834) (lf 909391) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (lf 12148056213) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 88521223397525) (lf 2031808) (lf 88521223397525) (lf 88521223397525)) (lf 106115557073053) (lf 123709890863261) (lf 16980582593)) (node (lf 8338730055520019054755) (lf 125907840311429) (lf 1062977070778040516) (lf 3326251))) (node (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 941365585509941392) (lf 8523735147)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 12953510069) (lf 136904298930391) (lf 2056315)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 106115691405495) (lf 69825364418591) (lf 3449251)) (node (lf 125905692565637) (lf 99135754527527676485877828) (lf 9076843046387410583718) (lf 3326269))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda085c04902150196023806495c70a5c5714a6b82ca29aa4f4c04913d12c7e3408b1d8b6a17b258dcabd0e512c6637583f30bf12c5e24280fd099d0cbe1978088962b081c07e82f4962704ac0b9476d8eda001a588c3c308052c3e1088230961b1a6c351867f055627e2585c25304f11fde40387f68fe322dc3f84a19815a2862584c5c503bd273e45b89ce960f094419547b38e3a0caa3b7c25303bd0e6609b80070ede1eca1cbc399011e0e5a582c57109ad001609b8005048d2c0e229845504f52c06559872895ff1b24362864295fb1c7412a832a95f715fc2be89f895f302243c788a30f89137e10886810be1136626c86bf09bd2bde380872890071bac1f984de8f2b0df44018088865f221c3ca4329865e1b1c1944af58a46149419643e7876a0f9a2b7c14d0add2bce1b6832a95e312142554aef8a42147c26b4a1b86da29d241dc83b14361cb2576c6a909552bae24284d095d311bc3514ae78b8217e2572c0f50ae2136a571c63f04b92b860f7825104ed2b7e12881de95bb1c043a14adb80f606dc0bb476b91461dac003480b913e202a56cc0fd02392b5e07b811c8f0f227c3c34ad58dce2b4e2e486ce95a303f40d584cf108716943bfc77f1085262e4c586dd12812b3e38385490e5120a64148424959b0bb408c4a9185860d341714a6f8b6a18245378a910ba91f9645b87e505e92b2e32287369593123c27c84c2958f2afc52b8728958b131436682e295871b243014ac190ba16a255fc54109552af635784aa957703ec07b89b0957301742378406956f15c42704ab58e562ace52b84aa95631c9c557c9f30d452ab607e86dd05e52aae15982af01212aa643785d2954f06ac2d44a258e4a21be512886e952b13d454a4a8389ea2a0a3d7c6510e4d1ea645087a88f0b1e143d747918f220222552c5b50bd52a8e0cc814a8fa701fc13e47818f021f4a550c30d133d2a7e36186f90bc11f4645087d0953b07f41714a9b88a2179254cc0d515052a5e1868962952b11bc2d44823904610924eac7d311221eaa41ac9d510692a4e2ec8a9190d61f3a547c3c30c221762546c54315112a2e2eb86b309592a2627783c309612a1e387899f0ebe258a541c1ab15052a162798a8380ba0482540c6690bc120960f382348eeb10943ba882494ff01fc13f4a7d841a0dbc17847ad90c61eb253dc3d90bc529e630b846f080929de2e086eb07e6186c2ff41c78dc218740e34a758db608441784a398e0e0dcc36b8a390e4d29ce25d83e294e31754356872694df1824108822e94db0844307823094cf1554533483f916e20fa535c0bf0a4a0522401c795110e200a534c3db0981299e24884c694cb17041ea861b0bc5274e4e987f094c726dc4534a61815a0a440484a5f8d0215dc3a24a5d8e021c9a3a3c6350d220a7414b832a838f0fcc51586c90bfd070e0e1808b038d1d163a386a50e89296e386831e94b31aac358874294af22b441bc8a1106d295636b837305e50e361c68091027a0e3c196438d849e0e32529c3d50bbd2946243853b095d293e340869a949b1b0c39b4a4b87e61382524c5c50bc1208641084248f770d34196438d871a0caa3c1c7830f75291e1c98395012129161b98962948709441984a418aca123c2614a1d8702287251fc5770e8528d61968331032228d2156c2ad012128f628580e3025128ee36484c294731d0c45a88a6940315042d44875940221d251bc25104f128d614a8090946717042ef4a3186ce28be0f882e2945b07f433585e08f7322ac3dc4a2b87e61bac26e4a298e0e1ca2513c6bb06591f8613787e10e4d289644888ae84770f542f1421583de0ab410a823a9447006c510c3b5076e107250fc27704f2115c0404a1d8706024250dc86311612866147819101211ef63c287bc8fc322bc44887e0942f1a8c2ec8a15911621ae455886a94271244261441f883e107422383e68eff1dfc42e4a11890a12b2507c6e909b51ec645287b0928b037c4a249f78b5227dc41a47d9914a1f62506c3d30bc9259e4b3801a94171444285897c928b124c064486d914221b2464c9451192006a504c917125e1d7c4964a078e7e281645a8858940726dc3e64a01916e22224ffc3730e8527f63f288b70f4927ee341867d13f302242128791114a208225ac6c9096a178a430c86310c122a645489f79156216a4fac48f09b927ce4de888a93e31a7439f89ef916a222243cc8a110f11fbe3c287ee93db21a445ac8b7116927ae38a86ce93d30654062810893cf15dc2d249e58aca1cda4f1c8bb0fd322843f449e18ebe253a4efc8bb13bb228442149db89221b3a4ecc2110bd9275e24784d693ab22ac3d348958d721ca444a89d3916e229a4e8c54d0e51273e44a86b8939b03ac17149cb869e0b8a4e4c6db0bda1ad417a49c78a661c923ccc8130ef702243bd8798938b01ec04849c38a9216924e0c783107526fe02780b0937b22ac45449bb8db616d40f482110baa17b443489b9916e21d24dbc8b70fc926d60058015040926ce0ae815b00de04bc09689b1800e02243b688a50f211e2e0ae815b00ee04bc3c58771800e1dbe3b8876e935f224443749ad892a13824d5c8ab106926a600384250ede227c41149a78e0e1c9a217c42f0035269636e80fd09d61342109c2130d0617b22a3c46d0a8e16a24d1c5390ae616924d0c3d50981) (q (ReplayFast.packedGroup 6 0x252c46588f5016e2ab453a85bf05e2255c4ae80f5040e071c4a7805d08de1fec1558a99150a032c0b881770256019c19087f301452a663d287ab0fe21e4c190806716251fee02e85bf01f613c4576896701ae2d4a05bc70d0dae13c415c87e70fda1fa45a887f30f5a22ec3da83210e86060c28d80b68c630ae43868b4d0dae254446581ab034e06b419780890ef61ed43ee8813000a2ab453a85bf05e2255c1f8895d01ea03dc08b8207038e253c53c88150fe222d419087430a3604da002c70d0fce1fa43f988bb0642296c3a187410a3618c4002434385721d7c3a989630e1a2d3436b8b2709e225444a588cb169e1fec1a188cf953203545968543119e013c029805715da26dc3f48b23117618743a0868112b91fee15c870d169a1b5c27889511296232c3fd87fd10222d445568a750b7e0bc44ab83f112ba03d407b820704121dc40e3805301ae253c5a9c121168a29e25a8c7ed0fd2218445d87430e8215ec2ba867f065e1dd4239853f0b512d3e0d581a7035a0d0c3fc8790969b1b5c106868505e2278c3a04b4b8ebe23725a4c0e701b6006a5a3c655151d2d163e087aa816f04dc05b80f702352d0e23689f8962318545884b418ae22cfe1f484d8967b18c4003c0070fba091a59dc5f90d92135a59cc4f100ba185c2378a85080e129c2d44b37916a1d02596c75f0ea6258c36b8b270a86138c54c8503165929ce0d5854309e229cc3a34b3594ea280c1174aed86e61b5c15c85bf162e0bc24b9c3f3083125a606a81210236014c02b89690a8616a42588459075a2c5c57682f092d325a44b98993162e22aa599c3e91663017427a8a78962f083458b4b2f90a61202596c957090a15dc568419586de0652595c957061a2492594c019002e006a593c75f164b1d744ac49b385721e943d389b70fe21ee4178819502ba082403589b2847f08fc4d848cf93fa233c07e8956964720cc42c84b10b520ef423484209643015c02982b9136e1fc41788195162f082451048cf86e61b5c15c89fd024203d43d289b714ea0bc4467895c937719544dd49fd823a27f42df4afd878a12c2560c943061a245255dc7ed103a134254cc0d50ebe1d744a789590a8606ac5418a7388de1ea45604a6185521a8a52ac6a314631f444464a278412078c118496d861a25624b3c45b0f320fc24a6c6e10dc6261248dc0d50a8616a42588459075a288246ac6190b82234e2f185e1089e0182467c207038d22de0f4823491571b5c17841958572083411f82f10d4a0c7a087c195018a043a452c35300f609da451c6c50985228612887b30031227e1688afd002d227623d80b09137136426d86eb07ed22662e186ce912f0b44167842c9123221c581827b111f1144263488788a6113c26348838e3e211c196438f827a0e3c19442c985920e44440c71b065521ee1a382af0566218a433c6c1144d218e50e8091027a0ca2300c5250e3e180442ac2cf0661213636284c490971b3426346018e3e10b442382d1066117f62fe86bd0c01211e0a3842c90630ed4263438d86a60e32417c6dd1461006e46c801a905723344154805918e20123a6c8d512cd1a3e01c868e8867234c21943b7809a0eda231c29d0e990fe623183f887eb118c1fa43f788c60fda1f8c45b07e10fbe22d83ee87db116c1f643f1875e0fc21f7c3af07dd0fb61d783ec8867233c2194019803210ca007c00f0865005e00b8432803725b400d482b929a006a402c91b003510b6216801a876f0edc00d43b98772006a213c42700350ed61da801a87770eec00d4779900a1de23ffc8050ffd1f7e40287de8f8f20143e347b7900a1eda3c6c8050f19109642a842481132154044400790aa001a413c855105d1dce44387729023227c4084821914a20823b6c8a50ed91fe645287f88efb228c3be4807914621320c5c80703151f5e40387d68fc7201c3f147a391421e8a015c8a10055206645088188f4322ac3d0479791561e5a3f9c8ab0fe51e6e431879a903b218c423481b90c620723c9c8910f251f26448888e8f87224443d47c19122206a28ec8b70a3902ee45b80ba8d73226c35c47bf913a1ae23d1c8990d711e8644b86b88c672204319479f910618ca2c2c8670b091476425851c891b20c4246444590561112212c8270849073e3e481ce83171f0c0c5479d8f7e062a3cdc7c1031502ee3d080ba8f2f1e8c05d40a38f3a028a3c9c79f01451e3e3cd80a281131e5c044477d8f1e02223bbc793011100ae3be802a800f1ddc00347738ee6001a3bcc779000d1d363a686350d2126ce19a89b29443010455d438d85920e323a3c4ef1531119e2338746883f288420f49bb8c1226ea518c4e7162d084e36d82128d1f0ed453941c78a06071a343c2c5146116fe15c8a54891b0ec42464585876616fa2c1c45f0d0d160622e8584890311742c0447f88ba160a1e7c3ad079d0f361d683cc80bf00fc02f43f1808a0fc21f7c04507dd0fb602283ec88eb116423a43e388ce2982030c3b507c5011e023806080c7011c031446188c211fa23ec4610901087e230847c821f0124087410980920422086c0490219012e025821e8b27119c347421d80960872232c4650b25126e1dc849a87cb0ed41f2468d88ce1a32348c4670d211a4e23386928b9b0eec2e6459588ca16522c8c4650b210fe61db83f887eb0edc1fa43f7876e) (ReplayFast.packedGroup 6 0x19ec2fd4b6983fa19ac54f873696471d7c47d4005800a2c8c5adcb5b12592d9e2b88b658d021b4c39f4b638c8e16dc2ea4b61890e14d42554b5f8cfe191c34e4b5d86ee1d0a5adc93f05fe257a5acc8610fa92d5e1e9861b0bbd27c6306868113e12d562ea822f0b66081c2fd4b53811e022c15a4b5193de1a725a7c7110cc61cda134c95304d12d2e4a7861d12b92cee020803f0239041e08384dc96730fa433d85f8951303542a18a890e8d2ca6435881695131e9c4d58a88964700145918b29165b0c0c48b4b2986022c8e489830d12650d0e334866312420d0a590c1e90ba92c4e41f87a4942b285434e4107820e119426b4b0d89e203542a184aa95a70aa44874ac38e1a166254cc5c10c32178251fc015001a03c250bc70d022926ce2fc85ff05361a42467c3f30b8229dc2fc829b0d22087431a81d10bc11f1639f89df09991e4e154865508de285a3c7c5350a7e20a2397c67f1041196e2e087c10f921a8c35086450cf6177c2fc83bd07d20ffa2ccc6d5147d045636986810e810016002811488ff03f424284e70fce1fb44d587ad103a12ac08e811b105e145c02b817f035e11fc40387c4888b1ddc40883ee84871b6c108860904850f2640c888c848716d42f7422b840e08c208ac99d12c20c345044005800a250c3af8948814718742fd40058146257c00283730eaa267a034c00f165100ae044832f0fba1ed41238137064900164be88eb12be1d844c784f10eaa267c38686d712ea235c4b582b9125a0d7400282a900d223dc01586450caa192c32d8737132e1b1435d8115136e22d45568a750b7e0bc43a18987133203d4103857114ee144c26d41158f4a205408a8057035a11cc036878f0196019c0bb411585721c345a686d712ea235c4b580710e8623043f78aad14ea16fc1788aed130e266407d820700a6259c53b8a7912e101c62ba857b13f101b602b81ad024101a6278870d0dae0ae419a80d50356150c46789b302362c84090402b85520ae43868b4d09e21b5c4ba88d712d608ac4db88b50b7e0bc43a1874101ee08242ba867f0056032c06b8113022a05dc576877900ce11cc41487930a7e217c2d4402b8b7e03dc278806915da079c01540698552015c0d6847302421eac3c9806d00d226a2015c5bf01f62bb43bd8053105211b429f8071079200ac222422b85520ae43868b4d0dae25d446b896b0456032c06780d702ee05c4033812b0e5e1f9c3f983250482090c3bc87710b311cbe2df8aed02260454239878e8b331fac3f488bb0e8615d42bd88290eee11b402b81ad0f2508ae44487a505520ae43868b4d09e21b5c4ba896b0b32079c0f187fb035a2bb451087e913fa22ec11587430b3e1a8a2ccc7cd05721c345a684f10dae25d446b896b0b32265c39788c10fde2ab453a82f1130e26641038a7712e2246e02e861704691cbe44487cd0f4a1b5c4ba896b0e861d042bb867b0d02261c4cc85c10e5e08bc11a86a30412014c2cf87fa8e5f1bac30286170bf20fcc4b8400592be24b41ae8755133e1c3436b8761131e25d446b896b0572244400287370d8a1aec39788f714e625c446789b7116a2ab453a85bf0e86261c4cc80f50ae2292a467c54303562d3427886d70f4a20cc42c88cf0a8e16942d487e90aea22ec3a0867f0af611cc4fc472f86ba1cdc38987110d8e25dc1d4872f05be07ec0bb807f16511cbe4bb82e314fe00645a440059222257c3aa899f0e1a1b5c3b0898f12ea235c4b582b90c8a19ac4cb800514e625c439789b7116a2ab453a85bf05e21d0c3a08987133203d410385710cf61bac1f98ac309c11cbe0d580d505721c345a684f10f4a20cc42c85990242046c0f281eb00ae246a002c9110cd6265c33786670e5e19144af892d06ba1d844c78755133e25dc4ba88d712d60ae447b8a9901962d2416a8005003226dc5568a75130e2664375849515a52a66337866712ee1a1c0bb817100fa2ca40a1801a800b1e9415c870d169a13c436b859903ca07ac3fd81a7035a2d3c5768089065e1f743da80048ff7048408d805714411666444886910661f3430982b90e1a2d3427886d70ff617642ea87e9078e1acc45d84ab0e8614d42bd85991619028e0518b4a92d3014c11840bb891203dc05d494d854e01ac13748cf89e2165c0d589688ff7184c2ec83ad07962bb402b82ab046902de24484aa814702dc05141178ebe1d4c4b140a38146045a1a1c019002e003c40242698032005c007882a822f0ae43af8b270ea62554465894b12a2243c278896305521b5c3868b4d022e0d0c5568a750b7e0bc44ab895d01ea03dc1038209038e253c02e861708de1fec46787810f921e4c11a82690d45233e23784f110be1eac45e85a9150a1d0429a853f01ae19fc4d443438fd61fb43f487c10f5a218445d8b390e861d044a785710aee19ec3408957129a257428183f30c3a2cea08bc2b90e1a2d3436b82a912a2252c46581a7035a1dec1a18aad14ea16fc1788aed12ae259c4ae80f5022e081c0f381c7129e185c53c82350c631f5c40f4343855225444a587eb0fd21f2445d87430e8215d42bb859f0cf61a0433f8957129a2574414865b0d46181430b8613129e256c1f98ae68147282405180b78ebe1d4c52240a384c60d9c3af89550ebe2c9c3a9894b12a213c44b186d70e1a0d0c31888cf05721c345a686d712a2))) (q (ReplayFast.packedGroup 6 0x25ec43e8879103a22ec61484ce85f30ae41b982f892f716d430385ec92f3139c4ab48e791ce26044bd84eb12f1260627884e71301239e47188e709ca2392651c54d15e11eee16187ba98570fac36a84e90aee30ac35686b30f8932864bb86630cd201a264fc05d09ea048264ec2950532077a5d1c7190dd22e8a54dc4571535326e1eb8ac499330b8c1ac831a992f2af43924c9586ca2732256c4ad19271acc2e945398a7215d42d24c9188de168a5dbc5b7176d323e34085ec90131dac40483cc991b06ec0d8809088ab05c40b784550105322e2e08a7717c22c6204ec09d0136169a4a4cac11291322653a82110d6a17b2643c48f09f6130a633c60718cd321607e87850fde047c0be8aac990706b4155811f0d461f243d549b1841a08244d84c8197de047a63fc19d021131f60f085e298f71b6c07e84ed07d631ec26886b70d660bd460285ee98f71b6c42488450fde1f0c17a86b50bdd232616282c7119131e65fc879098e30844638811498ef1adc2684a058e8628142d24c75891e13ec37189d713ea311c0ce84c30a3e1192639c64d03ca26a2638c9e305ed2d465a8874098df22e443585d2940708cc50182f698db033c06b876c98d7033c08e43c98d460f242034c6997f20bd2633c1150d022d42632c8b50229318e4d584a898c31c944f98a4e98bf1c944de8840899b13342d14c5d8af215cc4fc4c5b85522aba62cc53309852abe557872c98af174c62ac6ad0e49314e30686830d413146342867f13f12b1e2428541158d313e237860b149d31360d589c297af2f5c2034b1f8e4a22a42d144cd8efe1332552c6070da61a045524a0f8c0e2c7a3a7c74f141d312e3588724989311bc2d34c4789ba135c0ce80bd021130de3f687e9103a22ec61b4c45953230c661885de8efb1df403ac78900e90ffe38483fe988712142664c41891e13021ffc70b13f10f062bb807112ce0f041ff4c3f8b8e1b3a61ec555098530ee385873e968711cc5a14c3981fa13ac55686b7099d30de26786af0b3130d61f484d298671adc35487ca986300ec0304c2f88de185c3504c2d8caa1a72615c5eb10fa21e440e88bb099a30a63578be8984f26ac4204c2590e6308e3eb891a9843133c589811a983f17140fa823a8427084c5104c1d8356046a4eac61500ba08d44ea811e98371f0442f4c1986ba250a531ca6305e9305e07a85711135305636684c29827131c2ee8736956703542a68ab313a1275e37184fb13ad304640783ec960f0b3c5834c0f85a205041964bdf955a2f7c4174c0d90c221f2605c3ed1022208a3ccc5ed0bd6083c3cc4ae58f5a218408d8ae50b491e663cc83ec98131acc5864c07831e0422602c7c30fd5300e26084c300720f92600c84d089a228a5ffc05301a604825fec6b10e812ef63278bbc859b096c0ef42cb85960b341da4bfb83d20aa432a8a6e97f30aec15e876c97ef0f542f18bcd8d921312421c4f1108620ba479c35b11e52ca623784f300ba19445e683c30d5a174c594840697eb1cfc4f7c9ef0d352fce52e8bf193e61a725f7c7a910b92fb65f2865f17d726bc457872697d31b542bb873e96731b5441f88b5099a2ce439f4be781aa15345e089d097cb197c5904be38dc217fc2fc8be18536087241ac4ad106a0472558c65905522ac25efc81d0fd9281e50385a2979f139c2a08725114e22b4458883f106e21845e7893097bb041424b8a2a9423139c5084bdb86ca036c1714bd989e215045e0872497af1f0441c4bd193a222a45e84bd5858e0b1400d4af189ce2bc2500c4f108e606b45004bd3825a068c0ad4bd189e611bc0d58a0093f71a8c34e847308da27ea5e6c4f10ca2184c02e83c317992f3e2a084850daa15dc55f84cf02261692561c37305722b0c4f18aac979b15042378725080e20644564bcb923a18744954bc989e22afa5e3c2b906e629d44f18a16978b0dc41b787769787126416386ce978322b441b84b0977f036c0bb4bbd8b6e2c825ddc17d05e51d3607380db0e990a261448285045d2746383833913a105ee0bd811c977316dc2e94a7d857229f25b6c2b901f62db20f6c76b03d92ede41185b90ee12dbe4108b8f16de27e25dac3730e812ece24384a89763069c07d811e975f19fc3a04bad8a962eae32b872497530aac04f86a2974f116422f869a96eb16e45ba4ba58b82186c2f04ba3892a1b3a525c6eb14952e865cf8771104b014c4124b9f83c6082411747cb85e22c5c17941ed8f9607b25cec5c507752e6e2e285e49733014c0f5823496db0dc4179464796c62db432988208ba3194c32385d110521de424480cf09592e5e388871304d12e5615382349727015c0d48120972301d41364b8f86f60de43c84b7583ca1752397c6a30e5e11cc3c84a7f83e229fc00c4023845e008c119493596ea0ae449a4b8d8a6a16925c5c35d06d223d25c4c2e305820c6a5c3c45908be1a825c2c3b907761b3a21ec43d09612e0e236853f0b452e06255843b09592dfe1d883ad0959233e375861b119d2df63868b7916ba046a5bdc4870a6a15d428e43998a360e625aec70d030e2d725bcc17d02fe1d0a57ccaf9035d0e6605c839896ef117c22e873e96eb0ec41d989ce96e71c342bd8b5c8e5f1a8c34e846d0e5d2dc6386837516df1a143a04b6d96c617641e38820949b29342f24b23800a2424591890696d7) (q (ReplayFast.packedGroup 6 0x113c0c8844b011a02c4646832706621b3c13a815f091e0e4426483f50c0619ec4ab84e3034223ec4a7895908de1a6c449878511ba24cc07e8c0a864f1b1437e8164832328745238275064e05cc0c881c484eb1b3c2338274871b1c7431a86cf04eb180c24783f4843f0944009800d112e0d4c167807f00f6006450e8a470b96215438e8197071a0e6c64e829d04ea190a10ac2510026003444b8353059e07bc57088a500fe00642e58855193a0e72031c2510026003444b8353043e07bc57088a500fe018c00c821510aa0e760cb8090843f297c1288353043e0b241bf8766843f003403282cf0da209440098353062e0e7450e807b04f6087c0584a5f8026003444b83530e2a159439b89838cde199c00c421f8896087a37ac6bf0dea0592368c1f11929059e336801882cb0944009800d112e0d4c16789c51a06006445085cb10aa1c741b681970d9e1b9436f8a931802059c683827b03c207c43338ae102ce09ec3228165077a1b8c3708a970dca1b4468589830ec624bc380895b0bb221a445a8995822a24aa4c1cd0b04f6191468485330986038c52f892f0e0230ac49d8983132a23a407e8c709857176443488b51856249a52fcd0b14bd059e0b38163098530061478c009a1309ec3228d091a17342c309860d1329342e48186071209297e48088ff120624142ec89ed14bd342649787010e4a22b443685d91251341e1288353059e004c64e8277180321ec1cd4165898205942624a9387aa341a4e2c2510026003444b8353059e2a4c60081f30b8a327468383db0032199442a827d032e2712683c5c503e613042f285630cca0062600ca9304a2004c006889706a632fc60084c10ac6059442a8018980309441a982cf002600341f2844f089a11443e9827b03aa2864147887b02e60c9c0cb86cf0dca1b7c1cd4a9384a2004c006889706a62c1c45083290e2a30042b1807f027a038c26083bd089e0f6c3e9827b03c207bc1508aab152525be309861712dd341632885d8952723744a7896112b623ec30a86511526246a681c3d10ac61302680c1d103ae0864452886299ff00bc0234cfd92c61d5c4ac4cfb82e205d4052808291570dcc4554cf986d619ac521c7130e6d225e1a981450e3e225c5214cf78a12268205bc0cf016d33d615582a500e11a5634a86850b52168c0d6807099e71c2c2ba873f0d2a168a440c385110128563408a148f270f0c3c94cf187c2212a677c25b10a933b62a084b099d7197c0f487e099d307d41714c838e860a2c39f4c79835a317602b811e84b31c741c08259065531464d589bd192d215638e88548f6718ec3d94c45861a24fa605c05d023d2b7e16785c903de2b7a45bc615116d2dae1038b6a96df1b5c5b74b8780ae2e1a5bbc6e118891e4e0f4879295a31b745684b298c222ca233cc3af181502ee06780ba828f00440a342cd8b960b32339c673085619e25b7cb7716dd2e1e2398c8293f72e1c4fd44058c1e10124c0c6d913011e4e30b8792807f00fc63c4ad189e22b425a1c45f18a1116622c8b429867117462e49b1808626c21d8c3b1186530e636e8c3899131b6c64449f18da627c257dc45d15f529fe1b28a7e8f8b1b543e2407188ba01c2605c45d18150be638682f893ef13cc4fb4ac789ca2b1a404c3ad1011041e377810690c70d2443148a1859e2282567c339159d314e1528c529917186c6454b6986ce2da205dc2bd01752c2e3328b0a828f1c7c0a342cd859e0b325edc2c717b52dee3858b7a96af17045ab4967808a259a3a6c0eb0e9901a64bb806891930b0c46443f9809a0fe21fbc04d07ed2c2e0f98b0a913b01ec44e4c7980ae014c63c4ce7955a33663f787be880b29b43188404932733644c94ce58d7a234a671c7d7045d2d165a2811e99c309541984cdf8156011a66ec3d50989307607e84eb1839336e66d88ee952f1b7c54b893094d7065c5354cd78422335a66dc31512c52a5e36f8a9699b31d8c4b14cd78c1e31ea66ac91d151a2492669c97d091e261a656c3810662074c12e48838aee2f7a0a3c14705a200540058431110632b41984cd18cd609fa4f7c9ef0e89302e2bb857518152c7e07480dd100929361f085e5149a170c2aa8561001d0f06308846f09ea1c043288725163e22b445788b10af620643e488610d3616a433f8685035a0f02667c7010ca2151429b8c5117e931162e085f9136610ac31a8c4487eb01341fa4bd797ae12a2666c9bd138d30ae2cc8924951b182c3408c2a93ef06ac2a189f701aa2a32665c353028205d2664c03900c1331e380873e8d73134440e86b8956b12142a680d51569331624d86ce998713d42378cba9983131426183bd0a66174c437872c997f1314261844d07c932f619c88f4997706ac2a485a911521cb243ac8750d3932e632885410d3a27ce4f9872488fb112c23e4c678e0219446334cb789ca15042bb8701115a217445d87250b461a545f44ad1890a2b4241dc0d50a9a20ec2554cb581aa15345804cb38e2a0b0c1a8832c9963113c1f3497f92aa1d7c4bf4caf8986130406f83b4995b0a5412e4cab8ca2329a654c6d7171e1e442bd8742994f16d430385d4985319443808c2885f31b5407e837305f2278c2cc4bcf9246249c49289290ca22f3a614c7250da630a2652c1d9058e20aa568c54315a130a634088a7137225ea4c0c5770d02) (ReplayFast.packedGroup 6 0xb3c09282c9071e06dc68580e306da2c1c36181ef054203cc0f8827d0602077c3228207053e09d444489b91332267c4cb86d312f50a7e34e827593321a044cf40f386a6094409282c9015e10ac34680f3122d08de50a8ca683df0d4c1288217015e049421582c90d1a03cc128823704ed038e1a9821704a2049416480af08560e44009800d112e04a434680f301c607c40f7827681c70e7407141ef8542256c4ae8c6712c503ce1bf80f281c7038c4ae4125815e10ac1c883530026003444b8251042e04a416781ef10f6220413d82770c8a07840f8868d01e60db4092859912750496494892b12621a0465386db0e022cdc43440f384a20d4c10b801310f609dc0f881d1015e09ec2258b0300c6003400a829f10c632340588177024a03ca0f7c0af06a6004c128821704ea0bec2868a190b2a07bc0db827d027a0e322cac27511f5143657088fa85f709d41a98251042e0ca409e82fa84eb08841c8806306a6004c006889704a2085c09482cf0392342c48b81f104ee09f41508b530c8a012c0ef86c315220cac06580e106da3004523831b012616cc46e895b12aa25444a5895d1266084453781eb0eae25642a084f118a21f9c43b821305dd012e146804a815f0d4c0098251042e02bc13a42fb836e23ea057c353042e0944009800d112e006442a813d036e22841b6839102520b3c057890311f621ec44081b904ee242c48281e10b2902be10b825106a6004c28681f104ee21ec16782510026003444b80190b9614340f881df06a6228410b8277193a215409e81b70e3a04a403183e70722256c23e80a9015e0bec683804b12be2554167801506222b5446e849b0eae087c4ac8b29129d143610b8251002614341cec35303c20e7413b450d922e004c00688970c8a0d4c10b825111420db41c88129059e22040dc850c8b3324f44a0859599561c0463288688a1b24a42868ca71255143643488b5125624c4380811485ef184c0f583cb1a090bbe17b86ab05dd11f613b81df051a0ad2233c05d09e60f0c11987cf135621ac25644638a1e187421044198372257a207c2cf04a2172410d81df046e06e6128821706a6004c43d827703e224b43b181b90026018c006825106a6085c43d827703e2225c1c8872308320b3c440840f0ec9028e37080a288332c0c2b441b986a6004c006889704a221ec10a821704ee07c4094806304f632c468082cf11020e440df81b9191a06ec23e804707020a7c58388a10cf61bfc21a8419124e23e413b81e104f6191423188c311d223bc47188df0c26150465c8725114e22b445a886d16c6059467a86a70e7d118e49489231652247410f892c88332f3c46d440f801a00540bb831501e5101643685d4873b21ec48b439186a6004c006889704a2085c1478983072209dc0f8892e87230034009889704a20a3c4c1887b12c10e362298172860b121417ec0fd09a10ac635a86a705e10ab64dc88b5154a2d941f48b04851f0944009821706a609d613d887b04fa08de0f88916843f140c4b942178026003444b835300fe087c4504215842e2b7a0dbc01315c20ac4156416584f609dc32281e10ba9018e03182cf0da224b2087c9970ca22672071c9630e02045445c886b1956256a031c6f500c6004c16786d104a20d4c28481650d8a0cac364821f021e074410a8331032e0a3c13d81b701c60e8c48b41b78c3a118c2fd40e384a20b3c1a980630a120594362832b0da20e34009800d112e0b3c3688a5f042a018c28481650d8a09441a9832b0662065c10f81290d92038c08781e1036e08dc1b6859505fa0c1448088ff12062424485890504ea27b4655430580c61424009800d112e0b3c3688a5f042a0594362825106a60cac1988197043e04a436480e3021e06dc11b859505fa013c1b6891706fe0c12183c21118510c1668581e112620c1c4c489850e020c1408a4307925e1c041828275022a2632182c8c111721f5c435892b046232ac108893a85fb15742d8423781560c120dbc35300c614240b282cf04a21b14195821f036e004c10a8331032e0a3c13d8645021e074437a86c9001a225c3688a5f046e11a422580190c6a0bf420e86030c0a0c1444e836d060e0e361c28916860f24c418389911312266c2bb868113dd0c1e49289270e02166445e87c9149e24aa182ca1d122d0bf620785fb07f10a3e2848a19051e024405480af036e08de21084190c3a0fe2087c35300c614240b286c9059e0944362832b043e038c1988197042a1b440098277193a077c50c887b012202a408741b7897612dc0bb410f85f6043c51e831681c7094416781ef15c208dc0ef4063859e018c36880e2825307cc0b3827c81c71d8c48b4063842a297c37a82cf04a2004c006889706a6018c071850d138a1b24362832b0662087c0cb830505fa09ec13b81e103a20c1c0878391148e0e1456d81b70ac604a400c804f071a25644ab894f126623ec4ae84e908de0fac2024391862a1d9a17ec19714320a3c04880a902520bf40874305843e09441a9801315c20c141588a471801018e1a98063160e1b1437d8164864f246c2378a5484eb1c042cc40638026018c128887b059e1b4448b4215891e13ec0b2419192de184448141678cca059a031c21f0dea0b3c1288013001a225c1a980630c0a0854032827b04ee19142ed81d103aa189c1c680190ac6)))) (q (q (ReplayFast.packedGroup 6 0x194c6494bb784a233d211bc2a9046d0ece36b83b2963b1b6c58e445b89ca116a22ec45d19f91a5633f869496cb1b7467344678c2a119a11bc609046d2d361bc8b4c93c71b4c5b243b386e6278a1b5c3b3176d038e1b580e2963b182458e445b8daa116a609c2d118250a7e369829e888b01142224a37869a28da630c353197127b638a89ec900f156467c46ed8dda201a0c8c3fb03211b4616286d08527114463041d78526075a69dc6b3095d34e637689989a6f2fe41794c6f822a16d463744ad89e60f0c30884ad0ba6033c06b8bb69a6b07ec5484d33875a0ecc2e94d3180ba08ca65cccb90e3a005a5f5c61117d5324e64984ae9a5f07ec0f8801a97d70f0c3288beb1a090ebe1d783b30bd534b629d87289a571964694c68117e508de0f48655046d2dae4db88b503722dac3a04a4983ea2922071c16d0ab2038c485825304f9349e01a806096932d2447b4d259222349447b49df93be296268bc0d71a2d34960548b489a37159c68d4d2395d62c4e589811c93ef11bc4fb4d21847a0c9268fc2c306551cc6398800487cf10ac1f380470156105a68ec66f04d1346e33487369a33246c4a7409d813a047a68bc053024134561e384b09a27170c2f04d118cde1cda319c7ad0c651c2e38585750e852e7631085e70bc20f645ce427587aa09d45324d0f87aa2b1413ac27509893196575880f07dd30f62488c3c88bf14cc274445d88be11743a24c1798ca257a274c57709d23242455cc170e85018e03183530d9a1b14248849307720cac4558255001d33d61958cf50661343622786749a1717244f54d098c42294a4f5c2cf13d50e6e046839a9a0f18642e086e117c2340e4d98663153134061ec85e696cb1a045b24cfd96860ffc3a04cf5832e05224f1c70d0372278c3a14cb985a205046708016996311643504b1d84222c72656c211037132765fe82f0946f07c451b4c8d883e00ec20e4c2783d6309a63fc2e318e307d4100801a98cf186c2e08a2c98cb0c4448b40418082010c1774c61806a0f9246ac6e10c32235220cc41907dd310e3808bad16852f862ff85f903a22f8261fc2c313d530de37d895e910320e4356888091ab17045f185ff001a074446a4c2b8cf6081c2fe4c278796175a609c141181e1b140644c0b81160e6a582cb0505c5104620883f698030c044af4bcf89ca25f25b2c9b9116a17b43568b64851f0a3c2674b8d8b86190a5bbc9c1117d25de2aa8976968308f40ef4185830a133a24dc52d09352cde2da860917c92ca62bb84ce964b15d45c640b5891602d42684831877220c2582c1f5040220aa570c5c112b5116e2bb8c42888b116c22244b38aaa15842598adb0d9e10cc0078019002e0eea56fc61916ed2b6e3888c3e949b304c5a78a4c900f17244034a4181d6290255cc0df01da2e12555c0390bc52a9633285e495271c6c6074a7f87c207fc2f24a1d943a23da52fccd30989293e336866500d1201e10d85fe8f13201c3c4498b92c61b5c499493993161b5c36a8938949b1c4c1ed4a4792ae1b544b146f5891e1bd251ec66700d128d607a8b40943b15642b380688db3261c36c89989433155c0344a15988e1312507c3db13df1c5c44c44098986102426349ed86ae0cb24e2c4970d9d080e007820287b70f841ed89ad8866266e00b80190769264e2e286ce93230f6c33685e69157158c455498d87ae132243dc967080501362a0887a8093012402684dc9313061408f498593261d6467e49838b1e26b24bdc1d1043925de2b0826892e7255c36c895c92a70ef427a8ab892831b6c36c8938927b1b2425b85e4927731fc26b49218b52145c2c046f586d6159439b889d098219bc1f241b7891e1bd2071c1b701c502a60db80a8921706dc4c14167836e059a094c1b70251018e0db8062920b06dc5264903836e29fa007c1b7001d005e0db8016913f06dc44f4901836e2aaa00cc1b7003123fe0db8a1891df06dc51a48e7836e2872048c1b70121237e49986db12b9230e49986dd12ad229633688a4915703a41ee84c8914b07fc1ef85e691430ef4264489d898200e426148978aaa15840344881935e174a43dc2171791187e30f86191205218e29486ce90ab2c944b046f589f22682355c7110e2601a22edc6a70bb51a3601a8a9b00c1195e1d580048c4f184c2ea45db8caa184c59040a7814e011a2ccc999130e25c453b89968b2b25f447b8565133914362bb8c3686ab0d5439b446390220fb220dc03b07c910663bc8812881f19245b7439d88de182c2a0870118c10e460b1827c871f14245fb41b7836e25da1c6c6570a9e1cb21bfc9b105e90bee32c8726859332b4196429f8422283a0abc15702a216920dbc1b712410a3e3578b6484eb07d410084930771087e1e186510952085e52b872483af075c10e421583fa2a420f7c21105dd06e615c88aa836f0c344a94125857a03dc17a40f38fe61f9a071c5670ab20062057c61d163102a60718215037223ec07181b9122e02bc071812501e60a3c225800d06a6004c44b8251042e04a40318cb10c8a0b3c10a81b9081e17241c881f104ee077c23e8a910542081c05483110196255449988dd0c26119c4a7861d043e118c20d88e712ae25641f48485157e309c4d241258832038a079c0e303720d4c009800d112e094410b812912b5038e1a98013001a225c12882170252) (q (ReplayFast.packedGroup 6 0x640078017076a0ee4260443b8cc209bc21f85d8851f1b5441f88b5051d08ae341820f0be1016e02d8105855608ca024c75d0ea6012430c86230c42041421d40498ea629e44ac88fb0eba10ec37281050b82012411583f503c2340a53cca790d92170c4bb8cf694f30f54529823b0cc6097c4bb84c8887710ec47d8d0700920fd24acc30f122d10ee4a78c1712c625644ae83f7151a31d44ab422b929e305c46e805d12b2185c4b186e5020a1704024895707ea10ec2ff87d7045504164ac8963129e25741fb8a8d020a255a466c373115511063868bb4809325644a78c1711ba13d44b184fb091e1b8c466805d08820b9436b8d1d18ea250c1f48a79103e20643c2885d1aea316447a80490ecd316654181ab0196316454a4d75982e110417282210b820c5c6ba87668cdb19b433282688f7f16d410887be9b13153439288b101aa27042584d71946234c268ec3730b2e0b9408883fb18ea13ec24783e91ae1016602c81ad023d1e762bc812d09a627743ce46678cce34721bfc2b916da0dfa57ec0d715f934c63078d308f7f1efc3f782f48e771cec4e74d8790ba279a6adcd5b1aed361647a8339000128be1628a2e9b07000447a4d81817e0cb2421c3bd17b107362a086d70e0215dc242850d01fa210c417837b06f206b442488410f221fbc4d58bc901ae07321a7c34f11e9354618788fa98e72b0c4994b378e3a3542554c30112651ede0f08a911ad51936554872487fb0aac15289f88307196419d872c82771c0c3268724800306ac278854d01aa25444a58b1b10b616a44e183fd107a20dc3de88ad166e05744e88c730e5a1ca40c1809908721c0c414878d0f6e04ec000865900ed0ff606a84f10a9a12c458d8b0d19460ff44af482d901620b21fec1ab09e2216c4e185710a9a1e9c06a83fd01ea046a1fec9570dc6120c27885a909b6140c4a783fd02412c6e4d589bd163535fe38e86ce9afb1bac24786cf058a352a6bdc57709a52d061ad80eb02ed1fde15c87f70fde0bc418f820716810dde1bb832103061d0a6a7c67d1a9d35e647387b29aef035460e4d7591ba258c4ac898b12662334370848f18ea13ec61f83e907e625244a783731ae135ce12d832a9ae322ac40a8b3086eb0dd418f82870e81097e16f891684bb1b0c2e1825f04ba0a541964ce3952e1b8437286e312ba24cc4ab80fd0a312b9e21484310ce92b8627d8c408c3f0aa46714519937226dc340860d04222722141c73f0e8a0a0c1ff443b89d615dc36a84cb10ca21244a783f509d211bc5468c4912ba069c0d6843b099e03f4220c9330602245a21dc6e1118221cc40f88cb12961abc35985190e7e19ec5a1843b08822b8420385d300ba256c30f8ae695c318143088ae10bf135be488875f121d35b64ad8961121e250c32f89a694e3197c5384d6b92b6243c0f488fa9ad308040fa83b8831b05dc0c6814a98732584487833712852ede53281f504020eda4c4c7190a6105f60be8988820f0b0c1a681fd042a30e408380df1572276c5db4c39858630e410a4d138cca344a51ec707129104264f48109031e05ba337c66f1479359e3288cc2956f2adc624479b8af204b43cd453f88a619da15fc53f0a6a129c15f4d6582ce17926b1c483156d02960ba80a502e1358662a85d49abf12542c784da9abb1c9435686269ab71e9c4d58ca381aa328a221c15d08861caa68ac53f1a29355624a858f1aa931de36e8c76980b29d46028242968b2d142014a0d83fa283267cc63f052e164a662c43319f1076e0ed80151989356624384aa99f3005c67c4ce38c2607a41174b378a86056a0e6cc6d17f207343d046098c122cdc0f48ce310e5355e52789109a5b039c10082e299c3077436741cd8d4e073417a4c738e0a34b215fc36b0bad090615f824114b518ee38e863a97672ecc1b585d718e6174a665c71d19c1304e06d8c1298c3332c03f8c609a4f11446934c31986217826a1c92b07e624925d9c53b1765279e27589e69a1b1c541a887369a03037c6384c6f949231c4680801a8a1b03f427585770a1930e62e28ab897ef14243108046935b227426083d11359011e1ea841d082e02ac023802f005a2fda5fec6c90b92352a4f5c7010f5d181e3038c6e93bf2ff4453450d8a1a2ab44ef8c388c7718ec19846f58d8a1c443898d4286af1bec2614049891e012438a85650dea0d5c6a48737188227ac2e58d0c9aab13844f48530820f0b0c0834d5381da037c00d48998e3a2262580c53b090e2c02165c0cb1069041e1a789cc820b1b94247804913ea275c08381050a3e14a4620889d076a0b2c4c94d518e3e0f6a6a7c5bb0bd531de07e8c7696d71b5c5b54c77936e20fc63b4d499a92130a6a6c0e902ed22ae45a89b70e1a22ac2df4c7798ee2ab26a5c89d195d3526260889d01ba0ed2615c0fd136e2ff461582ee86ab1c541aa4d4780760ed26a2c6c50e3a1c7c6a1c3db0981350606588a099b316d466c8a749a7f0d9c69782e29217242c39b4d3d8ac6155c6304d398dca34e2690c36d0cf62d4232ec65d0ba533f60958d208c8319040ee85cc97fb1b5c4db88b517fa2ab224dc24d03bd031e063849a99f3003c00c8b8499cf0b8c55588d2895b1944279821f0a9612b264ec8b5136e1a141068c9c94b31bac2e089c518e1060645a89b70306060452c82f29973051c6384c93878e) (ReplayFast.packedGroup 6 0x6454d87d3131e05ca15ac76f04a60a3413e807b0569102e35d86c5085214a4030840b0826135a66fc52f0295319e47d80db01ce20ac05481f106ca038407187370e221c4c3988b9712061f4c4c7cb53015a263a5d3c30f12bd263e126809081cb186c2828bb707aa231c13a841d082e07e410080e519bd25d630d85c114a525461f98c66923f254448f830d12e90a0e5d3828291571b5c45547bf8c3a263a3cec6db0f7d06960d2879c99b31b6c66c4c9d8ca235724e9c70713a50dd6386837486ef1c341bb4c39987235b2587c60f161d27fe36b8c9c8a1b1b7428641818dae0602493c6d31b3d08ae306822a80b7185c02d46d58daa35ea02cc4f500b1110636b84408ecf1b5c4ff45978b2e1d9a3b2c5970ec9144e2cb8512838b165c0e2456d8b2e15b22b5c5970ad515a62cb85688ed3165c3b441c38b2e070a232c59708c916462cb85908b6316c449341c18382249a0d9c1b3124d06d60da89268b0f161c49345538aa6249a2a8c551124d13de27b89268a03140449344fd89fa249a2d7c5af124d11ee23d89268b1b163449345ad8b5a249a2c4c589124d162e2c589268b5716ac493455b8ab6249a2afc55f124d11de23b89268abb157449341bd837a249a3b1c763124d1d6e3ad892689ff13fc49345078a0e249a0dfc1bf124d1d5e3ab89268ec31d8449345058a0a249a6d7c66314a536b63348a989b571bac1f985fe986713ac619450f8a1e249a619c0fd09a502862d485a5014230ca3f2c0fd0fc935262fc89b30c6a28ca031c0a900c6352269acb6b12651fde1b987f696d70dcc5b54bb581da34d24ccc86d1455263e37183f316aa005432044af878612bc3598bb492db1bac1f98c4691df05044cc40a5814a23bc0b84927924e25b44c74da9974208cc02b8776905b10dc1e6882d08e9369e33d86029b4b081c2ff4da394ba26126d0c5c50775367e380860d0cb20aa43408b50842f153410b8ca29b3b1b842e489db1af912d62498d6909692ede5db80df04e92d1e0f48b46984b30945474d9b89f21bc26ccc8e70659365e23889669b2b0f4c31085de9b2703e408e40ef806e03ba60dca9518362cc26bec01504a202a467a467384c619ca6bcc48f0dd61b3a603c39f0f6500260048c069ad300246b44d4b801235e2495c00912552036004880c919b00244664d478012351a083c009020d35260048d48915700244554bfd80122ff2687c0091a95018e004806284eb002413a4b9d80122e72685c0091a1d20c600488309573002455c4caf801232ba5c2c0091709211e00488469203002448043b580120ed21ddc009077510b6004842c94470024511442f801210ba1dcc009077118060048600884f0024213489b8012226a47fc00911fd0f8e00483e291df002447748e78012239a048c00901210cd64438670825b0cd40964cf98b8218642f14b798af62de42d24c8b8a121312633c4f909ad24ee27d86408c9b04ac1b68cb28c8324ec26e40118a8218441e1865100221abc359864c8bd317a43204c2b8bd233e2495cd7d12552ede5db892a96d72dac4954bfd97fa24aa5f1cc2b1255296652c892a84eb09d44954be19a1624aa208c5e9082112ce259892a97bb2f844954ba598ce24aa56fcadf1255235646a892a95b72b6c49549738bd225ca36cc5e90db1237e2f488de8ddb1bb4495404b8bd2012a057c0af1255200e401892a8147028c4954a4b949624aa4cac5e913292c6658c892a936726cc4954a33946624aa5abcc8b12552ce659c892a96ab2f8c4954ad597ba24aa54ccb57125529de5d2892a94cb2a644954a2b96aa24aa32dc65b1255233e467892a91b32b5449548c794ca24aa0e3c1c71255220653b892a8de328ac4954219843224aa2fbc5f71255086e10d892a87e70fcc495468b8d1624aa344c689125517262e4892a8c33186449545f58bea24aa373c6e712551bae375892a8dc31b84495461d8c3a24aa30dc61b1255164e2f485928c07180c49545fd8bfa24aa2fdc5fb125517fe2ff892a8bf317e449546938bd21a4a2e6c5e90b99171e2e3892a8b83170449543f98bd20fe21fbc5e907ed18a62f48628802717a43784011878613bc2a0821f110212a2004c0130012004441588d9061a231a6c8c53b1ab1054e0a9811e9b1f16cc3134b0f80ba2c3a552c1fd0b862a9204ec1ad01390bee38382fa9a8335042034d8d873e0cb26c5c47305561a8a6aec8b110e2357264bc1ad034e2d0a514c5411451316e2a08651192d0a0e5a182830d392c063828b0092bb196462d492b92ba24aa454cacf11522a524cccd3d02e125764cc895c9b0f0db41794945858e25124ccc30d133135d638285370e49298632c8a609acb0aa44124c9d86f23272017c02f016127fe38689fe85f70cdc17d4b2981fa2ca262ec1a918b9353607d81a30235347643585da9a0f150c55347318e461cc2681c8371b0d301e24884bb180d33de4368bb493a70c844e9872698eb01f46a64c59969e0f84533800e871f18841c74c1782ce2e6a603c6c9092635941dc4a71937a21ac0f48a70976b194430885d2954719ec34e4a79835a015c2d480a10469266e2958aa292b30a94155832e847f15240c1412d8e1a0c8452d812d025e08fa091c123017a301a406c3d707a2266a3aec92f067223c2330c3cd04961f7c406443f8d92172c4d644338866))) (q (q (ReplayFast.packedGroup 6 0x1cbe18189128dfb05ac0cf86c31b2905ae0b5895e8def247c6d441cd923e073237ac91f12b10ff648f83fc86ff247c1bf412d923e04b215fc91f057d1bbe48f8bb28ccf247c4d444ad923e12b21ffc91f07fd0dae48f836a807f247c01f4647923e1e3a1e0c91f0781188e48f8cce8ba3247c654458d923e26c21d8c91f0761162648f877c8ab3247c3ca4213923e084a297c91f0f31149e48f85d08937247c397447f923e2f1223ec91f15f1119e48f87ca88c3247c5c74425923e27e2205c91f0c8d0f8e48f8424872f247c3ba4391923e20821a1c91f10510cbe48f877a8637247c19742eb923e1e42044c91f01110ad648f8b1684ef247c4114273923e1dda129c91f0ff5093648f8aec8057247c0154239923e28820b5c16b1259080e5bf848517022bea0b5c14b03f2038c483830b0e2a05aa0e2c2ff127d06ce15c837304222cd20cfc7110e26052c3348017001e00644158343061a31c20c9c72312fd042e085895482971c4c38886c3029605b4184895f04d2188c540416d922e0c4c496414b8e4604a450480e30e2a052c186830b120e05ae1d5873082971c544a48a870e261c444af826911f624cc3348bc714c904a609482ff180104a648b83031259038e38987110d860f6c07185e50cd209a41a1830d1941038e388871307b61b140a581290ac2131c071892d02d307d406f842681c704a42b086f50dee038a094c7110e260f6c0a58017003220ac3af86aa81c704a4388871307b61b1436185df0bc6038c39982df098d052e38987110d8a00dc0078561098d04a6388871307b61b0c09485df0bc607e41a141298e221c4c1ed86c30472179433480170032003c41583090685042e3af897c81c71c4c38886c30bbe178c334866b0032080a057c6b505d617ba056c5890b61012e4878ba7123e23ec06d80e7105602a44a181f10392252c07088dd1196032c24e831b015a042c07189610e0e257c1808933009613c42a0804d18a22f6439286a909121f9c3d383bd115a2db453e806d182e21b43c8895b05ee1db2025c36501b6039c41581f101c2237405488fb0636042c24e80e312c202b44af830112861c1c162804b0a5e02bc377812904a60ad413c412981520d9400c890300fe04a2057c8fb0152052c057801908ae112c0b9899b0df616c2057c66d12b602a44a1842b04a6172c31c863503be1b3c0ed848309fe09dc03d815f043202bc04884610b1a16c20afc933057233641b98984829709cc094cb53029605ca025c8fb019612740b6855f04d2094c2e5812904fa09dc0ef895b0c7218d415082070096119c370894f015e076a085c0ad0636036c073882b03e2038446e8365021613c40d088fb0152250c065898f0cce19b44b0895b0e0e1504026801112be1c942418485129e229c45889570a06338c572410b82d223ec06d80e7105602a44a182c503e20d940d981bd0122093413b88ff07c611f435e86c30b92042c2d687508217258c5e38c01126502b618d80db01ce20ac16281f106ca03840858957092a067c0b5815f015a161c29886c308f902b60af816902d61254218842911ba0e4438985310326163c0e28769015a1b8c6708276872313c40d080a91286032c4b087070a82257c371898f17b21c9433883bd116217142f186fd15c9067e48f810b063623ec06d80e7105602a44a181f10392252c07088dd1196032c24e819f09e2038c4b087070a82257c1808933009a1aa42448bd90e4a31441de88ad0fce1e9c4368b6d14fa01b43c8876d05ee0f144ad894f0b8a18842f140e38152038c1cb419f91f6036c073882b015203842a9839712ae161c2a98495086210a406d80e7105607c41b2819f0d8617142e485e90a6219c41c843978e462c8a0cfc95701b6039c41582c51746258c2c38553092a10a4054894306ca0384297895f0a5a0c0427f8173126616c403d8bc712da1182085c429063623ec06d80e7105602a44a182c503e2038446e8365029a032c265848509361714403840b12c21c1c026855308fa14bc296852702e601ec13881df040e257c18089331186042c1cb82b901fa067c17a809108fe2f1c10c452f9286257c1808a970dc22f1c499447d82d206cc0de8091049a11f224dc95f01b6039c41580a91286256c3e989610e0e12142658431085223ec16281f101c223741b2814d01960c04499810b057203f4338879d0ab21b842e4898f0a5a05cc03d83970a4e067c04882190935149e2938862872f250c49982b9090a0db41cb8aad0e721f9c23f89ab179114b6296852f0d9d263e0b4827f131e09f23e9c0db01ce20ac054894301c223744af8301164e31cc08b431b91f6036c073882b058a07c407088dd06ca1274322831b12ae12143e984290ab2102c4ad865114862582205c82b093a102c5cd4559819615640b685530a4614844b0827d179207744af883319c61b3a3e9c64501b6039c41582c503e20d9424e86ef18ce2584328895b17362c2c66f82b5089a0062377c5c50b9217a42e587d300310c6e32280db01ce20ac0f880e118ce2584328895b17360c6c226840b80c22e744af431b83e22e6c2e282c50816337c214849500c21b3c5ce86ef0635337e2e280a9058a07c41b28b0b16a60ad40a58d5c96170d94585440b83e22e6c52482c506ca102c66f8b0b9616240a66fc5c501522d4c66f82b51abb) (ReplayFast.packedGroup 6 0x20fc4ee87ef10b222ec6268be911e219ec051820703ae074417a8b1f056e213419540c5862a236c1818913123a2f2c062831311f2184c48c88c50ca2040c3b14283819e199a081c70101fa1b5c286857709d60de41bd8b87088a134c420884513ba26f43e488bb0e4a35d42a28282818b173c39c86e106260c544928d4312061d7c5048763074a0eac1cf8651018a1b2424789b307ce107a062c7390dc2244c32087bf0de2311c26b80c502061b0c365857108ca0cb428f891502e21d7451c436186c22432267c33712190f3e24781d482d70eb40b583ce86d30da42d444138aea30ea1b4c5170b4d0d8e2548489090e199a0eac4f71199064e3678ca50bfd063638687f6824f1b143888713101a131a085c509135900d60858565006a049c0c6875f129e012448b895b01d60da418783110602290426184c9182a284c51d88a30ea623ec46e893312ae1afc24983d7139a20344f2896301fa2e1431a8b270df207442fd84eb1301049e0858565006a257c496897106c61d5417f80eb024e0c243b0899f127e2b244c38577061623ac27580fd03262f544e6820503aa074c0e884cf0812130c263841307a21aac4f286cf0cea004c31a85fc899f1b5c1b184830d8a133c4ee839f11761d9c1958948832715942c483ab1681063628489e0806b00d44be8193006b00d41b18369122d00d601a875f031a1776185892c831b00d4611890d0ed20632093c0e313ca15945a78d1b01d62a040938cfb07b617740a189cd058a20c23b4c0e313ca346c2b2892d194203ac540849114ce2f5452689cc832313d4475418d831a0644237892d163623ac4cb82a903d21cce32a8a5512350636184892c824f159462c8b4f14ce131c3998019077100ee38a80e3128d00d648b856501d600d461b84c8806b03ac2b283fb174e00ec4e68c15058a0b1c41886fb006a2e240938176807700ec0c689e5089e17741f2418d807615943628715172e038c389876908a226d40c64c6b8e1a2daa611c7611845319e23886a298472c9c4af4c1996c2199a600c71d059e35ca5f6c1a706f6062a553c549154d0ba64db883f05d20bd25e4cbff04a516461eb80ed0989066629581990b212f1624784f709851dde2828776831703ec0c0857b03151dee0cc877a8837131c443841b05c52ece2e282cf0d9d2e8e2e086770bc92e3e4f4889a8e0735a4171465d8e061c1413b40278cba1bba010c021004e08c2597c5710b61152e39f874106f6120221ec54b08792a1e54384c89223171c6bf477d8986228c26484930efa0caa486c911165e2432487c509071e0b6c685490d922224346b7890f061a165a26fc60d09bd2dfe2e085f913662f7431a8a6496a701b45f78a00930308444c04b358c3228ca487c9110ec6243a597c759121d2c8e24284e50aee2ce2012c33713d6229c45988ad0fc621b4012412d80de01ac15c812c96370c244834b1786c23342120c42f085a109c2b68432825b09040964af98d7a2be2585c57713c52be65558ce495df153458d4aed901a0fda566c49307712a1e24983d707711626075849d001a00cc01a884b0b111cee4cd8170891726dc10485b90e760bc207fc48b01fe133a479c8f3069f0d141a748f391e6250a285c50b13412a060768c58948703046c049f993f21692510c5c10bc10ba635b82e9099d27ee1a88c1893f3027c2d149c581be03b4213409b8236026c08e42f38e022b743a082f30cfe061c1cb8b2e93630e5c42949a997de31224ccc2c71389263e5fc8d3705e203dc104876c81b303641e58d3b184d25a609d8b750e4a1ab42e98c27078e199a4acc1eb12d1254630c85c10bf524ae0c4803e820b015c082491f976208d411882a50556082411c8c6b0b19189636682c70c810e0e312823a8593050460782c9066203241c1863f16320432481c00b001a190447fc6c916a9223e38c8aef1aa9218e29b8424905b13fc26b48298f9226bc2ec882d0d450146155805104691d36473832a8b130d6c3a682e286ef16cc3014099866e269a012c8b50fe20cdc380865503d20aa43098ab117da33ac2ed8bbd16ea10ec2ec8bf30d6a1acc04c8b71004a0ddc5a18589025a208c29e873d0a39208e09781310ccd20860fe8a768d1b170453b868d0bc9201e58e89fb0cfa0ff23fdc3f30c551f4e21484310ce11f2e37583f315dd1e763ce895483530e441bd846107fa06a402b8acd046507060da81c101211e76186897c8f331f444cc4795842201745878d31144e079c15182a704711e462e08b6a8f1f143c27f83f4814b1c7c0a280a48efb074c6a3477b8a5611923bbc4910aa226823bac12f019a056a318c91b0c622cc2160c2c11a721b3a0c7c08b031e11523b4ccfb111e05d2399c0e3169e346c00b470f87aa36bc53380168dfb0b0c38a835d1b1906ce375848f12a105b61e6816b901609da0a5cbfd1255007e00f843900ed026e04d847c81c7052c07181f902d9038e0b5873301c6067e18688fa81c7052c39981f50dfa07f40b5819f03c2038c38786c30eea1da4188894f15a6185c46e805d09e606cc30c8adf0bbe0fa41de84031846207a0d9c16b150e052c39981f50dfa1da44a7861703fa2b4c38a8ac103c206cc554477581c61c8c4bf816a8ed31d7c0b546fd82d6067c0a587130e221b0c31086fd0bbe005c6a347338e462822398c31511b5)) (q (ReplayFast.packedGroup 6 0x7de18081f6884f0c4446e80eb0da22f6c41586fb0b2213144a9894e83ef24cc18888dd12c2194438385330e4a22bc3e488b30f7a1e1445389b90c26252c46588f50ada0ce40d58d67086a11344a785091916032c06f8c1d02b62f4c4ab8131100e0fcc320419b861a14cc0f081f703f607c40fe831106020b6c16f82d30de61bec0cd8acd098a0ef41da8d3d1582258447d895b0c26341432887071449066e2138493098a32fc226856d0862148c29286cf128a16cc2e687cb021a066c57a8ac111ea258447d895b0672184c3288cc08b130c4446e4427884e10b42b64511884e10b42b443e7867620ea0c2c57903090e9602c892c862715145d542ad85720dcc52d4123824616c2105cc8313f20baa062c5bd0416323a054cb6b114d016648b8763122e1cc448b85890ed224c4054870d00b2248c01084f508de0fec48c88c500ba185c5048541002224a406283e915be1b4c3408a07074a101c1df83c5055a216c4458a01189e314c18942ad8a8211bc27a86d30d02281c2ba857b135626f405b87250c920ff4333820b05590e962a0870d102a205c40c88b5137a21745b88bad0e4a280418940c58a8213d45988c1b102e20640d389bd10ba22345d687251922192434a857507fa30ba054ca0900b2248c3b48931165a244c28889250dc600841f388f90c2e13d42378919118a1504008892901520ab410886190cb61fac42f8839018a280457e82b48153016449185410ed224c459689130a2200841f388f90c2e02a427a8919118a0aa415582a5074a031407d86f504e61ff4408833d15ee229c4568819106e2cc457e83f10d021aaa1d2c5410e021f9c3f689bd10c22eb43928c910627192403842ad8a821c0430b805d09ea08cc3e787d50fa226f4430888d175a1c9434a8c2e815301644918021122e29cc2c44059922e1cbc02c89250ed224c407e8ac30152252202cc91709f6123c1568623122a1cbc3b489310e1a132c01083fb122e1b5c2df8373119a1fa43d28815117601644ca8b7316e2259c33a42ad891e13ec371876900420fec07a84db13ea15c43bd83e907ee1b8c3b4893100420fec48b8a09055a1c041d2839f06260c0c47c891316621b5c40a88cd116a252439f83290cf6075c4a84623922e1cbc054c7691262008448c88c514121c043118815103e206445a8bed0f0a217402c80a9124a14345f484e906f219fc2a288628153008427a8a0908de188c40c885d154e23c4446881f0f0a13ec156848f122e0d24504802108de13d41d5831311f2017430b811d14c2032c48684c5015223bc1f088048c47008448b8675122e0fa43118588913717046a446238ed224c4010846f09ea044436b82e507f62464462822100ba185c20383bd10ea249466a850d0aee118c1bd89290ca20f045c3862290eb1b8c27d848f1429118e370861916fd0316172802107f61da449889171232231424e846314120044494831311f203143d287ab0a321f0459988d4909b06ac06a8d0717de046a3fbc5410e491f0e36b837b08c2163463440c580ba13cc36b8059023a2ec406b80cf0b1a0bbc06282f48a231da44988917123223140e6875f125d00865048021123a140c49285091246144446d850f0ed224c448b8919118a0734397428381ae0a0a10fc3c30e02194410f87250d6633dc45647a18a8222bc42f8bad0e4a168c32489b10b01144648e851100411da63ac89168ebb06ac6408aa68d57084436d89b7137227644e485bd047119d659885888b3b017430884f31622365c203459b868e243228bc2ed020a256411c43e78626245a156c4631252008450486510c220f9c46d8919118a004449189170eb224c438082ad0782151429b8b2d12261b5c28b8589862623e228bc533004211bc48c88c500ba145c2c48c9717e9162602e84f508de3124432885d0f0a20646a08c9e8a2f14cc01084f507f615c42bb89250b36123c4eb889b18820fa407a83bd1689118e3b1891687cf0c5448b42ad80420fec6278cd511121b8c24782ac8043008448b41d18f1a0d0a08cc875163903165fc846080c715fc273820318da0baa010c0c500c624a448e862103a21a0418988f90c1a0c0c48982110db60c5446d88c514121d8c1d286f3073e2f1c380894907ce1f3408280210fd61fa43e188bb09be331c5f4899507da15ec1bc881104e500861f387a5118a246415b890d0e021a0430682110db6041423188791176331c5f489950ae215ec492837908c2145c26d80f505ea2fe401f8021023a167408c45178d9a1b1424a849706562c1c5c28255114a003a231c6810c1a084436d84df1392322407d80fd06f2118c13943e78c1a084436d89b90a32278c58584df01ea15c459f8924856f1a0430682110db6196415489270d3a0de41bd8889112626dc3eb81250ded018e504831311f20314181891317f6243432885b50c1a084436d82b712460f9c43585d3077a145c4a487590ec60e7c4988c290a66152403188f08a2f26f438382b90f42120c4e384c087cf21dc14f81d0856f0c4c47c80c50606244c10882b70a821d8a15bcc2903a1031606281d18eb224c2081c541135621ac4de80b71aea25a2062c6e117962824189831511b60c0c489891d1232231439c86d70e02031449485c116fe1d8c1d2839f07d2350c5618577039a13ac07e89491246134c1ea823b1092) (ReplayFast.packedGroup 6 0xa601480f38c26265a039c3471a5e2a446978a3704fe00c400d406b8616257a031c70105720dcc19b85bf01e60c82021c0cb01d6109c4be4029814e267c4af8227044a088c3028211040e010c17285cf0b8200a4214843100c61c8c30b859912e2132c09682630cb219dc529897d00d624b447b8a4906b631bc5a4830b00160b1c24c81430192063c086406b84c6257c4b5854d00d624b40398948825b267c380895f121a24b441081fd025a191446388f7089a25f2096c35f0b8218140fe85e3118e0c2c1de83d912fa23ac5ea848501fa139c1658a9c81ff0d1465c4073868a32e4510406b866e0dcc39688a711661fc43f1812d04dd018e2e7899d0052029c4cf895f044e084410386170b3225c4031897d00e60f6407f8577179e24b41ae8ba506162f5403588eb05c603f441780cb162503fe4ce876112bd01ce10880a70052081c2e786170b3226744af8761133a18142e085df0cd6178c496806b933a267c4af835d061631c4475814715862522031c61712e2267421885c10c0a124444b823b07aa134c2634029842200a40318617133a25c4650897480c7018c053899f0052173c10882070c2e16644b8892d12ea293c1ea85c10c0a08ec391849d12be0b940fa820118e22b346a98bd504ea131c4438a0b0a7e15b4475863906b62b0c039402980c6173c053899f0dae25ac1088209040e010c4be806b0a82185c2cc8577196e12145e7883713ba12ac254845b01fe00a420c406b933a3284302821101c6173c03180a7133e257c10386170b3225c46d6892d06ba0c2c637873711d615ac2868ac306da303c4a44063814e089c112822304220824106840912fa185c4968605040e173c2cc8971081a01a4316899f00d625c4410890d0c0a31bc0598a33077a081c2e7859912be25ac18588eb00c6025e3b0899c80c7139c07e84850dae010c3808659106a31b406b880f0ee21de41f787db0b0a2bac35c88491082277415c82e70f0a1f8c4d588bb04962b7408f826d012e018a035c62d0b82267c4af86d712d6181410382e50c8a328452786350c72267448685fb0bfa1b0435f83e900d623dc1ad830b11d603f42738d2315d6032c42482e30fde31c42df807385922522035c701090a1b5c021833b0a9a060c3f088a700e601ac41f88b515f613541768742881b17044cf895f07a636b44ce8701125a28cc2f1864508ae114c638840d11ee113610b842d861623aa206c1bf06b62efa204c2110c2e25c4072892c83e708045ea41019042243205ac1f31219029e20684090eb210b410886050dce081c2e085fb0d1219ec2ff83e9044e0894104820d00860b94110894b0c2e253c44088c312ae1134134843507a62a6432284530896115c02c858901fa029c27185090f1e25542a081011a4602d4636847305d5029e67c82010b120c445db84210eae0b7c16d8955014e05dc6ad88f4889b10a402c872307d2162407e844d077a0f544aa84e7090a1d5c575854118c62102226ccf9166a07f433b442d8eb21d4c4b043b781aa348a007c019001e005c1db440992be10242ee88ea816b121434f8889111620fc4d589bd18a212a439280b500521dc432e41018a82121436e81010af22bac2668849108220fc34c87ef137a216439285a50d622eea204c95f0eb6081c20685cf0422185c2cc80fd0dba25c430286e70b8217ec34485ff07d2089c275842d134a2bac24186af12fa25d411d8645089a1e9c4de84cf0812134e680892c899f14cc44b87251339113608f811d0356032c47b8409110e2862216c207081a173c10886170b3213ac4af842d05ce03f44b8896b0c0a1b9c2e085fb0cf61ce41138225041208340218849108221143c28c85137a1f2408f811d18f20bac2ac8c6d12fa1d544ba823b133a191434f892d0b4207f4267872c885b081c20685cf0422185c2cc80fd0dba25c44b586050dce17042fd867b0bfe0fa4113822504120834021875b0eaa13ac4ce8c770f4a22244538bb1023e047463c82eb18da25f44ba86450d3e16842cf84d310921fbc6258aac884f139c691440d8c2610320c9c193121910364cb875912b50fae3718956871f03f4595428f8422184c4ac81050ca22dd411c82a50d061a7208cc6130231090e5188c2e83ef07a430a82a908de1cca04ec50d06f20dec07e85770d021394417828f13ba1e9442c88bb170602741ff8be883370aa4695419383360c342cb86df03ee2b040c98d5083ef0b0c1a68a91176a1c6c55c82510c0235f20c9c30d0b2e0c4446e8961033614cc0c9895b03ee090c28f855711ea0ce40d583eb0c8a330c4a785090b220e3c31080df0476171421643eb86222374532840d129e0fdc60d89d707d6255a121c30d03ee19b4532840d0602090a206c38f01be2e72121c9330dbe0c4446e894f07ee335c4ab84fb0c4a283c43a41f7892219b449e4193861a2584383831111ba232c0cd85330ca21c9445988b10f0a21840c986cd0906123c24884b9192a0b8c4ab830111ea15b419984eb1266230c0d5843517fe0ae460e8895134603341b54193861a258432887070a661c94456881911661e1445389b90c26165c36f831111ba066c21388f50672359c4a781f70a12164429183010486330464585b30b6a276c30e8193058a0b1c2068a22848724cc46e80cb01be30742168957058a236444783e90485))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c45388ad16d621b46c743db8ec6258c18e8301126623ec5e386e105720dcc4c58b2712c2162418886f90df60f6c1998cbd05c61a6c10d85ef0d961b345aa895510560fa4096807d12ae042426d85ab0b5a1cea1edc6fb0df21b84593876312c2258c3808301126616241f2895b0ca21ebc51c88a707b615c45b580f501fa1b2426d895687cb1b844b187010b8229945b58645114e1c9a1edc763114e26dc4b185bf1265099e4b183cf1265057e10d87630d921b342488493091e0f940af85330ab612dc662809512b619441338acd03f61b44171830112920ccc18786f90e0e1cb445389b712c624cc47d8cad16d5099e366869b07b60c04199826712910f96247849309221b3410d8763157212ec0f8840d12b60f6c4a48cbd0ca20c0413343db869a094467a4267927207c43b1870707b61c9a0afc48f0926124436686c90a0e1d8c264826705c615ac180833312920c3c37c89390e0e057c1eb895b0f5e0f6e45986cd0d92258c0c6893287af059c2f0415f8e0e123c24186c9159a0f5c1f083f512b62d540af88fa84cf07c46a3421b8a0e0d9410d855d01d6188c36684930992351c171421b8aba03ac28384c281531bfc3b188f512aa141c133812312b6194405485330aa2156c3928269114e1c744a486ff0d860c0437c8d348153256c37f86c50d8e1b0c2618d0f0982227416f80a907b610ac21c871d07ca086c4a4861d12660ce45b588a713d502a637f86c308521c7c1f289490c3a0ce418089eb015224ca1edc6c50982343c2198721089e11441a6825104f9048e283830f11f6162437f86c50d86039430c81fd19f2253c1808679077a2cdc1ed805d0c2e24cc5bf89490a52148c5098b6b07d20fd440a840109b611a409142678a0e1d8c2c486c5061e23ec13386390e7e09a433887770a520fdc4a789d712ae335c554473f889e114c26042678d021b14133895b0ca20c044998211023230a415085331a1e2f1c22f894884cf07f454f426384ce2432039c073121903fe13180fe8e7b098c573403584c600d2399c26317451cc658b890c8593098c164472f9a222432384ca7f12191bd6630890c8dc7326448646d1976a243235ccd9d12191ad66be890c80130024486453f84c614fa355c263136919b6336890c84bb098c12e445584c6115234fc90b121910e621c890c8d3728bc486469584c630e2343c2631ad519be337890c8cf3344c4864107820e243233bca0d121919d6665890c8cd734fc48646659a5e24321aac3551219196e4c8890c842b0854486462d953a24320b3c1671219188e368890c82cb05944864615960e24320a3c263028d18063dd890c8bdf2f6c48645eb945a24322eecb69121917361318ad28b77227c48645a7920224322cfcb0312191616448890c8af3098c571456b952224322acc687121914be50f890c80f701ec486407980f22432138c27112190abe157890c810b098c042425584aa243228fc2630ced1356332890c80fb01f4486425184a22432102c2630409020e131808284fb09f4486427b84f6243203fc07f121909e613c890c84ff09fc48644d38cd624321a6c34d121907c60f8890c83f707ec48641ff83fe2432159c2b312190d7e1af890c86a70d4c486436586ca24321acc359121902be53a81ef01ea2cfc057437d8586272a153c9ab10d612ac3598b2085471c5419541e380ae2e520c4c211024a079c0f1876d101e062415882ef0bde03f41f6418983c6084409281e70eda0a2c0c482f501f608e415386f683130a2c400880f0d6a0ae42f783ed105e1cf40c4837c82fb084402e8b0f0f2a34c451381e703de0a9c151877102fa09ca267cc790b1a13363e182ee8933033c56b445f946e2432226cbc10e5510e62e5876e88331fa42df41a588fe0694139424f849e2432209c709175d099e63a80eb0da22f6c4184265866e1c1c15c821114ea1f9c3f587f3137a1e0418f872b04ce0994117440d982e2432204c9210b4d0ff620983fc87ff0b146744367858630fc2f48330868f26dc45a81b90e82081c6d34317861a23aa18ac86108bd0bb61b3890c85cf0aa461642018c8a19642f281fd83fa24320e8c2010c3629ea0adc50513410256552890c803f06ac3d6878310c204840ae815b0b4a16a404a801f0872146c0e842cb8d761b0435e86e11af2261a142c33b14e1083e35182850d350616306868108de11cc236883f137222d4209827513c61d1439f820f0d5a1abc38483ff0bd60e440c28c1084eb1834340846f08e611b42bb857b0a5e16ec03886790455089e30187fb0bf5089632483fd1961088e07e8c6d18c900a6636880e804300a40108143861a0162053c0fd09ce0472010c1430222084401486e1014e089c10382e50442184c30b895b12a2118c1f489630dae253c440895701fa08344aa848509ce348c01084d10196035442488f50f0a1fbc08f85bf0342250c47982c3042a2c14696801502822b8c22a8329011a302a106c509176e0c5a0a1c029028608320c7c61312b5050e01481430422088418a86130c2e23a44708bf70a122edc02c4143831e084401480a7040e0884309861704461d8c0a1831511d1050e37089510cf60c54172846307d2238c47088cf11ca050c3af88ec844700a4106c58900b1063e01480a719b5050e24287010aee13943e2412d890a03f455684e71575) (q (ReplayFast.packedGroup 6 0xaac23981ad020a1a842d487cd0942122a1a6c4f10eda199c3858b25035a118215fcb630bb22a2c2eb8653057e16e41b1428f8796035c545426390f20a7c4ee87d10f52184c0f0895509e2252c48f804f00ba253c30e86fb191a0fa41f9845b12ad08960528589021625540c9869b021207ec415831103fa256c180893303c20c3c47d822504c6255a112c541193a2184500881d13821944059861309e2232c4a581cd090a2bc441789630952035c2b98225078e22b41b5840484c7150447d8c9d10c228044e08011129e194439189330a06125c2cb8225115a21b465386270b661efa112c8cb0c2613c44a5865102061f9c2a08c5b0e4a035406b86b10d4a1c1c47a846712920db45494109814a1624085895503260c3c47d869b09e2232c4a5856b0602252449982b905c61b2c36082c710560074084895b0c2608944b080110a821c1c328894f02061c943f3885b115a280441b886d016e2dd43b8847f155a29d44ab861d07e62d52112c93311f61be408b870d178e2b0c5b58b5512ae20541f483f31662253a084c0a50b12042c4aa81930d360b8c163882b0d821b2c180856b12920c4418788fb0212258437c85ea821309044a7805d0c2e11bc49984f11196252c2a0870717a223d403e810904c60ef45eb84070d52121c2428815102e20643e089b7137a21744468b6d14fa2eb43928a010f42310c1124263929e33e42f28bc707ee335c33689631306255a120c62114f5064e19982ed06ca360c4b0410b814a09041a682ed06b20d944a489610b1223d40d58549021622a44a7410b84820b6c12082ed014a064c120834d12920d64131830112660ae4176896106661c1c08586df121e256c3d788a7136e14242c484c91426321c10d8c15101a255c4618b150871098e16e82418482042c052875303250906186824104ce0ef408586df0d36086c6438301061e1d4c052858912c223ec4998957129e13ac07e846f0c2e01743ae88f5080e207c3c2811f0342098c0bb81fd0525099e425815f098d0906085875306221b7c05280cb01da037c07582d506ce0c34120858912c20b7c47a830f060206ac2a488fb12660d5c4a7838f12b619441cd8c1d12ae123c4b68267051d0e6e2a487a50f4e26dc4de8acf0e4a252435886ff0d72286c30a438f801226821abc35715290d9e07580cb014a138c284830d0b12258447a894f08de0c3c0d58aa711f60d5e5f78c9e82170e3c37d810b05aa3052085c40105da0e3c37986fb0216343c3628ab902bd042e052830d0b121004176838f06ae23d40d585dd12b61bcc37c83011266045c18788fb001a15640f880cb02161c4c24889db0e6e17240ee86450d022f1c08c894905420d9c151852f032e0e6a085c3e50d3e1b0c36286ff0e2a042c4a4894f178e2dac3d28c9e87cb10c4388869e871f0c34200856112ee2e5c379838f0ab20b142e584b90d9d0e3e1f2830d080215541768561172e1bec024895b0de625dc1808933022e0c4418788fb014a1624566882b058e2b6c5e3829f129221fc1b385bb0fde27a43bd836d03de136c1c743e5861a100417686f30df61be405285890aca23d40d58533060224cc08b830f11f603b40fd86d107720b8c4a4894f0d961c345e38b6b07c910ae0d589e717de3072200c30d0b2e02921f2c85915290ee607681fb19350d5e07583b906ad0a3e147848f190e13ec57086cf188e1c5c57643b986ca03ac0af42f38d8a0d3436886b51599057e34d815f05c50a3e38c89da84cf13ec364893b07ee10fc2c78d5f13d2262210dc5091a1e1b343628acd157226320d4ca87098502963ab80a482bf07ec5664123851e0bd208ac651042d041e07e89fc81532f1c4a440a5964e1d8c091894905860d344b189610e0202944aa850704361bcc054815f020e1b3c4ad85b30ca2045439285331a1e13045fe8615077a0db43034115861e23ec3098107069a0b0c1808933114e22b44dc886d053e175435c8ab90f6d0296593876312c2258c380812312920c3c47d88cb129616241a682c306021be437d86f31266045410a856b0f6e1a6c4ad81fb0ca2184c41580b3014a1c9445388ad137221b414f82f70baa2d8c6828a8f16ea1dc42d986b3078e253c13b8bdd03520fcc4ab41a989ce15f459c40a58a66153447a80a50de904561808933131612744b18701061e23ec465894b0b120c4416180cb00960b7c47a8a3f0a9a071c4ad826705e616cc2e0860d0d02276443f887710f21e143eb89ab137a22ec5d68725022a191432481a90bce0ef452842f38d9e178438f866c84cf1b240618aab0771071e2a680cb12661c0447d8651042e1c944ab88a7115a26e441b886d053e12bc4a783f311fe25b2091c76315522c9c3b1896112c61c0417986d7148a071c13389550436037c07682df197a20ac3d782c512b600242e2818d1182285c37081230d9d099e4e8804b11e9071e3b182e5148a0ae44b186d7164e25843808589114e22b44db88b5103216fc5568b6d05e21d045b88a1701ea0fac4ab82070cf6071c4a8894f04ce0c3c4ad895511f60f6e1e1859c85e70c3c3b1830112660ae44b18373164e2584380898b1196252c2c488fb178e1b841ed81e103fa07ec0f8895b1056194430980b30df20f943d78725197a086c4aa8bad0a760bcc4348b6316ea0bdc33342f3936e22d455682f287cb) (ReplayFast.packedGroup 6 0x2bac42487ef03720bd4177894906da0dec1bc8c0f007d02362e081d117aa23ac49f80fd09ce132c1f2808d011e04340df8299052a0a420dfc281127e03f427383e50dae25ac11081bf03ae17f41f48aeb10921fbc0dc82f505de25241bd8c13007f00fc1db822a837f02342e081d117aa03f427383e505220a340df42918dae17ec2fe86bb07d21d34575894910921fbc0dc40c38b8207445ea84cb11d624fc4be80c3011a023c14e829b052e0a4408682d9037f06fc071850a837f139c24288d712d60f944ce8701039a06fc199835b196a08aa0dfc1bf03fa17bc29741bf8e0203f432c8217045606fc16442d997aa31c416c42c981b6304c22a89490256018a061c67b0b8207445ea88eb127e03f44be84e709960f9436b88d712d61a4431e86350c7e2924637810114ee142c4ce82c90e02073432c86bf018e030c0e0821717ba08ac1f4835b02e22bac2998c5e8a170f941ae876105f21434267caf312910b26475893f07ca26743808659042e08ac5a4835b059225241b989df05f50df62e083fb0b9e261c2cc8b1905360df225dc3a5006e01aa231c59b06550df63488635044225ec51042d99612006a116c03702d3257c07fc2ff074900de306860504421b8401b83f30a06233c44d86ed15aa12ea01bc1430c1a291c4ab8037164e258448b83e50e0200d44aa840511ba139c465894b0442000c18085cd0cb224cc2318217004203f41f4822b15d621243c287ef0fae06e417a82ef12920dec1bc803f01360df411640378286255c20288dd006a255430686e10b820f9401b896100b20744060c577060224cc5618ad10a1a2524464822b06da30fc06389ec806f1504380860509ca15dc5918859114e168c34c87f6806b18342ab80350a6a184c4cb88c712ea03043628639006e10a428f81fd074900de0348887006e05a41d240c18aae14d4309899701fe0302077c30b0749030646385c101821b3c2498d69074903062e083a503a22f5201ac0ff0aae14d424e86050c26265c1ea85c1118e25d40718daf09a6328444b80350922299c28586cf01820b6407740ff8aae14d4302860d01fe03ca215c5490aee13ac07e842b0a1a313406980cd06f6216443289b70f0a133a07fc0ff01ca0e9207fc975118e34e449f82cb0d7e1af44af83e50aba26746d784d31942225c28588eb1586252407f83a48abb25d446383d51a7224fc16586bf0d821c8c1d2830b03fa07d44758d5315861434263894906da14fc1a287b28aaf14d4110860d0c26050c202850912b62fdc5db89168aab185c4a745358a2e14a630b894f061a247226ac4d50e11145e30b897089bb075c3214337866e252225dc3d9076912de2ab822a868f1afc364870d068d107e2c38b8f0a610c7e2ad8a68848f0dcc4554131863e0c841238131083d12862db864f0ba9122e1bd849a81630ea4058445b929e0e6c4b043df8d96177c1ef8c3081d703ac115443f866e28a221ec48f09f2337221cc3d50eee042a219c19f120d10862a0872c883f0f8c3ee440d978e1e4213ac2a90e0219643fb827513e11016188805884eb183434086d3114e22bc4dc87c904ea1a821f2c3e512610d7e1af822a88031574115439b855219641cd437d819607841be436986d2149a1fec1bf04550f9655089628737185c574438f8672269a115c22b11ed0dde2cd8b9b04a20b3c59b874d056609e21b3c2c513250d8e2498d6885e71244179434d865e215a19ec48f1b350b764de886b17ca197c62a42bf83d2187c1738627040e19ec1bb4263867a1ffc1a1417d80ba12640be422b828623d2112c2b70327000c02c41878ca21ebc4378626826f03346c9410b816a1032084c0ed0e121b2c31640f9858e037c31640d7830e1602068c0f9019a046a05ec1370f620baa052cd870659012e24480d1095500b60fe84d30bc9000e186858902160c344aa80d70ea6042c1808311061a24cc37d86f900060b7418780cb014a012c27888fb1296232c4b088f50a8236146ad8a731292255c4a780bd01e200e4016841d08420fa41f984690db61834683884d10b2219442d80fb13721e144d58c510456353c036843d1b22109205ec71b017a030c3a78a4281af042c1808311061a24cc37d86f90de60c3c00180cb014a262c4b1895511f6162402584f1147e23d42a181ab14e610ac4a78957016620ac05e80c30de2137457286810c1a08441f4887d0be102ce2788039005a107421083e907e611a426f8c0d1a0d01466818af080070c3408580a50b12252c465895503261a6c18788fb02120c040f081fd03f624cc4ad882b0c2608944b08003106620f441c89b7137222d43c287d7135e2d8c3a9896313162fb414f834d057e17645cc86530d2e0ff2001c10b03fa256c0fd80a50b121d4c059861312aa24cc0f084f11196252c4b1898b04c621a443989b7137222d44ff8bed0f0a1f5c14f82bf0006014c06b805116c2345408e851708b90afe05984f11196252c267891f01ea03f402e8957057e253a1a6c0b309e2232c4a583c30796253c26780f501fa255c15fc503092e1bc2131c61312aa078427888cb12962d8c147826310ba223445d82bf07860f1c1a6820916ea0aec1b18367081614d46794367929e184c4aa88cb1296203c230888308ce255c1f687eb0a0630143c0861d07e608c4027841e86c70aec104861309e2))) (q (q (ReplayFast.packedGroup 6 0x54182809985ce211433d822a810723ec49987cd0f9e20fc4358305164216cc5ee401592662224449883f0fae0c1468c400b861e0784180803b0dc2000c00586ab0c3217045ee83e9002a261459389610cb21034380809914ba1c944a1833b0a6605040b88175037a020c22b84511669005600a800311f617342c48933007618c44a78b5712ae12144d2884910821e143f789bd1aee1624499895701fa230c01d85c1058e002c3708003093a02944b080c1022d029632c843f0fee250c35886ff0282029201dc03b033d02ae07380db1055027617183ff0d960b1c120882a8077000c2e68221013a00ec2c484ff09e205f41fd83111296232c08b89610cb2150405f895707f225cc242830112662fec0c4895b15e202dc2548621019602cc1de89430df60b0c20b841d05c602ac67f40bf8076045c4b080030b9a027454b858909fe05f41fd830103ba19644a588cb1266237c0c480be83bb0cec000418984221834419883d107226dc41f89b90fae1f2411781890d3902fe4998bfb12b61504278894b119602dc05989430586133c2ce8b050196039c55f882b09062eca059c2110c1a0bec13288b306e20dbc3eb86f6813b00ec2c484ff09e2000c4a588cb06660c3c47d85cd0c1a045c4b086590a82108400088a7116622b445788f3136e1f5c41b87c9016e1a7434183011266237c5b682110ded00ee01d84ff0006252c465830f11f609d44b089fb178e2aa201dc30109fe1b4c340858909e205f400183111296232c499809d12ae0fac281830f11f617343068275178e08444dd8961128600ec4ad82c30c42168c2a181ab01aa02cc1718b0503c2125c1178ae50fa902ce161849d016603c405f81dd1331168e16180030b3a2c1416f80e7173a2e14334866317661254134459d858626640a081dd83ba0cc227fc19f130a1624001894b11962c9c4b082b715511366628888a81e72a5c079882c82fb067c26c894f0c161624001894b1196045c4c2845b1112224c4db87850fae05f455444d9861e23ec180894f0b12000c2e686810c160fdc499821119ae34c44ab87cd0fa226e445a8519111a110c07a8c2f0d5a13fc5b384d8881b000c32c858911661f5c453883f093a1b8430c85c1130a0c3c180819f126610342e686d712860b0c2d08305129e246c2ce81e10666339a182c3f312f20c122d0c5c10c321b842ff85f916aa0a6c2c5863514910c161f483f3060a255a2cec05d07f6155411982070b3a0a4433d8bf3130916761088aa88adb2114115c6130dc21e044d7891b169628aa0a6c14d0ad903c60a680f0838705340e14085829a0212040c14d010105260a6814882df05bc115417382e608aa0bac175045505c60b8822a86cb0d9411541bd837a08aa2afc55f0455154e2a9822a836306c4115407b80f608aa03ec07d045503a6074822a81cf039c11541bb837608aa2b2c56504550d261a4822a86b70d6c11540dd81ba08aa06dc0db04550386070822a80ff01fc11545638ac608aa2b3c567045505160a2822a82c7058c115413f827e08aa09ec13d045505860b0822a8283050411545998e721d922cbc7390b2d004e39c801288cb1ce4232458f8e721a4a2c5c7390d210f963a883e48ae71d6c1f245618d120f921c9c39307c90e561ca83e487170e2c1f2438987120f922aec58f07c9155e34583e4870b0e141f24387870e0f922a5c74b07c914d63a483e48a5f1d541f245298eb20f9228bc6e707c9142e38c83e489bf1c5c1f244d58dd20f92267c71b07c905f6279817c84172de410542238dba088a0d2c6dd034902be36d80ae881b1c3420641d58dae075204dcb3b013501ce0018072830b1b4c0c2418b834e062a1e7c6d7079d063636b818c899b1b5c2a544bb8c1e1e52020c041131d0ba636e82e888ab000c37143ad982a1df21bbc5030f7d066e306819a825b1b7409641158e0204520edc4e7156907660ec81da82bb150c0ae40b5816a0dda0b6c3ad02d90b9e30982e6818b1b4c06243d7816a0f5a221c6db13b10ede366870286fb1b4c26f425d8d8218920eec1dd04b906061bd818086eb0b3c35a41d18b8207421a9c4f315f90bce0018d2485932b34657422d8e2208b214ec5c309a90a6616182f2833f0c3c0cf429580061992148c6e112a101ae001806a851b2714443422d8cc62e3210ec287167906fe56686ce835f153c221418f8ac21cba0aec0d50356057201ac3a5006a181428b860d118e307c2e086e703a225d463881fd159a354c5ea88870e1e27bc28f417f889e147a0bbc5a10c8e1a8431786a282bf0d4c11540f38b160f9205ec375017a0c82061c6cd02bd023e2618c1502bd02361288330808705dc11540378dba0ae43d14035806a00dc079402987de16e40144037874a0c340c78035806a14a401b403f80ba23aa01bc517006b00d4302860d006e257c4be822d127e008425d88eb06fa121427383a5007e0d741ad8345133a08ac5598948807f08844af893f11d60df406185c103a22f5407e897d09ce0fec1f2803f18e2006c17180cb147e053402183e907de17e42fe88130d76075c3e3808d0fda1eb440e811d023620bc02b817f0aee06ba046c1b9099e0bba021c0fd09ce1b5c46b896b15d6010c424805700a61fbc09284cc807f23ac49f80fd09ce0f9436b896b0b82088400a808d043a17ec2fe86bb07d2) (ReplayFast.packedGroup 6 0xe24048415585a20cc44a2856f069d052635e82df15f212fc2f141178a2e1b0c28584df001e17e2079c9b7024a24d453e86f6818f142c26f806881830cdc4ce409b89f2026a027c33d009e06ca05fcb1b074902ce386832507321d0a024c75f009102ae03d8172814715c407a8a4a8133257c000c001122d01d612a84310cea0cac0cb81488077057c1288375028a0cc2000c19f0b12000c02489611296232c0008a970dc21b9415b89328003000c03a800112b60c045fd89328003162403a803b129e017430680030b9a01241808933042200041198a3108b500061fb894f009225842c4800112aa252c4658cd7044a255c24780f2807700044aa890f007603aa03ac221062200044aa80750aaa184c18080a312b5020e2768ad880eb0884188800112aa020c03a895b0c3217041808099014708345fb40998006173402489610cb216244a7845b00ba11bc27a889307921f5c1de8c7d123501d600185cd0092258432c85890df600044aa8075129e01740524075800607a402489610106173432c800112aa187403a853305ba1f3c445861f0d3a081c33d80a30f32171c456823f0ac612dc13440758002255418089330c3a020c2c4800306221bec024896100ea2ff44ab809907d202ac06580eb183a0a143d340ab80022554188830100ea255c49980490b2e000c0f489610b9a19642c486fb1426130c264880d090615842b689a48107000c2e682210092258432c85890df600044aa894b11960c04499808300ba015c029894f01ca26144ad86730d0e1c0436b80251052250c45782c30f5e1c94199833b0a6603ac264821b1426130c171880d03a60eb46908afe8107000c2e682210092258432c86fb00022554055894f01ca256c3438083046902ae180893300061734110804912c2196437d800112aa0fec052895b0c3217044c287010dae16841fa848f063e02ac4a18c6b06e61f345a882330cf6081c14840ab8002255424785c10df60b0c4888d7904d2148c6a240a5916e07a4041c7cf10d60b7414285d90a6603ac45040758a12123c4b68c868093245c08b800112aa162403a804901c6142427d8507129e255c1fa8a8d0dc218642e084b50bfe30fc160820712860be449940758b122c9c03a895b00060c3c0fb88fa80eb2c9c001895b0caa16241888117000225544a7850900ea0c3c47d86870602173430989330106255c04dc48f067a06cc4b6819d187a1192041c7231296232c2bb84eb0a1a03f4561836d06f60de45c3894313f6111423082c305461b543fc823d109220fc3c287e30fae2164135826d173e0d040ab8155179101d64ad811700060c3c11b88fa809f0674232403b80022554284804907aa188401d804f1a1208ec12f84c9098a1484229814c809f00044aa850907aa1af436186cb0b8a2f3455c891680771884000895507aa14243bb803b082e0fe40db843d0ab6097c13485c30bc500ee00089550eee18841ea850908ee09a42e1823b04be16bc26440018002245a01cc4f300ba05ec5424015828219d2005c6cf018e0cb2002c37906f61e1404d4001861e23ec00a800b0666000c0008b8b12c2196421088af0f92116c4568837114e20fc2a0858909e200ec002861906020b6c4998a2119f20ef422784a9009e1aa4182400180020056002800b066600ec0018b2712c219642068da2800b002c0028b8b12b6000c1a7869511622184456886d106e22cc3f1896111e61c1c32a83330b12252c465801509e2150450080b7033e173430981e905ee2dd4675843b0ed601d200ac0031296232c4c2830f004a23ea002c95b00160ccc01d86e1000600e44a7861d00022c9c4c2830f0602258447d86870e0200540c385b3013100062c4800b06660c4424e8001038625841a88735000a067a01cc00b0b1213cc04189f713f626144b0854d043d002e180800b05be0c3c01c4083878627dc5f388548073002c001803912b61a1c01d858911f6000c2e68655184a253c30e86131266032c370894b002a02642d985c9164202ac041886910e625843c287d7164e045c5cf84f1035602764ff8bc8810700ec00186e10b1223ec30e80990b9202ac18880830a1e071c4c240998bfe17e4103867b0c3e28c417340838c2619544a588cb09e2040c0ee87cf0156187c2e48da4802b162400185cd0caa30944a7803b07e6005201cc9330016032c01d8589093a18645108cf9077a113c01c8061009e0fa41f989571186139c07e8aeb108226ac508404f8b82186437080030b4217e408b86350a3d002e01d858900061274180800b061e0b8c47d86cb0d9a0b1c16285cd1056013c04e861907be33e44a788d50aaa19141de84f300ba0fa4201881f10321f5c4468233040e2a8c148404f800623ec2e6858900760c444ad86870caa30944a7861d06ee2d5400ac8c30131002e169800b00060c3c47d85cd03c21624180893300761b844a58b0512b619543098c25129e187405984f10106078c30f8b99046a0ad402780148133162400185cd0caa30944a789330076029200ac03b0b12078400185cd12b61954612894f0c3a127437d8c8d07d20fcc4ab88c315d6005404c408391f6184c32a87cf1a3a020a059c58903c223ec00185cd12b61954612894f11f6256c30980030caa17340f08589126600ec370849d0df6261437c86d7010608d40278c8d014b)) (q (ReplayFast.packedGroup 6 0x40e17281ab0a92184c328811101960d5c4b880a109d630743d387a910d626f4137885d03d606f2050c97d130e334c27c896c80f70e9402f8003041a0b3c04c838905120d44017807712fa0b940d585490c26194446b896b044204441ac81031292133c14c807b070a0b4416186010da2115434d82550bd2078442386cf195629bc64e806909aa21b41528861086a261c45684eb0276028203dc4cf0006235c4b583590196354c0e4807b0c29040e15c8123159d01ee1b6838502ae252404981ae80ef06ac2a486130ca2000c46b896b01aa13c40088d5b04d2040c4b889870f4e216c44584d5023604844e1854701ea15c403b8949099e0e1416883e50cf630ac34e8a4b0452120c64e89c1161900be1a882890132017c1d2800307120b3c106807b12fa00bc160407b8132017c1d28359000603ac1cf83ab044a031c03d860102820a542b5407b80be0e9400180eb01320d641d58225018e0ea41cf80c30d360834167838905120d4408285170e4605941f28557027e1584130807b0ce209ea0b2c0eb044a030c001815f00d2171c36782c717aa266c03e816e82bf12dc2958170805f0d64391849d02be2524179802e82bf184c328854104c6216c50087e7000613c417288d712d6088408883590e0e0ae43fb88ad106e21b405b82f716ea1dc423f846707621a9c0268627019607841d483ab02ca01f45ea8454820b0c9c1608359000604144be81f701d625242b584cf0c02050414a4105842216d43098651000625ac1ac8723093a150413187e710ee1f3c4ac810504260ca44a4802f805e057a194c6510e0e0ae409187f68427084436d8125000625ac5a482f303922524109837e864f000c4b5835906da0e141c3815707460e844a4893f012601ec0b281f7800625f407582b90e0e184c32888d712d61b6c193836f02461c946ba853304ce023c1de84e303ed048e10886db114e22cc45688af136e1f5c43687c90245059615c87070c2619442a087f704c6229c45687e70fe221b417b83b108ce013435380cb02ca33f40b74327800616d453a87e710d626f42e987f70e4a0ef44be853301d6099a174c0fd05d106be15c87070672084453a87e70fd61ee44de8781035e25643c541f7857216d410885d310d221cc4db89cf0f0a1f5c5b682f5024a25640fb80fd091905761a083a480ef15042788c5110b6313419c8707159e2f9c58081db11660f2c3de8bd302ba16043c480768513017c143c2b10749098e4358d3304c505860b0832881d303a400d413f8a6a152c2ab8561012201a425b813e84df26f44358d6082270cac4ce402f856606ec017407981ea044c55b405f86a20aa410686130caa07a41a782cf071201e419d8549047e0a145578c9d116622b43e7888b08de11cc23689c10fc621b4173826b04de189c5b185d9050e01bc3598583110a202c3c383cd161a017c11a407987121c8c33982cf041a0d4415486130caa07a41d2834f01320a241858079061a09d6475832712e101e61ad80eb05fe311424e861304420fec29488eb02da0b9c33d8275130e13ac07e86dd033214a428b839f075601e41f241998d8a142c26f8069101a158c2634079930e08842b8819902e214cc25b856305ba01a442085c7186a01e213ac27503662b242ae838b8ac601a20b6c2a90c2619540f4889311161f5c43589bd05ba20945b185d91aea15140b64289874a02641678389041a0d4415486130caa07a41a7852912d6235c4be854105ba327444589c114c20b9c236832511d613c405b81c50a820b743e781e917420a24442865d0b061fdc4378bbc87130d9404c4377861a25c21b2c5290a5e2672192c32507490d461d2834101310d3e1068099074a0cac1a082a905fe31141088609061a26721a0c30908650cde06d80e7085d0cc62a180d500963062195c52f01310c961858098827f04fc298431180060bb444b8adb0972030a0decd750b5204ec0de8c56861f0ef4299884a860b16cc2da85170d9d0c0639f8c0285f303542a684f30786113216dc30907490b461a284cf1a3d04be097882310122ee20a9c0fd010613b40a942cf8ae60262160c2ff18890ac6001806b11d5057e161815e852313b44ea422f83d208bc3e687cf136e21ac1588be484c726f4131872c84eb171c1f9807882bf0d940af422b899e00ea0afc22b02be0242013c86b13561acc2448c27004d098e4de886b18ae1c9409d83c70e0a1c1c131426d870a0d24195420d841a24a2134c4f116a500be03d804302de05140a085690b3e00bc13441a7834e15ec502426984a2144212fc6370c6a2c6201dc2cf007502ae0a280ab02e6239c120c271065108361068996815f26e44db84f9015e06ca11dc18904cd03363eb8785173e2e840668bc884570b0c0e3419781d6065c20082670a0a0622113c6eb05860ca43008675049e075c361858b044d08962b1807f0085086e6cc813d01210836186895a82bf133c1ca815e838f133c1c981c682bf057c09e832c83ef0c6c63c805701ee1dcc10481e50461077627b898683a7265c308897080f3145c2b084df09ba180a017c07908a61124017827e838f093c19541c382820cb20dec43702d9067e20d8736833b15940758ac8829713e40a587cb009d065e07583650802023a0c4c2930085061e0a0817082fb12fc664417b89ee1bac32041578716) (ReplayFast.packedGroup 6 0x441d28351046e07a41548b4717d621a4438886d067622d440d88ad111a0ff45d6872514c20b9c5af85330a7611a42388b4304ee0e44408803f038a1b5c2308adc807f007410685710afe16c44c383f109c6140401f8b10809b25f41a8899d041a00144b8879318450016002802582860262002c00507f6083432a801d12d6235c026870106761ebc45988ad115e1f8c43687c900a6127409781e90552184c0128b7505ce33ac1358bbd0bb210ec342806f0cc1014e026801d0e020834002833b0f5e22bc3e488ad10da22cc3f188a711ae25ac1fd865512fa04bc0f482a90c260094558894d05ee2dd4173826b08761284342824b0fb61f743b8882701120f8c09a8b7b08e9013604c83a5038a017c00e8099133a0e940298761041a04bc30982a911ae25ac00283fb0caa1b5c02689490e2a052c185898711d615dc27580fd035614345c3837906f609cc22280cd109230ca026c2e500be007404c899d00a61d8419288eb1586013202fc01d01320e9409782a9041a195434081190389014e04c899d0ec202641d281c5074a0834097897d000a02644b5842d0a8606ac06a84f10c26195415387a70f9e01b408d8d17056a187a026c09b130d00ce16d80988043139c242801d041a2ab45ef812d16ca1f9c2be83ef0b6e26ac4078b810721001604c80210ec6007404c8021010e08344b588d7000a1414200812f004a25241d28349058603ac171839f0759001600e809912fa0e9417f893f0dae0c2c475808712d6235c106812f004a2524161861303d208dc1ad802107fa0fec026898709ce121407e805f05c6001445388b3107e27fc3eb882f09a2078c2bf8444800b03f400e86d7041a00940f4823704421c0432a8bad0e4a14cc29d8043006608140e480050d0a19fc1418052800b03f4273820d05ce0014444883f0445017e00e8099061623ac17f893f01fa139c36b896b11ae0834012861303d208dc380865501962d240e480050d0a19fc02988a7116622b441f87d7106e20bc0f1820280a7139c1548bad0e4a14ec1c88343101e1e343ef83ef04962bac213884900ae014c3f18b90800b007436b820d0c260aa432a82e716a20014449404d803a02644be83a505fe24fc185808712d6235c106812f004a25241618613055208dc110835b00421c0426584fd07e61bac03882e30d56190436486c500be180c33d82e71112222c45a82dd0a760132038c01d041a08dc375809905fe24fc185896b11ae00944a482c30c260aa41ad8b4905be311c2e486c500be180c0ef82cd052e162a02fc221040e075c579822e809b083430981e9003a0b9c266888b109e21ac20540218132050c00e8087041a0fec04c865512d6235c026849d025e08dc1548613004a25241a483a506160bfc475805f127e05b44c3802105ce14346ba868509150136043801d11ae25ac380820d013219544be85410fee229c45688af116222d443687c910c20e9409781e90c2629842ed8be516ea362c17384a108da1acc3428071061623ac278804d18da082a097c0bf0131049e220894882471d84093899c810f021c09181278ec60262091c099010e025a090cb1904be36ac14d858a810f02641d2830d003a02641d2835b010e03ac17f8c45093a26742ca819d024e261c185873711d61cf42868ac306da252416187b3075601a422b8042820b1d7c484408781320e94186820d01320e94082899d12fa0d0418588eb058213c415488d712d6007410686550dae021c4c38577090a143405e80fd06f20dec4248841108a2e1c19782730fae1f2409080cf1741048624284f1055219546108177054d021e00e820d046e19541f986eb010e1f344348889057d021e00e820d046e0fcc36b82a90caa27fc0518949018e021c439886d17da223424d4087803a27fc10681e90caa2c845ba85d909421ab41e583c7010d031e45a8b7b0c9a1c2a043c8b5003a083420580c7010e1742082c6130681040e1f980a281c3038407588e2814722d44db83730ece16fc1a380a2818f0e5c33387b5027202ea03dc97d09c613ac66984c2804325f4075820d03d2007432f88a7115a20fc436807b058600845f285d90b661acc1de80b9017a261c66982cb1af22444263871f071502f636b8b28817325f427184eb14bd008600e896f0042017c4c384eb0aee0ba4286407b914e22cc5f687d7116a1fc44db86d70e021c8c4a480c105720dcc4e981b90b7e1c2c05c802103c602f203bc04f02be06ca02fc48f0dd60fcc27c804f028e1902017c0eb0ac60f74133401d8132017c1d28003038a0b3c144802f03560e242a4820d0ca2017c1d2800312d60d44088809906b20b9403b897d00f6145c08180c30d3600744a484cf070a0b0c30086d1122215ac42389e903c2048c0348c9d10da10d440e8861115a2a5439289710d4a1abc32e880d067a2044262898707de138c17e401d800625f406181ab0a92184c32888d712d60ce438382b9159e359c45388b3115a22bc45889710fe21e143de886d0f921dd45ba8d8b020a0a841528121018e048c1718bd5003a0ee43b68771047213e4175847f0f36261a091c1e105a60c14313412196ea10d42c283d1047a131419184e317fe04ba082c6510c262b3c456886d16ea06ac19c854911661ef43ba88af0f921f5c45387f11ace1c1c5578b990d3a11b410e812f0645)))) (q (q (ReplayFast.packedGroup 6 0x1444c384f111ae25ac015870d05722f1c5a683f301461e9403381e5179100ae00c80210066009c00385430356035400e820d00a2261c544897100be0e9436b84f111ae25ac4ce89490056015c0f2807f157a012a03fc833107a1e1404e404b841a07940f580d5003206ac2a184f1000a00740258d1509560cc4293836b0ee21adc33f87db169a09143198bc880bf083400c801d10d226e414f86eb07e601fa02bc08100be2ddc02b4081841a184c5b180d50032150c278801d0d5a2af43138833107a194c3c280a480ff13c443988710f0a2704430811b0956169407a8d6280bf083430980d5003213c400e840b00ae20cc41e89ff0f0a01b42e84057841a184c5b180d50032150c2788021003a001406c804b1a2a12ac198836b072e0f8c35b82090ffa1f745a6833f0492007c0e7402b803200745b080c71065001e04c80ff127e009c0888005093a0264010899d11ae25ac01983a500be252400385330cad001e1068613003213c400e802b03d6079400388c1117222fc45e87ef135621843e4824d1b1611cc0d68368800f083401581e503d6007438682b9169a0dcc36b8019000a104c3858057136e1fc42df80af01ee001a02bc20d03ca07ac309801909e200744198889016e149c3b68d8b0ba100ae00e86d7003213c43868373034e0ae45a6820d0c26001403389b70fe222d40dc85bf08261c2c10480f708b200ac02b81ad055616a45ac823480cf007436b801909e21c341b981a705722d3410686130f9a20cc42c886914f202dc14782eb0b1a102c2ba83b280bf0d841d582c305e619ac01480151439009e0028286804300140c98019003a1c8c2cc401980320264010876312f90086002802100d60e92010c0990ec62d6c02f8099000a00841d283fd06be0b0c17980290abe154c0404021874a252415c80e90e46007408788d712d623ac380820d00ce184c5e3802712e200844c381050f4a20cc4348889114e2dd417b8725175a14ec03f84a3093e12945dc83970cce214c07b85bf0fce1fa43cb88bb026612043b3407f803a083407482f70c261c8c0878b7505721c045a688d712d623ac02f807f019e129c377407f8dae094c5d4824d08fa1fa445d8b7c804f007415c8701169a2f1c1b986d7041a13cc10f853b004e1f9c40b8b6d155a0f6a013c4f30786184c013406796360262014c04302e201fc03e8141028a01a4047801a80430ae400e8373041a1214010812d00522d92013c9ab10d6009c256405f800a064c5ad80990ec6017c11082e50632017c074809701ba019c16188eb01aa235c4b58221003a1b5c172854d0e021c8c04c80050b36083430981150e4a261c45388ad115e26e445a883710da1f2414f80d9192612bc5ba897109fa021c31d82270ce20e0422981c10231019e04b80e900be23ac06e80d511ae25ac110801d0dae0b942a68701013200142cd820d042e1c943098987114e22cc45688af137222d43de883710da1f2414f80d9192612bc5ba80670dd625c427e83f3010e089c08c85ab09ae0e8424b8072810f083400e89b9053e22d430986d705ca04ac4f480bb10061bc404385710906147208cc36d11ce2b7423d8b2e80cf007404c80050b3606840da81c10b4e0e04127822704f604ac033815881d3048c04c4097874a252404b83390a9a0d4400e870d041a02640028003056203a40ed872b05f2261c4538971038a04164db801d0dae32b408140e9812e0376328820c812f026400283a50006025a059c1fb01ce0b8a057c5bf06e62d7405940a597262cec4ff8d4d0849021e00e820d0cce1db42098b5f0556118200cc019013101c616480ed035101be00282ed0e2a0d5414c8ab90835006600c80710749006607f8019041a048c02f8005003a184c32883a500060ac449f806f12920ae419c8373071e28e44538571136e02bc043406f800a0e9400181230032141439182c300de15442ad808180d2095438e839f08c501be00282990b360ee403784c103e209441e880a508be09f41598080814b00143e9808f0ce100660918005074a000c1ac807105fe006449f408986e60ae402e84ed01fa041c55687e70fda1fcc3d68321029e047a00cc01d041a194400282b1000600644a482b906e60e3c45389b7079e021e5568986803300141588003063a0a643688087197e02246a985510ab6023c00c408780be007436b82210c5625c402e88d712d625bc27184f707ea261c07e80a5023a047c0a9813718ba034c0a881a315ee163445389b7010d029666b801d041a194438080050f4a1e9c3d5878513fe2f8c43589bd0f920dec5ba8725013e0bac2a7853d0fb20e445a182450b6e1e7a047c71d06e90226002808f01da0b240f8829904a2022204fc2ab18cd022600284c106020a4c13e408785ea0bbc15e87c280e300141ac83fd032d01be1dc82c880bf001404c8053874a000c58d404d81ba03a2019c09900660414483403f8d7e17ea008c34b19de29ac6004005874a02641868099074a071400e820d0caa00140e9803f025e08dc0f482a911ae0e940088099061609d44b888eb00ba088431580a5123613dc3e687cf0fa20fd44c389ff050a223407e8be3052229841bd809f08f900fe04c899d0ec202641d2820d000a074c09781e90caa0aa41858274802300144b881d311ae25ac00e8099041a19544be804d0e02) (q (ReplayFast.packedGroup 6 0x12050c61b000902765ab800481372204002409782160012048cb9b0009023e33c8004811319dc002408791320012023c04700090216637800481032964002407b99ce001203ccc71000901de524800480df234c0024067836e0012031c2150009017e54d800480af2414002405599420012029c5e3000901460fa8004809f0f64002404b87c20012024c5e1000900be2f2800480571714002402783f2001200cc3d3000900561ea8004801f02641d2842d133a257c05f83a5002a003c28b801906b20d144a48573000a0aa432c8333127e235c01a82210b8212740d58549198608fc4ae8971114e22cc23983d5118e186c60f89b70fe21f5c1708bdd16ae06546b28b9f01720fa44c38239019a069200cc573000a145c01a85c100320cec32c82a9047e330c45789710f9225d4463861b183e074434e81f3159a19ec367828d022d00660028549035607f4463897106ae032c013400f800a005449f80350b821274380800f06660d641a28949003203944b8808919a6261c27b802b1aa60b8416b818d112622cc4608a6103061d9c23485330ae20e9c2d8402b800a039449f8bc50a66060c0ea88a68033001449f88d7044210ac4c3801912e2186c60f8b5680331964661400f800a24fc36b8701002a235c01a82210222170424e802f01ca25c402e80490196354c07681c903ea0b14032804b06761964154802b19a6261c27b800f12920dcc0c6824716a2224c45987cd0cfe027c1c68d650466208c15a8062801f354c16280df02220064007402b80ba020c3d389bd0055003e00284f7091e1bac0bd831f1132003a00cc0051aa60b140fa80ed01ca25c42e0842908621544248871f010a1ccc28f801906ce0ef425e8a21130e17d427681df0792095c23481c1015a01360588090809700146a982c503ea072407680e512e21b5c38085c10012012c4a482b906720dcc0c68089169a22cc460898705960e343b3841309ee15c409884db0fea03d420c404b800a02d40b3871f073e1852024c00501ca25c402e8701127e012419d82a90096246c0f082e305862f544a483e101120774562404b8f9e1f544de87ad030614cc0a98bc5130d012600283ff01f218b400d810919e215446ab402f927e235c088849d03561524215802f019602841ab8970805f001446b893f0856261c088843d12e20174013833b0065009e002811103220ffc2e080f9042a006c4a4846f07c20ce41008cba802b001408885c106b603ac1ff8029002a145c01380c1005e25c402e8573006700144b882a90cb200d413a819108de07844ae83c9061e0b8a017c0050a2e03ac2e088c703a206640f981be802b00141ad802901d624fc00a840107fa2f140b88987025603f403189490586050463f4015800a001c49f86d70e0200a401a8111093a1964154802f018225245618373130e2d4400a867f12e209d402e846f0322079c4ae83c90a6e15140b5402f800a00a415480eb07fe00d416182e303c231c413a8493028225d4146863b0a3d00a600280eb07fe03e4316801b053a33c401780288057196419d8a5c804f001416184cf05c60d8c367401d87e2259c40881ad10a2102200cc0050b8213dc6a28d78802b001402784b7036d001e2e78005804e04a40038033074a007404c800500062c6c1ac893f005600544ce8bc712921b4438a82c3031e0e7c659804b0545005600e8099000a000c00a80190a9208341838b1a80570014001893f0562007404c8359003200ac4ce8049130e2b0c286894906da1b4438a82c319660a8c0c7804b8c2a211c12a80688093007400c8099000a000c49f82b1163600540d5806b091e1bac04d897109ea017402487a5102a2164541811f16620fa403c4049891e1bac0248949000a000c00e8099163608843158359048e31ac36186cb0b922ae4259819e809300141618be1062201ba015c01d0dae0014158800301322c6c00c80150356235c2a4842b130e00ac4a48339159e229c45989b70fe222d408187850f7a06e4156844112e22a0c3ba820901a60872015c00500060ac446b801d01322c6c00c80150856261c2a4820d00560f044b8403b80aa100a015c019003a052c38f804e802b026400a802792d600140c9401581fe0054024801d00320054002802b0076009c56183a500561594002835f000603ac4c3826707562b240c440498ebe24fa01dc56506be252438a804906aa00ec337804d015605141d1824102e9005600a8019003a0c0c2cc4015800a00540294029896e01a200ac005002a064c4ce4015804e012c01483a5188a00141af8007003208340fb894900a20052014c04b074a311400e86d7000a03ac1af800311ae00640138007041a19443098029036206ec048828100a225241b98ac3130e015c133807b15920ef44b8805d078211bc20383c90a6e151440a881f055622d40c5845c80af235c00c801d041a14cc25b83c1009e25c2028c1b10376024400280eb06be030c161805104b20cd2014c00501d6000c46b8019003a083400a89491586261c03b8971078214cc11d401581d6089434d80030da20b0c014801b096e0054034405186be06c40dd85a711ce0244127816104f5012e0038033800a064c4be402b8e46001c4bf897c804305046594007800a064c0948007004e083400c8021006624fc5448971003a1b5c0d580d50a86) (ReplayFast.packedGroup 6 0x153406a8039077a033c01b872514ae356201cc61701aa13cc02e84b1106620f441c89ff0f0a1f0401c80a7172621ea00ec00b120e23ac00c897100b6257c1d28345058624fc4ce8701001e25f44b5800701560ff405d86590552015c171807b01b62d24073806500c200fc00e80690a7e112c02f804c803b072430b84f300ba1b5c007871d059a30046a582070bea0db4049823303b22d4450187d509961a1407d82391036259c00e403f87fa0d14161800f015602bc017803f088e157c026c173027a0132030c2570432045a02bc0bb055219640f08079123600ec66687ce807f003c05582e3199200ba00cc8eb00160e944ce8701001e25f4041898700ae02844af83a5068a001c05583fd007e00642af8053007601e201fc3a512be016c00383fd0016020c1a282c300d21c7412c821b0116043460380690e3a02ec05082c301560214051807701b600ec0a0815512f603242bc803e80b7257c1d288eb0016241c4ce893f001e25f44b588d7000e02ac214851500a2016c4b880370cb2033c0728cc90ad500de30b84f301aa153438086d70e4a085c6c48c51114e0efc3d3888b117227fc01b80a480b7257c1d2800b11d601444ce8701001e25f4041898700af085c32286590159014638f8345058605146c6400b80160e92025c2c701b6040201dc0db030d00961c880250ccd00de38084230c9219fc209809f099a0dec1a640258576082402d846105e100761e2803a80170c244af4007800e012c00380b7127e003c4be80ab12be0e94185835d06120184475890709e20aa400589710a2611bc30b805d14e600744a48ac3130e1bac4cc8079004a191402a86a3092a091c4444025816e1cdc0178567077a05f420380c3048e205200ec95f003a01540a286fc803b25c4007897d12be0c2c47584f106ba34342998567003a261c24284e90efe02f200ec2c3016e02ac3758999010230fc061868f005d002e4af8007074a0c2449f830b11d6003c4be80a10106261c2bb8ac30a1a2b444a4836d196605140a080550109001e4af800f12fa26742a082db120e0e9402b8007003a25c4089861708de1c1c4ae89490666003c4be84ef0a2e150405584cf05860e14367800b092e030c1cd86590196136200ec99d05b60e9402b8007001e25f432c8025130e1214272801d07ce10b200ec00f12fa0b6c1d28057133a001c0128987090a031c5ea80a10a2e24fc055835b003a2524060870705f6229c41f8ac701960b8c1858bdd11d60fa44d24025814202ac04e8b19004a01442b0817f00a5007628b800f0156133c1c2826d0016075c04d4007920e003c4be8541127e25ac46b80ab056213c4035897100ba29cc30b846f0176252438380dd116622b445788b10f0a1f5c40c88370f9221845d884991662101c1a98a01077a16340678231041e001c00e81cb090a00da06ec70708de185c02e84f101ca0d642a0800f01561fdc5d686450c92033c05783bd04fe101c5eb85a7102a2064354848702f226dc42e839114fa2804175406b81ca0ac40358517001e25f405580a1018e02b40298bd50c8a038c1de84550a162f0c065801b01e22f641158a3c80af0e9416d8907001e25f44ce8541127e015c08a898702420cec57b88b30f0a03744b8830b0e8e23aa06ec00f12fa150449f890700ae048419d8af7114e22d405580a101ba2c641a2867b024d048649f890700ae1c04007897d0a820d6c06e811312e104564ce896b11ae07342164113873619644f940dd885a0284380893f001e25f44b588d7015607344c3809d004a0144088864500a6032c4214057801e25f44b588d7015601ac15881cd130e015c4b8851301ba29cc05d894881bb11bc30b805d09e21c042a080dd0fee033c1de840717ae2054241824681bb150445388ad116226dc41b88610b7e06e41a98a01056902ee179806280af015c05640b98196018a041c05700490186074800f01ca02bc1d480ba80af02ac0508120801b003c055802f086210a4693806104fe09f400682af04c1009637580ab01420fcc5ee80a2801f003c2028024809714bc4af402592be03bc007c02502d225ac098800f022500b607480dd026600b2007c00f12be1d84007895f11d624fc09a80b701560e9458d835d006a0aa405c8971009607840948275123635e456587d5062a261a025c95f163602e44b8805d09ea0d7402589870aee2b0c4a482c305c6032c0758083035626a2025c0b701561bac2478d79020a2f546a9804b00ae299c02a40b9802a02e4050811500aa354c5334137892213dc20f4135826a03941d24135815603a406e802f074a04ce07480b705da03e439b83b5097e1562098c96b0e46003a097c349028d03fe03e8042801f00944af80ff001d00166d0800482570524002412983e6001208ec31f000904661168004822f0b640024035806a001208acc1f000904461ff80048213042400240f981f20012087c43d0009042e21c8004820b0d9c002402d805a0012081c1ff00090406316800481d3134c00240e583fa0012071cd5700090376384800481b3196c00240d387ae001204ac0950009033e1008004819b056c0024007800e07b2063c1d10009030e1db800481771cc400240b992ea001205bc0e3000902d63bb800481630e0c00240af8d1a0012056c101000902ae2e080048013002400240a394ee))) (q (q (ReplayFast.packedGroup 6 0x4bc0a087cd0faa25144db87ad01ea047c17781a106da00ec4338563010e005a006c007126e0e94003800d06162382006c001000e0b6c47e88d112ca0e94005c971056e000a003c0070ebe002a003c0ef000e1d84005400780160e94475852f05fe00040058681000e25f4278896b11ae24fc00881ab0a8603540098309120e183400682a90f4a1f3442c888917fe046c5cf85390a8e1a7407b864b0ccd004e000800b01d20c2400d80a9120d0046000835d06822f1c4a482c300a201546868a1d04b2163c08c825b066e0b8c1cf802100f1001e0e2800100160d7400381ab000a2c6c15480350e460d944b588d704222f1c4a48011130e2c2c28687a50f9a0dec1bc86f709d60342008c00b00ce043c44b80111aa50016074802d01f204240024007802a15940758007098d0036000860d035626e40c289ff018a16a45f78bc8801700743b1899d01de00742b983a50026002c475897d001a000419d819b16350036000800b0a9a007417f893f0612241c0068987194603f428c8832801b0bfc49f8309120e00344a4870109fa007c45387250c8a006e072856b06b20e7c1d4827904fe117c12a80310036290c361871f011201a200fc001042218344dc851913c628d41be4013803a15cc00080bf00260fe400e8505074a0c240238605016a005400580270a66156c340801f0cb2008a013c001003a02fc00983f90a0a0e9418480470c0a005400580cd00e21b2408580cf06760aa469440138002007428280b5002a002c2478067021e04742998573074a164406f8005002610cc340860d019e007c011c18305522fc200fc09500d100760a180ef133a0e9400e800b003e23ac4be89871ab6071200fc00105b60e9400e86d9001623ac4838987038a000446b896b085603f410884eb0046007c4a44023800208440d5803512d615241a284cf070a008c0c188a7116622c44db89b90f0a21844e481ef05ea047c62686831255008e07c86d10c2a006a00fcacf0572298a00ec99d074a0bfc1d2801d05b623ac49f89070002002c4be80d509e2084436d81ab12d6235c26583fb0046007c19d8aef16021f9c43b87a710b604940368bff0236353462680d710a2213c42988110ee2010418d83ed0b7a0a2c2f9401f800213544b583590c1a007c4a482c300c60e1426781c7148601d42c983e5075201cc2ae80e2803f000406a84f10a920ce44e88ab315de22c43598877003e19f42f640238016000406a84f104221b6c0d582690c1a1a0401180c50bda01fc60440238e020354278854910fe21dc43c8785135626f462888bb1a9a2d84189840e803b00041d2800b002a123c033810f09f2164406f8005002624fc4838d5317aa01e40488453029a10c429285230a7e1b3c1ac84d5178e02344a44013804e02c2005c00b061a0164005c0ef00160e9446b896b05fe26744758b1b188a004c2b98019856e0002009cb1b05fe311405d89490ae600365e38000801703bc000800d074a0d6c46b896b05fe26744758b1b188a1504278800b0cb20aa415b801912920b0c00940198002183415486db04221c1c17d8265114e22cc1b887d701e5004e0008b1b0c1a0bfc62282110a820d6c1c284cf05a20cb40a0814500f20b8c1d483ab01962d240b18c511802095c3e78069043608cc23c89be8017000436d88eb04220fec07280bb0096003c4a487070572002c009811105c6006c027807d007a033c20884150fee097445387e5130d004e00080bb12922f1c30682b90e0e1b6c108854112d6235c0658b4904d207240098833107a20dc4db89b90fae22b453e8b6d05ea1c9413980fd0472204401183ed0d2e17c2009c4f10a8233b455f8af1077a120c4c3809709aa142c082400b81ca014c024800b077a19145ea8bd901960402007c04b0d9600ac05983ba801b25f40008015074a0bfc1ad80eb021e250400384c70a66158c25b859500d223ac58d893f0052261c10880fd001a2524060870705720bd43f389bd0e510036000835b01d6001c17f82c3010e1c74171801300f20e140e140078926030a000c007001a00041868006801b0164003c95f074a0bfc003400b809e040c029400792be002c00385728017001c4af876112be0e94185800b120e0e94007897d133a24fc05588eb003200744b8800d007e03940718037005e15341de8038807f26744a483730572030432c803f1472146c4e94037874a257c1ad800d001e039407180af075209fa006c01d12e200640058907127e23ac1d2800f12fa26744af896b11ae001c28a803f00860d640068645006d010e49f800f12fa002c48388eb003200744b88515007e13cc02e8949074a257c00383fd06b6154c006804d0086032c4fe80f500ae041c4c34057800e154c0218b49058a039c02580ab0dd6161c24a852d09c205cc2fb8271022d010e080804300fa2f52026c0e5001e02ac03d806f05aa03fa01fc617133a25241b982b90e0225ac46b80c10cb20aa417d8ab113a62fcc453846b08e2060433f88b516dd0036072800c803b24fc00c894906e60ae400588eb001e25f400e8083130e15f45ef401d87f624fc00c894906e60ae400588eb133a1c0436b800f12fa25ac0418987155a04b43f387e907de26f445d880f175a104c1c8401991d6002c48383a5133a1c04007897d127e25ac46b8007015600644b884f3003a) (ReplayFast.packedGroup 4 0x1a2002c8eb000e25c402e81910e460e9401480eb00260304019400381de0e94622800902ba048c0008681074a002c001830d00020e941ae82110d0223ac0088a7312fa00141548d71185d000e000860d04222674476800300ba0aa4121823280170e94003837680130e9418583a5188a00040ae860d0d020e94005800903c2039432c82a90d3a224c3eb8b0f062d0026000815d0016084430686810442003438086d3074a001c00b800306b20ac400a862911ae25ac5e38c7b00ba25244c382c300c6032c004897d00f613cc2a685b3088621fc43b87850fde1f5c4d589bd18a212646c88353175a1924012400980020e94001800707ee13dc6a980ed0012311c01580d30d7604ac09b40178002002c108860d0d020e9432c82a90d3a224c3eb830d1a6223aa00ac001017602a2005c001074a001c4b288d100162382006c3a506160004006815d0c1e00542a4846f002e0cec4ae4017800200542a4815d001a0e9400182b1127e06ac5e383570172252200ac001001a057430782210e021b4c1d28681151a005432c839b073a22244dc8c45075e0df40228113003214cc47588e511c60384643401580020e941ad8007000603940078629009219141ce80290f39004e00083a501d608443078c7b130e123c02e835b05860b8c0f0807914da)) (q (ReplayFast.packedGroup 2 0x1c1fb852911d625c43148cd7130e00144be851314e6097400482a91ae20e6a004c3a506b6001c072800f00f500160008007000614a44b8846f02ba0884314819111d60e94004835b00090026000800712e2335c4c3848f0006135402e896b074a0fdc553875d10ca03d43eb84e109761574072808f01b2) (ReplayFast.packedGroup 1 0x1320e9417f83a506160e946228001000615ca000c00100060d92000c00102ba08441108003074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h56 h58 h60 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R u1 Z5 1),(R u1 Z5 1)⟩,Z910,Z1841,Z2645⟩,⟨⟨(R Z295 u69 69),Z3808,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1129,(R Z2061 u120 120),(R u56 Z2811 56)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u92 Z1424 92),Z2256,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1581,Z2404,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,Z1870,Z2687⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2122,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z572 u28 28),(R Z4024 u26 26),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1470,(R u101 Z2307 101),Z3155⟩,⟨Z758,(R u128 Z1641 128),Z2450,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,(R u37 Z1913 37),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z631,Z4049,Z631,Z631⟩,(R (R Z1523 u26 26) u32 32),Z2341,(R Z3233 u64 64)⟩,⟨Z804,Z1724,(R u121 Z2516 121),Z3465⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2772⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1331,Z2222,(R u121 Z3027 121)⟩,⟨⟨Z680,(R Z4077 u32 32),Z680,Z680⟩,Z1541,Z2372,(R u128 Z3306 128)⟩,⟨Z864,Z1758,(R Z2589 u122 122),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,Z1846,Z2651⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3826,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2843⟩,⟨⟨Z540,Z3997,Z540,Z540⟩,(R u92 Z1431 92),Z2263,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1588,Z2412,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u101 Z1891 101),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1195 56),(R Z2138 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z594,(R Z4028 u26 26),Z594,Z594⟩,Z1494,(R u101 Z2316 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z769,(R u128 (R u92 Z1650 92) 128),(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1047 u5 5),(R u101 Z1933 101),(R u56 Z2755 56)⟩,⟨⟨Z436,Z3908,Z436,Z436⟩,(R u121 Z1274 121),(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R Z647 u69 69),(R Z4062 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1529,Z2345,(R u128 Z3239 128)⟩,⟨Z811,Z1730,(R u121 Z2529 121),Z3485⟩⟩,⟨⟨⟨Z259,Z3775,Z259,Z259⟩,Z1095,Z2011,Z2796⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,Z1353,Z2228,(R u121 Z3037 121)⟩,⟨⟨Z689,Z4089,Z689,Z689⟩,Z1545,Z2376,(R u128 (R Z3315 u120 120) 128)⟩,⟨Z877,Z1765,Z2594,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1854,(R u56 Z2659 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3830,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R Z2856 u120 120)⟩,⟨⟨Z546,(R Z4014 u60 60),Z546,Z546⟩,(R u92 Z1436 92),Z2269,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1592,Z2430,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z994 u28 28),(R u101 Z1901 101),(R u37 Z2716 37)⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,Z1220,(R Z2143 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z609,(R Z4033 u26 26),Z609,Z609⟩,Z1498,Z2325,(R u128 Z3187 128)⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),Z2483,Z3443⟩⟩,⟨⟨⟨Z153,Z3753,Z153,Z153⟩,Z1054,(R u101 Z1938 101),(R u56 Z2764 56)⟩,⟨⟨Z447,Z3915,Z447,Z447⟩,(R u121 Z1280 121),Z2194,Z2999⟩,⟨⟨Z664,(R Z4068 u32 32),Z664,Z664⟩,Z1533,Z2356,Z3263⟩,⟨(R u65 Z840 65),Z1749,Z2560,Z3510⟩⟩,⟨⟨⟨Z266,Z3782,Z266,Z266⟩,Z1112,(R u56 Z2030 56),(R Z2800 u120 120)⟩,⟨⟨Z488,(R Z3962 u26 26),Z488,Z488⟩,(R Z1363 u28 28),Z2236,Z3050⟩,⟨⟨Z701,(R Z4111 u60 60),Z701,Z701⟩,Z1565,Z2382,Z3322⟩,⟨Z895,Z1791,Z2619,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,Z1866,Z2675⟩,⟨⟨(R u7 Z338 7),Z3837,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u56 Z2871 56)⟩,⟨⟨(R Z567 u28 28),(R Z4020 u26 26),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1444 92),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z746 71),(R Z4159 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1602,Z2437,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1011 92),(R u37 Z1909 37),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1248 57),Z2150,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z623 u5 5),Z4042,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1510,Z2333,Z3211⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u57 Z2497 57),Z3452⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,Z1064,(R u37 (R u7 Z1962 7) 37),(R u56 Z2768 56)⟩,⟨⟨Z458,(R Z3934 u60 60),Z458,Z458⟩,Z1322,Z2218,(R u57 Z3013 57)⟩,⟨⟨Z674,(R Z4072 u32 32),Z674,Z674⟩,Z1537,Z2365,(R u128 Z3297 128)⟩,⟨(R u65 Z851 65),Z1754,(R Z2567 u58 58),Z3519⟩⟩,⟨⟨⟨Z285,Z3787,Z285,Z285⟩,Z1124,Z2050,(R Z2805 u120 120)⟩,⟨⟨Z497,(R Z3981 u26 26),Z497,Z497⟩,Z1367,Z2251,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,Z1571,Z2389,Z3327⟩,⟨Z905,Z1817,Z2641,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R u1 Z6 1),(R u1 Z6 1)⟩,Z911,Z1842,Z2646⟩,⟨⟨(R Z296 u69 69),Z3809,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),Z2064,(R u56 Z2813 56)⟩,⟨⟨Z532,Z3993,Z532,Z532⟩,(R u92 Z1427 92),Z2257,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z720 7),Z4141,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1582,Z2406,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,Z974,(R u37 Z1885 37),Z2688⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,Z1183,Z2128,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z573,(R Z4025 u26 26),Z573,Z573⟩,Z1472,(R u101 Z2310 101),Z3158⟩,⟨Z759,(R u128 Z1642 128),(R Z2456 u64 64),Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R u37 Z1915 37),Z2748⟩,⟨⟨(R u65 Z422 65),Z3895,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z632,(R Z4050 u32 32),Z632,Z632⟩,(R (R Z1526 u26 26) u32 32),Z2342,(R Z3234 u64 64)⟩,⟨Z807,Z1726,(R u121 Z2519 121),Z3467⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R Z1339 u122 122),Z2223,(R u121 Z3028 121)⟩,⟨⟨Z683,(R Z4078 u32 32),Z683,Z683⟩,Z1542,Z2373,(R u128 Z3309 128)⟩,⟨Z865,Z1760,(R Z2591 u122 122),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1847,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z2850⟩,⟨⟨Z543,Z3998,Z543,Z543⟩,(R u92 Z1432 92),Z2264,(R u57 Z3117 57)⟩,⟨⟨Z728,Z4146,Z728,Z728⟩,Z1589,Z2414,Z3375⟩⟩,⟨⟨⟨Z61,Z3674,Z61,Z61⟩,Z986,(R u101 Z1892 101),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1201 56),(R Z2140 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z599,(R Z4029 u26 26),Z599,Z599⟩,Z1495,(R u101 Z2317 101),(R Z3183 u58 58)⟩,⟨Z771,(R u128 (R u92 Z1651 92) 128),(R u128 Z2464 128),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u56 Z2757 56)⟩,⟨⟨Z440,(R Z3909 u32 32),Z440,Z440⟩,(R u121 Z1276 121),Z2170,(R u121 Z2943 121)⟩,⟨⟨(R Z651 u69 69),(R Z4065 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1530,Z2346,(R u128 Z3245 128)⟩,⟨(R u1 Z821 1),Z1732,(R u121 Z2532 121),Z3488⟩⟩,⟨⟨⟨Z261,Z3776,Z261,Z261⟩,Z1098,(R u56 Z2023 56),Z2797⟩,⟨⟨Z485,(R Z3957 u60 60),Z485,Z485⟩,Z1355,Z2230,(R u121 Z3039 121)⟩,⟨⟨Z691,(R Z4097 u60 60),Z691,Z691⟩,Z1546,Z2377,Z3317⟩,⟨Z880,Z1773,Z2615,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1858,(R u56 Z2660 56)⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R Z2857 u120 120)⟩,⟨⟨Z547,(R Z4017 u26 26),Z547,Z547⟩,(R u92 Z1438 92),Z2275,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1594,Z2432,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z995 u28 28),(R u101 (R Z1904 u69 69) 101),Z2722⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,Z1222,Z2144,(R u57 Z2926 57)⟩,⟨⟨Z611,(R Z4035 u32 32),Z611,Z611⟩,Z1500,Z2329,Z3192⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),Z2488,Z3445⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,Z1056,(R u101 Z1939 101),(R u56 Z2765 56)⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,(R u92 Z1316 92),Z2195,(R u57 Z3010 57)⟩,⟨⟨Z665,(R Z4069 u32 32),Z665,Z665⟩,Z1534,Z2359,(R u128 Z3291 128)⟩,⟨(R u65 Z843 65),Z1750,(R Z2562 u58 58),Z3512⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,Z1118,(R u56 Z2031 56),(R Z2801 u120 120)⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,(R Z1364 u28 28),Z2238,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,Z1566,Z2383,Z3323⟩,⟨Z897,Z1799,Z2620,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,Z1867,Z2676⟩,⟨⟨(R u7 Z339 7),Z3840,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),Z2112,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z569 u28 28),(R Z4021 u26 26),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1445 92),(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1604,Z2439,Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨⟨Z410,Z3883,Z410,Z410⟩,(R u57 Z1250 57),Z2152,(R u121 Z2935 121)⟩,⟨⟨(R Z625 u5 5),Z4044,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1520,Z2335,Z3226⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),(R u57 Z2499 57),Z3456⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,Z1067,(R u37 (R u7 Z1971 7) 37),(R u56 Z2769 56)⟩,⟨⟨Z472,(R Z3942 u26 26),Z472,Z472⟩,(R u92 Z1325 92),Z2219,(R u57 Z3014 57)⟩,⟨⟨Z675,(R Z4073 u32 32),Z675,Z675⟩,Z1538,Z2366,(R u128 Z3300 128)⟩,⟨(R u65 Z853 65),Z1755,Z2580,Z3521⟩⟩,⟨⟨⟨Z287,Z3789,Z287,Z287⟩,Z1126,Z2055,Z2806⟩,⟨⟨Z499,(R Z3984 u32 32),Z499,Z499⟩,(R u92 Z1372 92),Z2252,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u7 Z710 7),Z4133,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1572,Z2392,Z3328⟩,⟨Z907,Z1818,Z2642,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,Z1843,Z2647⟩,⟨⟨(R Z298 u69 69),Z3821,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u56 Z2815 56)⟩,⟨⟨Z535,Z3994,Z535,Z535⟩,(R u92 Z1428 92),Z2260,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1583,Z2408,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,Z977,(R u37 (R Z1888 u5 5) 37),Z2689⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1189 56),Z2130,(R u57 Z2919 57)⟩,⟨⟨(R u92 Z586 92),(R Z4026 u26 26),(R u92 Z586 92),(R u92 Z586 92)⟩,Z1473,(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z762,(R u128 (R u92 Z1645 92) 128),(R Z2458 u64 64),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3721,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1044 u5 5),Z1931,Z2753⟩,⟨⟨(R u65 Z424 65),(R Z3903 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),(R Z2167 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1527,Z2343,(R Z3235 u64 64)⟩,⟨Z809,Z1727,(R u121 Z2523 121),Z3469⟩⟩,⟨⟨⟨Z191,Z3764,Z191,Z191⟩,Z1080,(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨Z482,Z3952,Z482,Z482⟩,Z1341,Z2224,(R u121 Z3029 121)⟩,⟨⟨Z685,Z4079,Z685,Z685⟩,Z1543,Z2374,(R u128 (R Z3311 u120 120) 128)⟩,⟨Z868,Z1761,(R Z2592 u122 122),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z1848,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2086,(R Z2853 u120 120)⟩,⟨⟨Z544,(R Z3999 u26 26),Z544,Z544⟩,(R u92 Z1433 92),Z2265,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z733 71),Z4148,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1590,Z2415,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z991 u28 28),(R u101 Z1898 101),Z2700⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R Z2141 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z602,(R (R Z4031 u26 26) u60 60),Z602,Z602⟩,Z1496,(R u101 Z2320 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u128 Z2471 128),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,(R u101 Z1936 101),Z2758⟩,⟨⟨Z441,(R Z3910 u32 32),Z441,Z441⟩,(R u121 Z1277 121),Z2191,(R u121 Z2944 121)⟩,⟨⟨Z652,(R Z4066 u32 32),Z652,Z652⟩,Z1531,Z2348,(R u128 Z3246 128)⟩,⟨(R u1 Z827 1),Z1734,Z2537,Z3508⟩⟩,⟨⟨⟨Z263,Z3778,Z263,Z263⟩,Z1099,(R u56 Z2025 56),Z2798⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,Z1358,Z2232,(R u121 Z3040 121)⟩,⟨⟨Z696,(R Z4098 u60 60),Z696,Z696⟩,Z1553,Z2379,Z3319⟩,⟨(R Z889 u26 26),Z1787,Z2616,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,Z1864,Z2663⟩,⟨⟨(R u7 Z335 7),Z3833,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u56 Z2862 56)⟩,⟨⟨Z548,(R Z4018 u26 26),Z548,Z548⟩,(R u92 Z1439 92),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z742 71),Z4153,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1595,Z2434,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z996 u28 28),Z1905,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1233 u120 120),Z2145,(R u57 Z2927 57)⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,Z1508,Z2330,(R u128 Z3200 128)⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z1058,(R u101 Z1940 101),(R u56 Z2766 56)⟩,⟨⟨Z453,Z3922,Z453,Z453⟩,(R u92 Z1317 92),Z2196,(R u57 Z3011 57)⟩,⟨⟨Z666,(R Z4070 u32 32),Z666,Z666⟩,Z1535,Z2361,(R u128 Z3294 128)⟩,⟨(R u65 Z847 65),Z1752,(R Z2563 u58 58),Z3514⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3784,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1121,Z2033,(R Z2802 u120 120)⟩,⟨⟨Z493,(R Z3965 u32 32),Z493,Z493⟩,(R Z1365 u28 28),Z2241,(R u92 Z3088 92)⟩,⟨⟨Z703,(R Z4126 u60 60),Z703,Z703⟩,Z1568,Z2385,Z3324⟩,⟨Z899,Z1813,Z2629,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,Z964,Z1868,Z2681⟩,⟨⟨(R u7 Z341 7),Z3841,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2117,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4022 u26 26),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1447,Z2299,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z749 71),(R Z4165 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1638 92),Z2442,Z3393⟩⟩,⟨⟨⟨Z87,Z3715,Z87,Z87⟩,Z1023,(R u37 Z1911 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1251 57),Z2158,(R u121 Z2936 121)⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,(R (R Z1521 u26 26) u32 32),Z2339,Z3231⟩,⟨Z799,Z1712,(R u57 Z2503 57),Z3458⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z2770⟩,⟨⟨Z473,(R Z3945 u32 32),Z473,Z473⟩,(R u92 Z1326 92),Z2220,(R u57 Z3015 57)⟩,⟨⟨Z678,(R Z4074 u32 32),Z678,Z678⟩,Z1539,Z2368,(R u128 Z3302 128)⟩,⟨(R u65 Z856 65),Z1756,Z2586,Z3524⟩⟩,⟨⟨⟨Z290,Z3791,Z290,Z290⟩,Z1127,(R Z2058 u120 120),(R u56 Z2807 56)⟩,⟨⟨Z503,Z3987,Z503,Z503⟩,(R u92 Z1373 92),Z2254,(R u92 Z3098 92)⟩,⟨⟨(R u7 Z713 7),(R Z4137 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1577 u32 32),Z2394,Z3332⟩,⟨Z908,Z1831,Z2643,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1844,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z304 7),Z3823,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2832⟩,⟨⟨Z538,(R Z3996 u60 60),Z538,Z538⟩,(R u92 Z1430 92),Z2261,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z723 7),(R Z4144 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1586,Z2409,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R u101 Z1890 101),(R Z2696 u120 120)⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2135,(R u57 Z2920 57)⟩,⟨⟨(R u92 Z591 92),(R Z4027 u26 26),(R u92 Z591 92),(R u92 Z591 92)⟩,Z1489,(R u101 Z2313 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z765,(R u128 Z1648 128),(R Z2460 u64 64),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u56 Z2754 56)⟩,⟨⟨(R u65 Z431 65),(R Z3904 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z644,Z4059,Z644,Z644⟩,Z1528,Z2344,(R Z3236 u64 64)⟩,⟨Z810,Z1729,(R u121 Z2525 121),Z3475⟩⟩,⟨⟨⟨Z247,Z3774,Z247,Z247⟩,Z1083,(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨Z483,Z3953,Z483,Z483⟩,Z1352,Z2227,(R u121 Z3036 121)⟩,⟨⟨Z687,Z4086,Z687,Z687⟩,Z1544,Z2375,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z876,Z1763,(R Z2593 u122 122),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1850,Z2657⟩,⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u121 Z2093 121),(R Z2855 u120 120)⟩,⟨⟨Z545,(R Z4002 u32 32),Z545,Z545⟩,(R u92 Z1435 92),Z2266,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z736 71),(R Z4150 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1591,Z2420,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z992 u28 28),(R u101 Z1899 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z3877,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R Z2142 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z605,(R Z4032 u26 26),Z605,Z605⟩,Z1497,(R u101 Z2322 101),(R u128 Z3186 128)⟩,⟨(R Z782 u32 32),(R u37 (R u1 Z1672 1) 37),(R u128 Z2475 128),Z3439⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,Z1051,(R u101 Z1937 101),Z2760⟩,⟨⟨Z444,Z3914,Z444,Z444⟩,(R u121 Z1279 121),Z2193,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z653,(R Z4067 u32 32),Z653,Z653⟩,Z1532,Z2349,(R u128 Z3247 128)⟩,⟨Z833,Z1737,Z2541,Z3509⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,Z1102,(R u56 Z2028 56),Z2799⟩,⟨⟨Z487,Z3959,Z487,Z487⟩,(R Z1362 u28 28),Z2234,(R u121 Z3041 121)⟩,⟨⟨Z699,Z4108,Z699,Z699⟩,Z1564,Z2380,Z3321⟩,⟨Z891,Z1788,Z2618,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z1865,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z336 7),Z3835,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R u56 Z2863 56)⟩,⟨⟨Z551,(R (R Z4019 u26 26) u32 32),Z551,Z551⟩,(R u92 Z1441 92),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z745 71),(R Z4155 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1601,Z2435,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1001 92),(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1235,Z2148,(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z4038,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1509,Z2332,(R Z3209 u122 122)⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3449⟩⟩,⟨⟨⟨Z158,Z3757,Z158,Z158⟩,Z1060,(R u101 Z1941 101),(R u56 Z2767 56)⟩,⟨⟨Z455,(R Z3933 u60 60),Z455,Z455⟩,Z1320,Z2217,(R u57 Z3012 57)⟩,⟨⟨Z671,(R Z4071 u32 32),Z671,Z671⟩,Z1536,Z2362,(R u128 Z3296 128)⟩,⟨(R u65 Z849 65),Z1753,(R Z2565 u58 58),Z3515⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3786,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1123,Z2048,(R Z2803 u120 120)⟩,⟨⟨Z496,(R Z3977 u60 60),Z496,Z496⟩,(R Z1366 u28 28),Z2250,(R u128 Z3095 128)⟩,⟨⟨Z704,(R Z4127 u60 60),Z704,Z704⟩,Z1569,Z2388,Z3325⟩,⟨Z901,Z1814,Z2630,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,Z1869,Z2682⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,Z2118,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z571 u28 28),(R Z4023 u26 26),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1469,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨Z754,(R Z4166 u60 60),Z754,Z754⟩,(R u128 (R u92 Z1639 92) 128),Z2444,Z3395⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u37 Z1912 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2161,(R u121 Z2937 121)⟩,⟨⟨Z629,(R Z4047 u60 60),Z629,Z629⟩,(R (R Z1522 u26 26) u32 32),Z2340,(R Z3232 u64 64)⟩,⟨Z800,Z1723,Z2511,Z3463⟩⟩,⟨⟨⟨Z163,Z3761,Z163,Z163⟩,(R Z1074 u69 69),(R u37 (R u7 Z1974 7) 37),Z2771⟩,⟨⟨Z476,Z3946,Z476,Z476⟩,(R u92 Z1328 92),Z2221,(R u121 Z3026 121)⟩,⟨⟨Z679,(R (R Z4076 u32 32) u60 60),Z679,Z679⟩,Z1540,Z2370,(R u128 Z3303 128)⟩,⟨Z859,Z1757,(R Z2588 u122 122),Z3525⟩⟩,⟨⟨⟨Z293,Z3792,Z293,Z293⟩,Z1128,(R Z2060 u120 120),(R u56 Z2808 56)⟩,⟨⟨Z509,Z3991,Z509,Z509⟩,(R u92 Z1421 92),Z2255,Z3105⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1580,Z2401,Z3333⟩,⟨Z909,Z1839,Z2644,Z3604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
