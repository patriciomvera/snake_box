import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2459767 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13892911144) (lf 286727) (lf 286727)) (lf 12416491669) (lf 16846151899) (lf 2056419)) (node (node (lf 14295474325) (lf 15033172047) (lf 14295474325) (lf 14295474325)) (lf 139101174472877) (lf 1153045214430625952) (lf 14093884496544902529086)) (node (lf 123708011454623) (lf 117111747322053) (lf 132506789404901) (lf 3522861)) (node (lf 97318390292645) (lf 1827023) (lf 69826572574827) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 125355869110316) (lf 22541666230281) (lf 22541666230281)) (lf 1515577) (lf 139103322218715) (lf 17114783975)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405487) (lf 107598678076773038304034852) (lf 141304358772929)) (node (lf 15369314469) (lf 126458200178887) (lf 16040960235) (lf 3293509)) (node (lf 11879702699) (lf 8855378520966094717072) (lf 140203773485231) (lf 3473791))) (node (node (node (lf 385041) (lf 12885549120) (lf 385041) (lf 385041)) (lf 855787295844155546) (lf 1826911) (lf 8523833403)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 35738356260921) (lf 128108608643271) (lf 3482023)) (node (lf 26940786663461) (lf 745549) (lf 68727060930661) (lf 3277149)) (node (lf 62126769446959) (lf 120960574849172) (lf 13577312605488242360368) (lf 12482723864))) (node (node (node (lf 3288604689) (lf 16912449603) (lf 3288604689) (lf 3288604689)) (lf 11658630518499585654812) (lf 6510338141) (lf 114852565098911132447113276)) (node (lf 14966841503) (lf 141300197728433) (lf 57731273498697) (lf 3391773)) (node (lf 32438613270563) (lf 14832771277) (lf 139104127639725) (lf 3441003)) (node (lf 132504104607919) (lf 794709) (lf 9445818464107209818288) (lf 102265050841116)))) (node (node (node (node (lf 1613961) (lf 126455112319016) (lf 1613961) (lf 1613961)) (lf 12617973908) (lf 1810525) (lf 1024117)) (node (node (lf 10256777031044682629126) (lf 16107044943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100905906333) (lf 6778806307) (lf 140203773386943)) (node (lf 123708011454609) (lf 14295834821) (lf 132506789404841) (lf 3522875)) (node (lf 8707709976289488486564) (lf 62128917192777) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 13490069641) (lf 139649520484396) (lf 13490069641) (lf 13490069641)) (lf 3825541145) (lf 139103053766813) (lf 2023655)) (node (node (lf 85837127537679366701088780) (lf 131955757547606) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12953575583) (lf 128108474179749) (lf 141303419248833)) (node (lf 15369347237) (lf 44535120437257) (lf 16040943843) (lf 3195211)) (node (lf 11745452199) (lf 14698602707) (lf 9372026984762365821102) (lf 11274616839))) (node (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 16980598971)) (node (lf 4228112411) (lf 96716463925156082222497824) (lf 131407143526567) (lf 3178765)) (node (lf 89464347826477860678565896) (lf 1794253) (lf 68727060930605) (lf 3318163)) (node (lf 35737416605713) (lf 1108007568553951430) (lf 132507192107217) (lf 647192))) (node (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (lf 106115557187741) (lf 123710025212113) (lf 141304224768189)) (node (lf 53330676293663) (lf 9445602264933595480224) (lf 7047274569) (lf 3195173)) (node (lf 102816082665643) (lf 15906480325) (lf 139104396091597) (lf 3309935)) (node (lf 106114751766673) (lf 794649) (lf 1007733) (lf 10469629980)))) (node (node (node (node (lf 1351829) (lf 102266124582956) (lf 1351829) (lf 1351829)) (lf 12819308695) (lf 68725987057749) (lf 8389566549)) (node (node (lf 84626873552489231146975240) (lf 17046683727) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35738356244511) (lf 15772459235) (lf 9445881521099197104318)) (node (lf 1351717) (lf 15369609413) (lf 128108474212521) (lf 3350935)) (node (lf 8707709976289488437388) (lf 132505178579145) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 116560715481146) (lf 42334217805837) (lf 42334217805837)) (lf 12953526441) (lf 139103322218701) (lf 1693418338862825528)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (lf 12819325103) (lf 1062975421309026468) (lf 1157564758318907584)) (node (lf 10846892702916925472774) (lf 110514274869385) (lf 9224444023324234498218) (lf 3342667)) (node (lf 16040452263) (lf 102762974726246480931749908) (lf 62129856946257) (lf 15301640199))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 68723839311931) (lf 140202833862871) (lf 16846250171)) (node (lf 10805829783) (lf 11806208975238511067168) (lf 9076870068535266394278) (lf 3244303)) (node (lf 6789194545579406164104) (lf 1679437) (lf 59930162339885) (lf 3424613)) (node (lf 62126769446953) (lf 1108007568553853078) (lf 132507191877809) (lf 15033171992))) (node (node (node (lf 14027071633) (lf 126457259802696) (lf 14027071633) (lf 14027071633)) (lf 16980091067) (lf 123710025113761) (lf 1153060609606910172)) (node (lf 53330676293661) (lf 581699) (lf 62129454227497) (lf 3326247)) (node (lf 128655344124075) (lf 15906480269) (lf 139104127590573) (lf 3441009)) (node (lf 132504104607913) (lf 6376087579) (lf 974947) (lf 126454307012636)))) (node (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 135252682408102) (lf 68725718556701) (lf 974951)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705583) (lf 107598678076773038304280644) (lf 141304359002337)) (node (lf 1315106069726666786) (lf 98530627489893313900199942) (lf 1925227) (lf 3473729)) (node (lf 7449468971) (lf 132506252353737) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665754) (lf 121510330736797) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 138553766936676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 108203214782563847118798886) (lf 3227907)) (node (lf 15503532199) (lf 1044945627757707400) (lf 62129722712109) (lf 3342673)) (node (lf 35737416622125) (lf 120960574963908) (lf 62129722695729) (lf 17046683655))) (node (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 35738221912093) (lf 140202699579551) (lf 14020088513050675347548)) (node (lf 12819095707) (lf 141300197744829) (lf 9076870067985174806694) (lf 3277079)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 139104396091627) (lf 3408231)) (node (lf 106114751783085) (lf 794711) (lf 132507057660081) (lf 16912449560))) (node (node (node (lf 1812127763) (lf 14227767375) (lf 1812127763) (lf 1812127763)) (lf 12953559213) (lf 1013431976714698912) (lf 1153060608667254972)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 7584161865) (lf 3522857)) (node (lf 59926672416805) (lf 778319) (lf 8855504637150434525356) (lf 3424627)) (node (lf 8855234388183685070992) (lf 14832853203) (lf 111830139851395718072385586) (lf 105564391079976))))) (node (node (node (node (node (lf 1161964990027153414) (lf 116559507521576) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12684927125) (lf 14967070875) (lf 2056403)) (node (node (lf 14295474325) (lf 15301640271) (lf 14295474325) (lf 14295474325)) (lf 12684992669) (lf 1859683) (lf 14093884496544902398014)) (node (lf 106113677893777) (lf 125907840344261) (lf 128108608659657) (lf 3178801)) (node (lf 97318390243469) (lf 1958095) (lf 62129856929839) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 126455380754476) (lf 40134926082057) (lf 40134926082057)) (lf 35737953443865) (lf 123709890977949) (lf 17114783959)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405471) (lf 130307766132963) (lf 141304224686305)) (node (lf 15369314469) (lf 1646665) (lf 15906726115) (lf 3227975)) (node (lf 11879702695) (lf 5704933395) (lf 140203773452463) (lf 3539327))) (node (node (node (lf 647185) (lf 13893107776) (lf 647185) (lf 647185)) (lf 1126004373065261226) (lf 69825498701915) (lf 17114833147)) (node (node (lf 4228128799) (lf 138554572243056) (lf 4228128799) (lf 4228128799)) (lf 35738356260913) (lf 128108608643239) (lf 3547567)) (node (lf 89464347826477860678582308) (lf 745551) (lf 62129722662989) (lf 3211615)) (node (lf 35737416605737) (lf 1761367) (lf 13577312604388730732592) (lf 12885426200))) (node (node (node (lf 5436088337) (lf 17046683715) (lf 5436088337) (lf 5436088337)) (lf 11658900734477227884572) (lf 6510321745) (lf 14020088509751603462204)) (node (lf 1318945) (lf 7121298999747529801888) (lf 57731273498665) (lf 3522845)) (node (lf 58827831877675) (lf 15906513101) (lf 139104396091621) (lf 3309933)) (node (lf 106114751766697) (lf 696393) (lf 9445818464106941382832) (lf 105563585773596)))) (node (node (node (node (lf 1220749) (lf 131952670539816) (lf 1220749) (lf 1220749)) (lf 12349374612) (lf 68725987057755) (lf 958565)) (node (node (lf 14429708439) (lf 16107823216) (lf 14429708439) (lf 14429708439)) (lf 9298023808194401632412) (lf 7181492323) (lf 9445881521099734106334)) (node (lf 864779649745649808) (lf 15369576645) (lf 128108608430249) (lf 3277117)) (node (lf 8707655931444491223180) (lf 62128917192721) (lf 69826438324327) (lf 3219847))) (node (node (node (lf 13490266249) (lf 105565599039546) (lf 13490266249) (lf 13490266249)) (lf 1405158271937216536) (lf 123709890928845) (lf 2023639)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114341567) (lf 1062977070778040516) (lf 1157564759124345056)) (node (lf 1876133) (lf 5436416009) (lf 16846282987) (lf 3244363)) (node (lf 12819226795) (lf 1744981) (lf 9372022478413690945710) (lf 11543085063))) (node (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1548349) (lf 123710025195735) (lf 17114816747)) (node (lf 6375596059) (lf 11806208975238779568176) (lf 127008828350631) (lf 3326221)) (node (lf 97318121824393) (lf 1925325) (lf 62129722466349) (lf 3342687)) (node (lf 62126769446957) (lf 999917328870719638) (lf 132507192107185) (lf 1695768))) (node (node (node (lf 11879456905) (lf 117661166649416) (lf 11879456905) (lf 11879456905)) (lf 139101174472891) (lf 141302345490653) (lf 141304224653501)) (node (lf 35736342732825) (lf 9445602264933327044768) (lf 7047274537) (lf 3162407)) (node (lf 129205167038635) (lf 13758931085) (lf 139104396091565) (lf 3342703)) (node (lf 132504104607917) (lf 598041) (lf 958563) (lf 116558702215196)))) (node (node (node (node (lf 1613973) (lf 105564659515436) (lf 1613973) (lf 1613973)) (lf 12416508055) (lf 68725987057741) (lf 7852564565)) (node (node (lf 1269787) (lf 17047347326) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 15772475619) (lf 9445881518900173848766)) (node (lf 55528088969251) (lf 15369674949) (lf 132506789159081) (lf 3375425)) (node (lf 1433647) (lf 114912724066449) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 1207006483456327693) (lf 117660227125306) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12953526441) (lf 123709890863261) (lf 2056315)) (node (node (lf 121506572230805) (lf 139653010145376) (lf 121506572230805) (lf 121506572230805)) (lf 12819325087) (lf 1062977070777794724) (lf 1157563658807279808)) (node (lf 10847144907794593103878) (lf 1044949476249747652) (lf 1941613) (lf 3178833)) (node (lf 16040583343) (lf 121510330785989) (lf 62129856946225) (lf 15435874311))) (node (node (node (lf 113261375897744) (lf 139650862661696) (lf 113261375897744) (lf 113261375897744)) (lf 33539064438813) (lf 123710025162911) (lf 16846119099)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 8781695141208057757862) (lf 3260687)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 68726792233005) (lf 3457381)) (node (lf 62126769446929) (lf 9076798001593970114710) (lf 141303419347177) (lf 15301640216))) (node (node (node (lf 14027202705) (lf 131954818023496) (lf 14027202705) (lf 14027202705)) (lf 103916399599773) (lf 141302345474257) (lf 1153060609606910140)) (node (lf 35736342700049) (lf 811075) (lf 7047258185) (lf 3375401)) (node (lf 1417261) (lf 8707854109071898083468) (lf 130307497500845) (lf 3457393)) (node (lf 132503030800529) (lf 6107586587) (lf 1007715) (lf 139648446742556)))) (node (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 135252682408086) (lf 68725718491165) (lf 974935)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 107598678076773038304280612) (lf 141304359002305)) (node (lf 11611218085) (lf 127008023060679) (lf 7449976939) (lf 3522881)) (node (lf 4228243495) (lf 123709085524113) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 138550948364346) (lf 112711552868493) (lf 112711552868493)) (lf 94905178124558541550600218) (lf 139103053717661) (lf 8389615675)) (node (node (lf 8117414155484147122316) (lf 139653278580836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 17114325167) (lf 108203214755541699262988326) (lf 3252619)) (node (lf 15503581351) (lf 1044949476249747592) (lf 68726792478821) (lf 3424597)) (node (lf 62125695688749) (lf 120960574963860) (lf 13577312605488510992464) (lf 10469212184))) (node (node (node (lf 2214731785) (lf 15301640259) (lf 2214731785) (lf 2214731785)) (lf 68723839311917) (lf 9371954918371161129118) (lf 14020088513050675347516)) (node (lf 14966579355) (lf 141300197744817) (lf 1908841) (lf 3522841)) (node (lf 8560118009301034107016) (lf 5167947789) (lf 132507057873069) (lf 3424615)) (node (lf 132503030849709) (lf 712777) (lf 9445818464107210014928) (lf 17046683672))) (node (node (node (lf 5570256915) (lf 14228774996) (lf 5570256915) (lf 5570256915)) (lf 12953559197) (lf 1153045214564941984) (lf 2089087)) (node (lf 87046201075363972919787536) (lf 55531042086981) (lf 7584161833) (lf 3195179)) (node (lf 59927477723173) (lf 909391) (lf 9298240007368015970476) (lf 3252619)) (node (lf 3959840787) (lf 16846135515) (lf 2056439) (lf 11274838056))))) (node (node (node (node (node (lf 1220745) (lf 117659019165736) (lf 1220745) (lf 1220745)) (lf 103366442385556) (lf 14698569883) (lf 1859795)) (node (node (lf 1745045) (lf 15302516836) (lf 1745045) (lf 1745045)) (lf 16980091053) (lf 6913040483) (lf 141304358985967)) (node (lf 123705863938193) (lf 13758963909) (lf 128108608659625) (lf 3178809)) (node (lf 130304812916909) (lf 1712209) (lf 69826572574823) (lf 3473785))) (node (node (node (lf 9740205143287027277830) (lf 131952938975276) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4362543145) (lf 139103053766869) (lf 2089207)) (node (node (lf 119857371906203) (lf 125358687682646) (lf 119857371906203) (lf 119857371906203)) (lf 140200686117051) (lf 128108474425541) (lf 141304224686273)) (node (lf 1417381) (lf 4899528773) (lf 16846266603) (lf 3342663)) (node (lf 12819243183) (lf 14430150867) (lf 9372026984762366017742) (lf 196615))) (node (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (lf 1126004373065261210) (lf 69825498701911) (lf 16980599019)) (node (node (lf 6375612447) (lf 139654083887216) (lf 6375612447) (lf 6375612447)) (lf 35738356228145) (lf 131407277777063) (lf 3383707)) (node (lf 89464347790445215167578120) (lf 876623) (lf 62129722662957) (lf 3244383)) (node (lf 26941055115281) (lf 118211661586583) (lf 132507192107241) (lf 548888))) (node (node (node (lf 9731940489) (lf 13422420040) (lf 9731940489) (lf 9731940489)) (lf 12953559227) (lf 6510321697) (lf 141304224768237)) (node (lf 35736342749213) (lf 9445602264933595545776) (lf 7584161895) (lf 3178785)) (node (lf 10994520702001000833058) (lf 14027432077) (lf 132507057823949) (lf 3211631)) (node (lf 97318390276241) (lf 696345) (lf 9445818463007429755056) (lf 10469531676)))) (node (node (node (node (lf 1351821) (lf 138549740404776) (lf 1351821) (lf 1351821)) (lf 12617810068) (lf 68725718605909) (lf 958549)) (node (node (lf 14362591383) (lf 16912449615) (lf 14362591383) (lf 14362591383)) (lf 1564735) (lf 6913024035) (lf 9445881521099734106302)) (node (lf 1008894837821505680) (lf 125908377247941) (lf 132506789388489) (lf 3326269)) (node (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 109963645616186) (lf 110512261177481) (lf 110512261177481)) (lf 1581241) (lf 139103322218709) (lf 974905)) (node (node (lf 85837127663781805736280076) (lf 139652339056726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 140200686117039) (lf 1062977070778040484) (lf 1157564759124345024)) (node (lf 1368103) (lf 114912455614661) (lf 16040943787) (lf 3260747)) (node (lf 16040452267) (lf 5704933445) (lf 1974385) (lf 14227767303))) (node (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 35738222026797) (lf 140202833862875) (lf 17114816731)) (node (lf 6375858207) (lf 11806208975238779568160) (lf 131407143297191) (lf 3162383)) (node (lf 128104447402121) (lf 1925339) (lf 68726792429645) (lf 3375461)) (node (lf 62125695672337) (lf 1108007568553951382) (lf 132507192074449) (lf 14227767320))) (node (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (lf 12685107373) (lf 123710025212065) (lf 141304224522429)) (node (lf 53328528777241) (lf 9445602263833815416992) (lf 7584161893) (lf 3211559)) (node (lf 102266259734699) (lf 15906611405) (lf 132507057627309) (lf 3375473)) (node (lf 132503030833297) (lf 1794139) (lf 958515) (lf 117658213859356)))) (node (node (node (node (lf 1613989) (lf 11543273516) (lf 1613989) (lf 1613989)) (lf 12819161239) (lf 68725987057693) (lf 2023543)) (node (node (lf 32437673631771) (lf 117661971955796) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956079) (lf 128658297356515) (lf 9408965512754617893054)) (node (lf 55528357404707) (lf 1630279) (lf 1080992019110461608) (lf 3408193)) (node (lf 4228259887) (lf 132506252353741) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 1207006484530069517) (lf 125356808634426) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1531963) (lf 139103322218653) (lf 8523849851)) (node (node (lf 121506572230797) (lf 126459138850916) (lf 121506572230797) (lf 121506572230797)) (lf 17114325179) (lf 1892455) (lf 3187075)) (node (lf 11745435815) (lf 936859236700815496) (lf 62129722712165) (lf 3211601)) (node (lf 1450033) (lf 121510330785941) (lf 62129856913489) (lf 16107044871))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 68723570860077) (lf 140202833862815) (lf 2072701)) (node (lf 14966595743) (lf 106115691421873) (lf 9076843046387410583718) (lf 3293455)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 110016382146554406048989228) (lf 3539301)) (node (lf 91882494582086001678942224) (lf 5839167561) (lf 132507057856721) (lf 15435874328))) (node (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100906021037) (lf 123709890896033) (lf 1153060609606779068)) (node (lf 53330676293657) (lf 1613893) (lf 7047258153) (lf 3408169)) (node (lf 33538393350181) (lf 663631) (lf 139104127393965) (lf 3482023)) (node (lf 132504104607889) (lf 104576584825608357357961242) (lf 811091) (lf 94569274638376)))) (node (node (node (node (lf 581639) (lf 116559775957036) (lf 581639) (lf 581639)) (lf 135252279607446) (lf 105180088500219139439820828) (lf 8523800679)) (node (node (lf 10404369013426501148690) (lf 131955623329876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11732696719070832476190) (lf 107598382910851810972958756) (lf 141304358904033)) (node (lf 125905692598437) (lf 117661570236615) (lf 7315742763) (lf 3547567)) (node (lf 7449468967) (lf 132505178546321) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 11611119757) (lf 139650460008506) (lf 11611119757) (lf 11611119757)) (lf 105016045559979) (lf 139103053652125) (lf 8523833451)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325151) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 126455515512999) (lf 1044949476249731208) (lf 59930565189677) (lf 3359067)) (node (lf 35737416622121) (lf 117112082825364) (lf 13577312605488510992432) (lf 11274616856))) (node (node (node (lf 3288473609) (lf 15435874371) (lf 3288473609) (lf 3288473609)) (lf 68723839311901) (lf 9371950412022486253726) (lf 14020088513050675216444)) (node (lf 12819095703) (lf 141300197744801) (lf 62129454243941) (lf 3162395)) (node (lf 1400875) (lf 7315628109) (lf 139104127639781) (lf 3457383)) (node (lf 106114751783081) (lf 5839069209) (lf 9445818464107210014896) (lf 92369446043676))) (node (node (node (lf 1220629) (lf 14362001487) (lf 1220629) (lf 1220629)) (lf 16980123837) (lf 9445746397716005126304) (lf 69826438225983)) (node (lf 106113677910173) (lf 11953868503918762827842) (lf 62129453998121) (lf 3260715)) (node (lf 90673421238059478307651620) (lf 1712335) (lf 9298226494919463764140) (lf 3375481)) (node (lf 12685090981) (lf 14832853147) (lf 2023651) (lf 109962437656616))))) (node (node (node (node (node (lf 1351817) (lf 125355600674856) (lf 1351817) (lf 1351817)) (lf 12617973924) (lf 9224371956933029675162) (lf 137455464104146)) (node (node (lf 1237015) (lf 15435874383) (lf 1237015) (lf 1237015)) (lf 16980091037) (lf 7181475939) (lf 141304358985919)) (node (lf 123708011454621) (lf 125908377215173) (lf 132506789404873) (lf 3359035)) (node (lf 6936768500368374268044) (lf 62128917192781) (lf 62129856897071) (lf 3539321))) (node (node (node (lf 11342585993) (lf 138550008840236) (lf 11342585993) (lf 11342585993)) (lf 4362543129) (lf 121510733455517) (lf 16577781975)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 12953575599) (lf 130307497681061) (lf 141304224555201)) (node (lf 15369347237) (lf 5436416069) (lf 15906726059) (lf 3162443)) (node (lf 16040468655) (lf 14698586323) (lf 8855513644349823500462) (lf 10469212167))) (node (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 1126003273486385306) (lf 69825498701855) (lf 16980599003)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 35738356228129) (lf 131407143526599) (lf 3227913)) (node (lf 89464347826477860678582280) (lf 12175328519692063703106) (lf 68727060930637) (lf 3277151)) (node (lf 62125695672361) (lf 122609976533143) (lf 141303419363565) (lf 13422362648))) (node (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 106115557187757) (lf 53332555735073) (lf 141304224768221)) (node (lf 35736342749209) (lf 9445602264933595545760) (lf 62129454243881) (lf 3277089)) (node (lf 10994736881380318601250) (lf 14832738501) (lf 132507057823917) (lf 3285391)) (node (lf 132503030833321) (lf 794697) (lf 974965) (lf 109961632350236)))) (node (node (node (node (lf 1613965) (lf 139649252048936) (lf 1613965) (lf 1613965)) (lf 103366442385556) (lf 68725718605853) (lf 8389566565)) (node (node (lf 2214797321) (lf 16913129596) (lf 2214797321) (lf 2214797321)) (lf 35738356244527) (lf 15504023779) (lf 9445881521099733975230)) (node (lf 2617548835) (lf 14295867589) (lf 132506789388457) (lf 3277119)) (node (lf 8707709974640019669132) (lf 123709085556937) (lf 110620845065368920025317422) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 1515689) (lf 123709890928797) (lf 860217)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117023) (lf 1044961022799544484) (lf 1157564759124213952)) (node (lf 56628003282983) (lf 128106595147973) (lf 15772442795) (lf 3293515)) (node (lf 12819226791) (lf 6241820741) (lf 62129856946281) (lf 14362001415))) (node (node (node (lf 1433745) (lf 131954281152576) (lf 1433745) (lf 1433745)) (lf 35738222026781) (lf 123710025195679) (lf 17114816699)) (node (lf 10805829787) (lf 11806208975238779502624) (lf 9076870068535266394310) (lf 3211535)) (node (lf 128105521160329) (lf 128657491869900) (lf 68726792429613) (lf 3391845)) (node (lf 35737416572945) (lf 1108003719927611542) (lf 132507192074417) (lf 14362001432))) (node (node (node (lf 11879587985) (lf 125357748158536) (lf 11879587985) (lf 11879587985)) (lf 12685107357) (lf 141302345490641) (lf 139104127525053)) (node (lf 35736342732817) (lf 565315) (lf 62129454227529) (lf 3227943)) (node (lf 128654538801323) (lf 14832738445) (lf 139104127590605) (lf 3408241)) (node (lf 106114751733905) (lf 6376104027) (lf 1007735) (lf 125354795368476)))) (node (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 104465954029718) (lf 68725718556749) (lf 1040503)) (node (node (lf 32437539397651) (lf 123159530176596) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956063) (lf 1876069) (lf 141304359002353)) (node (lf 55528357437477) (lf 56630687899719) (lf 1080992019110232232) (lf 3440961)) (node (lf 7449485359) (lf 132505178579089) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 11611021453) (lf 126456320278586) (lf 11611021453) (lf 11611021453)) (lf 94905178124558541550665770) (lf 139103053717709) (lf 8389615723)) (node (node (lf 6936696433977169445004) (lf 131956697071716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866543) (lf 108203214782563847118798918) (lf 3195139)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 68727060930667) (lf 3244369)) (node (lf 26941189365801) (lf 121510330671253) (lf 62129856913457) (lf 16912449543))) (node (node (node (lf 3288473613) (lf 14227767363) (lf 3288473613) (lf 3288473613)) (lf 68723570860061) (lf 140202699612375) (lf 68726792364093)) (node (lf 10671579287) (lf 106115691421857) (lf 9076870068535266164902) (lf 3326223)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 132507057873125) (lf 3359079)) (node (lf 97318524526761) (lf 712789) (lf 132507057856689) (lf 16107044888))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 139100906021021) (lf 1153045214564942032) (lf 1139548160517701820)) (node (lf 53330676293649) (lf 55530505183301) (lf 57731139051561) (lf 3424553)) (node (lf 26941055082509) (lf 647239) (lf 9298240007368016167116) (lf 3359091)) (node (lf 7084346957107568115856) (lf 14967087323) (lf 811059) (lf 102265856147496)))) (node (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (lf 135252682260630) (lf 123709890978005) (lf 8523800663)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 12953575611) (lf 107598678058756990325784612) (lf 141304358904001)) (node (lf 1384613) (lf 126457663258823) (lf 109412288176133265261609002) (lf 3227973)) (node (lf 7449600047) (lf 132506252353681) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 105015911211163) (lf 9298154428528259072156) (lf 8523833435)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 131407277777123) (lf 3350935)) (node (lf 1384489) (lf 647245) (lf 68726792478765) (lf 3178845)) (node (lf 62125695688745) (lf 990909030104334484) (lf 13577312605488510795824) (lf 11543085080))) (node (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 68723570745373) (lf 1843297) (lf 14020088513050138345532)) (node (lf 14966579351) (lf 106115557171377) (lf 7047274597) (lf 3195163)) (node (lf 32438747504683) (lf 14027432133) (lf 130307900350637) (lf 3359083)) (node (lf 132503030849705) (lf 712729) (lf 8892402629997261095088) (lf 94568469331996))) (node (node (node (lf 1286293) (lf 14362992726) (lf 1286293) (lf 1286293)) (lf 106115557073053) (lf 1153045214564843680) (lf 14093884496544902529118)) (node (lf 123705863954589) (lf 11953940561512800755778) (lf 7047028777) (lf 3457325)) (node (lf 90673421238059478307602444) (lf 1695943) (lf 1957999) (lf 3408249)) (node (lf 12685090965) (lf 14967070931) (lf 2023635) (lf 11274936360))))))
set_option maxRecDepth 524288 in
private def p2459767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1b0867891e723cc0a446f78f061bda511c1210466081a510c1270419287e1b584b0943b140425648f391e61bda50dc24f14311cae3958346943303ac1664a17845e081a50ac9530de9284e24284989423004410344ef85f213bc2504a0f83a20b4a506c6191181282e28884ac941314142564a0787ca1f6a502c5130bc9280e182800b06e51d0612682ca8e5b1d0435ec3470d7a1cb2500c03f0321270630189c093ff06a40b848e98c021244474867093fb0c2c25749fb8cc217cc24d40098246055c00484ae93f3123c313831b0a0613524fbc8ff059527d624d85f30cb525ae307896a93e7035c0524989931219cc1b3898a93e303d4334865a93df0ff4052470f84ca081a14ec04b053a1b4c3b3870e93db235c32d49eb81aa01bc029430d861a0ee24f4c48f060e140c25749e78246279618984ae93c70c2c19b49e18c4a1a3a4efc5690bb527762ca89d693b70ccc4ecc0090675275e2ac85da93ab164c24984ce93a7112c4e8c3a90791273e184833c939b0e9c1dc49cb86160cf24e4c1df00a5271e2ab89c5892212aa4e1c56311c525c63218970878f0f1c19a49c186020ee24dfc27d0ce926f60fa81e100a526ee1ce8052937315a41a749b78c2e18c2393c06f034e014a35ac6b50e4e0d1a4dac60b090a126a4d9c24508061a524d8c6350cb526be29085a9036606b412149898cf219d42ac8569131126b63208236935722743518896935316740ef85e28e771e0c39d494d8d4625324d3c09f056609124cdc1691335269618384aa934718ac10d49a186360f4a4cfc729068d2676136824493370ac41214999849a20ea4cbc6250435265615b82b900a5264e22886230d1d264621d898f874a0eea4adc2a112b5260622286828f33091412380d313011b1636287990d0526361c78480931719144c4c647069d261e360849e930b248c3c64935855a0abc0294757926a1d5a4c1c29f043526060d580528f23123c25546e18f221b824bfc5330bbd25f62b184ac92f7046c0f3815a92f30da41b3867092ef186430d87d506361f3a4bac285040d25ce321867092e3166434646c18ea618c4360878492df193c124496d8636189c1e7496b8c6a153c32d49698e360b4a4b3c63b0cb9259610d89638bf6091237fc17f0dfe196a4b0c7750f29257e18384ae893f121426f849e92bb0aac312868c92b70a8c02948d5826a23524acc1a501a6014a46ac2a7042d1b8e36186e28dff1e543ba86fe8e9f23543a7495783ba014a4aac76f12a71e443a74951854a09124a7c25f04a620ea4a6c56b0ce5252e18384b0920f182c48349498c460f32483c4ed0c6223d4168471b8e36241c31849478636135236fc78b0dbd25162b886728df71e2c37d494389ca18c24a0c87b00a524fe1cc84808ea31e0c3a848498d32212237ec7670df924f60f885e2925b17a42f3892d059524ee48982ce9273023410d493781b6029249ac79b0ed924ce02583470d9e1e2c39449318432087406e808c925f0e9417a83bc925710bc1dd4927887619d2490c6430ce5246e21683ba8cd323fc16941ff83fe182443a4665810a082a28bc78f0edd083e491876c83ff07fc332820f107e09f4492420f841e21dc3e386990a2d083e33281ff0c1a21a4107892712360c4c259420f8f8e083c43986a30a2f0fa443644a9824e081a107c60d10d207fc3e384a901d61f9c1438083124e083a254c7c7044e07fc332892b0bd2179c25481210a0a21c42c286810f321b1438982cd0496081a254c60d10d20afc33d85ad0d6210b43e381ff0cca145c24783df10d60e9431383b9095224843348206925b244c340492b852620b413889249227244c3cc475b8f061d6a494c313077d249e0958664924b04ac10349238f361e6248ac22305a114be3c1879e892b14bc24a4867840e199e008820883ff07fc332c60b10dd129e3c18780894b0c4c2584201891e141426841ff90ce1f1c3068869040207fc31589108403180430186450c8e1994333834f061a12c410083be83ff245430688690f8e219c25389210c0a124425288ed077e07fc33b49218c1a21a430383a51221245e07582d2922b18344348867122e129c48a88ed092212ac1d98606922b1834434867703fe07f425686050775129e30688690aba245433584a7010a083248fc4410cfd245e30086450c8e245a48ec3a50799246e3358206923304e410c84d509ae124c0d985a8922f19941a7830d09552456433860910ea15bc1a783a70c0d244e3cd871280d3159c0f6819100d21792488c3df10d5243e1d283c8921b106432e47778eee17e2485c0830419242620486588daf1c9435fc04b0d7e1b5a483c6c30f0d24162b381270959240e0b8818c92030b3447fc7150f1f1e443c7406d824201b247ec39f08f923ee11982e491f31e6c3ab406d8a1e07cc0ad806d0bc923de16688f58f0223ce3c187168d77000c02586b70f161b3a35cc0030d761ae2478c7750ea523be361871a91db109421b834e91d70af402948e9884210c41a748e78ac6048c25648e580060d1c35c877b0e55238e13e867291c30d3421f48df8c76196a46ec6250d15236e32d88d98c62235e3c788d58f221dfa381c6cd0f121c0a11fc273047e0632469c10501fe014a468c11f040d233e1ec83e90f9d23361ec83e710d62254465c3070771232627684df1179) (q (ReplayFast.packedGroup 6 0x2ca614387ba964f0a4c3a04b25845a0822459c69b0d4e22ca424c84910a52c8e1ba837b0b812c8607382910599220644086a311112c7e0de828f05952c762b8867696371d0c2244b19818603143414b0986f60de433f44478c82111c5844b178c820a642c48680900320041a74b1585261a0a589c29315d12c4615489bc961f1104586c5850c3a19fa29ac535090e126a585c5810a6a16f2584c29b0d0529b61818a6c90cf08b44334b078606140c2554b058076240a581c58515d22c0610785bc959b00fc5664aff8c8a157433b4afd8526286a57dc57f0d192be614386749087210c1a74af195e20f3a57bc295052e1b4230fc6410526187a57ac11709352bce29085a692ab25542de4af18116116c1e44aef861612ca576c8a5022e207a575c24b04112ba63208adc95cf069c2d34ae58afe16f2571c64105260b2c4898adc95c30e1423e4adf896a04f24c0c12b0959187e30f898095bb18742c2868095b7121425d4ad98ad619e256bc443088e24ca56ac02309fa0522569c07f04192b4601e80bc838b0714017817e905f20bc56544ef8a8a13ba567c04b0ed2163a566c07f01792b2e33a86790c8a191c2ba834e95930c6c2678ac78c0a0f223a0c1c30e812b1649186808d771d1c224415f82be1aea550c1c70b852a0602681f894e3045c0a4499f8c42167c267496f8c060eea4a8c1c10a6e24ca3a5c6350efa1e1c3bf892311de1e3c53082cd0596197406283ef0892018435f874a9233167c24985309147233c45183df0fa124461ec88ac90ef1f6c1f5887690db21b448887c690db0f6c1f587ce8f371e2c3e883eb10d91e2e1f4878987ce1f1a3c1c4910c0d1dee15a896e878f0f1c23c414f88f611e41cc86ac829b05340a782188ef30db41b483be8eeb0ad43b9c64f0485009e01380748ec3193c4a8475f92b6014c04f82408ebb198c32d840f083618dc39544d78c060ef2269c4d30bfa135a3a4c87b02d60d3a388c62912310c861bf8320863b0dfc18e431f86fe0c7a18cc37705e20c62386c7110e191bc638886f08d971c4436543478e920d1a025c74900951c863a487208ddf1dec37747238ef61c8a38ec78b133d000e3c580028d9b1e2436646eb8f121baa36ec7890db91be638e86f88e031c7438045f98f0617e239ec7750ee51cbe3ba875c8dab1e6c36a43f58f360fd22fcc7790bf1147e3b0851e8dab1d7c28f43f58e7a0fd21a3c72f068d012e36a804a8d9b1b3402546d18da2012a48cc22f123129a65388a80935f1824550472986f61ca21c1c383135d26ce32989b2919b0f844664a658c1229ba277c61309dd04de310813693bb1a5c4ee49b589be26d224fc60b093d04ce00d81328263006c09842ff85de0bfa2c7c37b0b1d16461bd859088930de422442fd85de0bf2012c01700490c6600e8318871b0dd41c64089803202224f5c38314d11ade15a86b68e4f0e0c39343a1870227aa1bec37d0741169e1c185a688b70e0422d45a5870616922d4c3830b5111761c0845c8b570e0c2d549ef835a2992059c0b313dd2b0e155869f05d52b062c28abf890a12e255ec6a11577114423d47818c4e0c6c26746d38da6012a35bc6250c9e1a52001c6b7000514be3c0852f0d012ae627a84fb116d1c2638e87088e0f1e6c383495980de256255bc5f709351b1622086c48eef1e6c3bb476583da076c0294729868e163c394878b0ec92ad6491877c95670f5c1f287ce956318ac045821a955f0fec1fb868e955b2a0c4754aab8b3a1782554c4fb136d2a9e1398aa58ca205ac1214aa38b2a1a32550c635153f26dc46b8658953b0d841b685e09537159c2594a998ca2149c1214a97814a091254ac69f0b321772372c04b0d9a1e2437243d18b3e1a321e5c3cb0bfe0f42549c6350cb91ba63c586e88ecf189c18d83d08da71d9c3694a918d2a168c0294a8f8a661962546c3e107ca1f42545c56d0bc12a2628385990bc52a1e053843e950b16542ad85e094ef0c5453b4a83826a0862540c5e30bca0db4290834e94ff15fc3404a7d87f20fdc1e44a7b827227e43e94a0d8c2e283248fc57f123d29e615482a700a529de17a833294eb0f5c4524a7394e613fc274880894e71ff4275887092af07bc4ab48eb8c4a1a4434783830a56086409c85a68d270aec47546918d2617ec34848e186962382538c38306fa178a535c7d514d61f1a09bc1370b461342537c4fb0c6129b628684aa94d704e44fc4a5b891e296a534c48f092216aa533c62b0c0d2996296816e94c700b40ac4a618c6a1a0a38fc77b0e3d297e3c087830ee11b1e3bd86c694bb0ad43464a5b8c42166426748d584622352379c8f90de5296631d8a57882a197252ac23304091cc6398834694a70e941de4a5184da0832527c5330ced29362ff83b8949710bc1e04a4984a2237a523c27b040929163a9849a948709bc1034a1385f2284a520c65b147f145c2e1496183d2076402947038e06012a3a9c9610ea528f613c82069317183c476c5410cb50c3e32188930c8a28bc45088ed1316180c18783b88db708bc10546c38d861b6a367c6cf0095280e1c88a03077d28ee24284b69473047c1054a378106082251ac07f041128ce146812d043128c602587330f121b32517c643140d28b61c885e4945704e410c4a298236285a333c27d0cce289e11682068ccf08b413e8666944b) (ReplayFast.packedGroup 6 0x248c5b487d712ee08843e583e3151a18b455987c70d4218ac3ed8b5b05c6086c10c8b61036a068c52081f9070a01ac1e38013002a08125b4c6a915192d6e1468a790d060e6c2208478968b18ec304877f0f1e060c32e84190f762a4613d88668307092c12a82570f761efc3e5807f03051d8e30487c3044a1d8c4bbc7cb0c620f8c5468ab30c2a185c30c87c70fb61f544bb8451079211e41e586030736022c3498a908ec71f0c12882250f921e943e2863b0c121df43c3877f124623bc3c78b1f0cb61974208835d081a1f443b187d70d3a1f6c30b8293168a0b34165851b1632073c49947638f86094431d86090efe1e3c32e84190f76196c2a485410f7e2da43e94447836e111c1f2889d0ec61aa450847638c1208a43b1877f0f1e1e1c477877d124621e442b87ad0c7621141288b1f16422d9432d865d0d7e0d745ad873108160fbc44b869d1142185c1498a6096b72114128863b0c121d8c3bf878f0cb619743be89230a7e146c29d881d168a226409388a10d3a225c20a8b5b0fd51d8e31883e90c2e225c34e88a08aab15541a387628307060c05e4b6985062cea5b3c7b910c624ca5b2c1cf01e60b4a5a2c61705261a02223c1b7088e0f944228b650c7618241148b670efe1e3c32d8549103a150444c827916892d9e4db83e911421a8444b4183807208b453c818296cb092c433884496c70fac4344b6185c62ac44b0472d8e5a10724cbc2ab132d291e13d82790fbd060e523818305c52d7e20b85470cb12d1611689248227122408944478b5a08a431d86090caa0afc0e882510d661ab41f287ad10ae21e41f583df10d22254311845108f20e1452085330a9215042a38537103a22640938b5d1136186453287870f0a23bc39e82d305962d1458f85c101e603ac14689330afe1fac34a83ed0c960a0c2234b5d891e140c2564b5b85062b4a5acc88310b61ec449941b7836e2d4a5abc8f505952d561d4860696a7200c5a8c3e50f79268631389a0962308b41768b1105cd2d3e155822d05cd2d360058190836f06dc5a5c7d916930f9444f4b478292043c0a34b458522039c1684b438266051a5a0c03f06e5160e2c185bc967f186425b4b3d8c4a08b415582189677049c5694acb83f61ae2518c5bd0b860674447ca31071915e6447834e8717049456941b78af220c43e681b7071613d427f84eb09f62264434889b113a2cd42b1848f0c8a191c5838b3887171f34565838a965f22741f583e910d224fc44b4acb9596190430b822904fa0a14422881d05262c9c1f48713112e248c23d8ad588821a0a565c8a107d2289644b83df08f6114444a438b8cf20e2c44e85690ab22ce4323867487171f341c586410c2e19e4299822910f221ec3d6867515961914323881d1672071c1a88a250ade2264305811707d226dc44b877d0f0e1dfc23e89230df2254c2208b1702922b54250868300420bf414d8b3c87170c3c33a41b7845220c40db84db09ea13fc27584fb113221a444d889d1356158c2478b070d4a1a5c42288a1052603d430b86410716092c16687131246187c340889515af15fc3c0438b95fe19dc3238b38836f20c40db8b2b0b5a092c56b88a10c82185c114827d050a2114598881d05262b8c593838b11361c4c2a2892311320fac1ef8681091e21a444a857f0a061e02566c0f5059906de4188ad7036e2b34595c3e913552b3633b86450c8e2ce430088a110622cac40e8b3b038e16b44508229049a0e2c571854515992cae33b86450c8e180459d8b390c2e08a4418829303a2111c3f5824f01d62b8c4838acd91360fac44c8b0710d1111e5668b38836f2b5c45082290a6606dc44c85710ac6207444e8b3b0717071c3208617057e0a4c59386b10e261c64491873d165506de2998ad71142185c11488790f5a182c318877d0f0e1dfc3c2892311de1be44a9873d165e20745938117108a06dc25086a70d4a225c44e8447038e170c56a838707160bf459ec71f0da12cbe56b88a10a6615ac44e8b2f167721143538a10967321ec1a74b2f8c2e08a430586310efa248c3c2873d0c820afc14981d10d622cae34185c308820e1423c4ad78d3228461f488968af32cac1f2857909ea13fc27584fb16721f4c3e387d50fae18042fd8569160d15e63e08b3d0af22cec30b860d0c621e1c477827d050a1f0c59387be8af31f0459e85790442089450887c28af319e430b87cb0c1a18c43be87870f0a248c47786f90e7a19d456587bf164e1f0c2fd83510ad215bc3eb87d3038e045c58585788bf7191c32287cb069d15e63e58acb0f7e06dc33a86450bf619e429986410f921e943e285ad038e15e42e18149165e289402f868308822b5c23e87d0967b2cdc3ed4b3b844a09f43e14b3989ea13ec3e98b350fad2cde5468abb15652cd62b18670910b26e444241b78c820a640db8681033a050a4dcc5630ade222e445834e910b22dc44289b896670e6423e4b31838e07444094b2b96562cc2089c11309352cc61f287c096570f945958b30942328445924b318f861a9c5464b2f851a08b410c8207025a04440a14b2b96561f5c3518a8c965b093c07882cc96572cac1498225057e190430b867b0c1a16b427d81d10d6218c43be87870f0a248c477873d16261a0c16587d50882092c1f18ab308f21f1c18d8627070a0f242e18603149d2cae3ed86991519))) (q (q (ReplayFast.packedGroup 6 0x29b62b28a6c97bb141c5ee49b98ac62f7a459c55d1371212645988489233192c48c499f8926267a40dc81b069d2b461398ad09127224c1a74c2582d6091a611c3070779251e3a986608307088c0c1437d86be0df2150c2a102de091a2dfc06300c216fa36bc5fd095907be0f78bf4888b0a7c10c41dd8c562fca0acc62902b207bc0ee8c1a82b304e42858159128d110e22284430dad05662fe81390a160562610c78f0cb1271618385111389307e2ae8672983b152445c4c1b94f22ac40294c19826a0ac410c4c17800a056a5fbcbf70fb1087610e80dd04311fbe03f87ee94bb193c52e47578eae16ea509c61314250f4e34a821507a530561de83bb05ea102424c8c138ea6197a59bc13505760862331c541166e2ffa32fc6630bd2197a4f1c02b13c530462a489b082b308640ac802d14f1247e18d8781123e0f222c6c61d052a16343404c0f8056048c0ad4c0d8c1e15045b54bc18c1e2f02605c64904e20912604c25b12d5301e42281cb1039301613d8b24978315045e08bfe98070a7c1724c01855a16743464bff8c1e15045fec48509ba126a5fdc61d158128f63088a3c97f314842d54bf78f1e25aa5fac02d02b52fce06b808c97e31134326868e958b18d430e858513622dac3c682c51589055e0a9806b02ad2fbe31a8a5697db20f412b87f2943f19343118b5486e30dc450f4beb8d3e0aac1724be98c6e14ec32d4a45948a25aa5f2c62117c92eee2078bba97cf235c4d84be58b460ab43464be38dde1b425f0c623079125c634b862112e12f7e280879092ef14044bb41878322061c2ad817081fb040c07e4bdd8b26124c3c04bdb83e208cc0a94bd98b26124c2684bd7845e234207ec0fd00a52f5611982e297a70e642f14bd18496288a4ddca89179a26ea02ec05d00be170a5e7c2ab0c4a0b9c1728bb70e4d296e2808a5a979b1664310868b01c21a325e5c61909d618c2001c0030dda04c25e4c00504152f1e0f385dc978b18dc29f865a978720442a7883497831d4c4d8492b810624aa580cb010d012dde2a08b76977f0a0c4854bbd95ba16145804bbb8c7219725dcc1cf01ee0b4a5dbc0d104352e7e08180fd14f22e7a51fca3f0cc52ed624c85f30cb12ece14a829712652ec629b8bb092a307044a88933176318dc32d4baf86120f025d6c5890b0224ca5d5c92314c12b0626e8ac09753102432e4ba7866a0bd424c4ba58b0a2daa5d1c279144d2e8612d82ca973f25841724b9d8cee18042564975823e054a364c11b12e900ce36686c900652e6e1d2894097330a540e082d0972f044c0b24b95874a0ee25c9c4930c0d2e4621283ba834f17942ed81a70b552e3e2f285db034e27aa5c6c5450b7920be4178810922b03d448a47578eae12da5c5c1b30b4d2e2600a84aa970f09f45114b85874a181a4c4c5630ce6262430084aa97070d9c2594b818e2e0b225bfc015078123ce47982d296fb048436d497d8a1e25f25bdc0e9059906be0d781b10d192de60d4816e939307cc4e44b7792aa1262395c11b04da081a36bc3190e461caa097c4b9096e04bc36b831895170e6419e49418772004c1dd453d8a7a25020f6c1ed072e2a2a5bac30716e212ba5b9c451121d2dc630283bc96df19a433147e184f61f825b6c67f041e16ea2d0c5a10d192dae4d88b698a2e16f25adc28314692d1649f854f166f23c43ca865a9667196c28b85ba965f07ac13c82ec927f153c57a46c5824e2a6a223c549038e29020fbc07f0fe1060e0e88916829f111c0db863b030613ec27584ff09ea136c32a86c50f9a2264434889b113a123c482814f07d207dc44b414f8452053c50846c5830613ec27584ff09ea136c0db83e50fa61f1c3ea87d7091e24143df86c507c21f440fbc6a9127d053e40e884503ee228430b8b2705261c4c4918ad5029d07de34e81f7166615942ab844d16712af619685da8d8b1b1449f8a8c93e30a3434846c58f86089431d865513e21f6c3578617164e0a4c1cc87130d8a11e24f8c69d151926362bf867e83ef1884247859909a2176c2ee839f034607da4bbc48f1209060e0c184469283121c57a4411807202f20c1c1b7030625043e687cb08220f8c5468ab3090211ec3e384530736014c116862b14f208640d182ea88231f3431d86090f86089412889770efa1dfc491878f0cba10443e88b3708f61f6c2208617162925060c181b707ca27c459782290c7618241f583e907be21a444b8895131a120423d8abd07361104229844b1142250459c8617136e1df4491867f0afe161444d862909260c6c09d84d893e30f940c181b7108a2cbc12882290c7607445a2889913e214cc2a4881d024e0fac1f483df10d2225c44a8b5d08f6114444d8ae3114127c630489f0968b18242a089f193e2290444b838509012cfe0ce8197028528f631d82571219160e0cb8728837f06fc2c147e58b2a192c34547a786f60ddc241848f167e221a3b1c12b041918b63d387e51265060e0c184478f820f9441843c7838603d416942d9837a0a541654183836e111c3e687630c7618245a2897704422da43eb818305b215042a487d30f7e0b860938a3c85b318245b487d712ee08843e5865b0f2a1cf431682e105b209e43df81c7148216f41c283e3151a2acc3e386a10c562ac43ed821b043216143ea813b00a600a403a800f078d18b6304865b0f1a) (ReplayFast.packedGroup 6 0x19241388c0b0ce619d461e83fd15320d3a69fc57f0bbd34ee2b7867698b32f1462c4d238c9209dc69147038e3e0bf20eac70303a932de3248d3b196d33fe21e8cfe9a7b12442564d3b887a34e62ba86769a6f18a409c82009a6b0fa4699ca8d0f9927a609589e89a6318243ce878f152610241dd4d2d8ad234b2660c49119812e461d38b9091cf142424788e69477137c51d4d2f81e209641664d2d8ab20d3a250cd150415127624e85eb094134961218d25048d34ae078825d059934a641382511021349e27a86309a4b03640524d238cea30f433984291a43156459c4d1f824a294268ec4251971346e0e18259059534660e18ba080c7018c3724d178ae2335217cc2f9093d345600a83bc9a27183430588989a23144c68846f38de612f2688c39d0675343e0e88ae299df00541054ced85b233b41668cef05a524fe24284e3127d3436183850d0665342e13882069a130f6444a4d0784b233c2682c6490c0d340e16682cb00c206e43724d018c12182c45c4cff88520d3a67ec56719f71d940c84cd58c92335267cc2cb059a073c372405b80b61b9267bc43d112533d62b1850d095929fe3208a7e827b087c12181a9027933ce304825d17762f14678873101ca03bc35f4cf1844a070c1694cef839e2bda676c0e501de1b42675c275163930be4dc8563002a2872489c6490ce51ca661787290cfd187e1498b2d1226187a674c8ef0595269e67489a700a533a6314813b0562087a673c64517253396041899099c7168c15d8694991f323c1a74be380362f8a670c55f09610f4632583d099bf07d42f24cdd8c9a115c34a4cdb862604a42584bc78a122f1a66cc64d08ae1a2a66bc28d0599295e18184ae8cd303c43348a5699ab09d43394cd38ac20d3a668c3090779333e2ed80730bb93336029869315612da65b4865a88df177423785de8b07146c2c14bd38a262f4a665c6430d321a2a664c3e516c532b620f8cac998f14242cc84d2998b167c24984d899870ad44c94cc18aba12c265fc6190c36229a65ec64b0f0532ee34b8674997310dc1a74cb5996a22dc2798872996f02841a74cb589f213b44374cb384ee0912658c437195f10944494cad88560d3a653c431194d32ae27f84f510dd32a621b8ca78ade25ca652c307091e140c4dc89a5115222cc1d284251195328e2cc85070bb5328604083c085130a2458e4c9f89fe13ec4394c9d8d2e2cd264dc6930d1e1a3422c859d00a523b62f785e711d92f3e5e7895c9933225c21a87ea992f0a343474c9584220f2a52bc5ef0bce295a1bfc3a5119505661bf815892af0dfc4ab4c1b86fe306a13fc37f04fd26ee1bf89ba81fb0dfc07e498986fe26224e4c37f13912d861bf8b6096230dfc588434f86fe0d3a4b0c37f12c11d7e1bf875e94f30dfc53c495986fe2562349c37f0d2526561bf8994926b0dfc49a476586fe1d924dec37f137923a61bf88e88f330dfc3cc495b86fe256a388c37f0e21014e1bf805291a70dfc4694c93891e159c4d24c918ae60642647c029060a0e4c19e40098a0a0022493c277124d32362a08b328013123c0044c158926194460a4c898be2179c6444c8b89e2126a644c54509e22bd2643c50707320cca109c9f904261d9a578c31b190e243c57884010c0d321e302831b121e2bc41fb8be8990b08bc3644c8382e20622640c6ef15ed279e247850513cd31fe08d807f18fb08bc1024c7b80fe2efa63cc1cb0a922daa63bc61911b531d62a3865e98e701fc01e80ba98e307441654c6f8a8e106c32f4c6d8a92196a635c25d03050a86150824483bb08640ee821698d3029c0524be397c604ca49dc93b15d1319e0928ba298cb096c5a24c63894e18c2630c62b0431317e32482710ce530161388208977f049c5284a55824a2efa43dc11f14a91f2e08d8a5486ff0dfc3e54381810630121bfc37f07020f7c1f2887a98bb23fc5d0487f86120cca43dc87f10f6316e315890e98b307244994c578c16137c36089b498ab089c1654c538a1e04845ed4bd784e22f5a628c221040d313e11682e493db08944f68bca989b096c5d088ff12d5312e55c880a9893297c2de4bfd8c22183c44c495592aa2ff2623c0e305a1311640184f51131310e2a089ae97cf2f9c4db49278c92249a620cc41188622d427388b69887138c27888bc9883201c40584dd101130fe1848081077930f6339836d0ce930ee2f385ef0cb530e627d8751094e126c2f88a648ee70a943b949558b0a255261bc5e306c61772607c50d181d30d60938bbe9867183c2a781170dfd30c63a889b4985f1a0c0cf867e985b18043474aa38c962a8a615c557095930a632980a104891b662ac867281131b4c36c808888271534209865e970315942ab85788dcb1b9407c4a718dee2e0227bc4f714e1309e2b6855b0af130560b5855b0b2614c2607c605095528c600d8a3088870bc42214bb78c4a2eda48dc3a5123525460e9895094632c8c5184b9f8c1e305248fc627123d09fe13f8b9e975b0dec5d64b458c1e2d120acc23102b1110e1bc84428cc7183c3314be98c0a25025b3c89116cd18b63f4862c95e318ac578475f84d21d7a52cc25714b12ede15e8bb6927f183c49f4b5f8c222d7a5b2c22316c9284e3078be889c3138450949e38a22278a600c511181d2f7e34f8c00966f189459b4a1d891e2872583c48f160d)) (q (ReplayFast.packedGroup 6 0x1cec3f746f38c6a184453f825d0e221e343cb8793124623bc2538681059616dc31846ed82320a4c37686e90c2229fc318877f0f1e1cec53d861114fe1bcc3184a7b84961fbe3dd8c7f0f7d1bce308877f0f1e1cec53f87ef1ad91bb608c86350c2229fc3888793094e18c4374c4e509da16e61f187d5156629ec3e345af881a16bc16582cd12a216e46208b188b5f1c4c38b8923094e1a042d7863082330f9408c87d884c71ba42a1854504c51ba62f98af50b8612641a982628233046436ac3e50fad083e3be8787124623bc606868282330f943de86350c221bcc53f8a8d03a21b5453284fb0f0e1dfc10788ef0df21e3c388873b023235ac16541f783ee20da08cc6110e7618d4388849708be35ac14b82950c6a184439d871103a20b4c02d814702922d1c09986ed0dd2046202dc01700b51fbe3dd87bf1ac22cea36ac6110de629fc55c8d6d04a218d453f8a650efe1e3c5af86110e761c443c2873d12a61e1c37c88ef0efa248c0e88ab9041e19ec15f86ad151a1b5434182d10882038c57085410fde20d2570c9af0b86102457046d583a21f4c585829503a218d43088541135e0bbc08985c3081a1cc43788133028e005c02f86d49adb18d446d85410fa51bce1f286f29593094468746f38fb22b243eb87bd0b0a18d43088a7f151a117c27381d10de62b6c10786310efa1e1c3bf8785124623bc3c7873d15ba163438885c1052e018c1698d6b84961efc59d87ba95930f945644c638c22105c2a68658933b04f45f9899c9883318c3cf4ac98fb229fc30887d7096a31042c287bd03a22b225e0c3d70f9d2b263e986310a823122560c56b19a9070626e85850a8218d44d88bc10dbe2ccc3c681d303820dd447c892315821a0400d810f159135a63228647069d359e2b4834e99a7334c40b4d658c9209c43398675187a15646aec421069d2536142856b129a19e467cc4310bf5280607f80150eca2802640c7ed18f6207a0fbc1f710451b9606286e496872d1c5a14c798f1a1e5c49188ef181a2982628c5b305951fbe41087ef1a3d0bbe17782f309312e5e31a878d0f2e248c477868114c20b2c1668589018a074c37246d5852a0a5c36786fb052607445d98bad1616121c3b6876f0daa254c5cb4c1180fe347a447c0210046223a107cb09041e2c8a379c01d002e006c379814683ef07dc68f4c0d85b20b340628cf897eb12146324adb84b631e2564cc81026129fe113802a92770a4c127893a94ef144c4e4897b026a054a4bdc51313922fd4029472f82421cba4bac62715911cbe351872e92ab072c5c648e984b203bc474490d8bfa14c2474c1c9059d1cee12d8c108e23184412e890c85e30bc417984b68057088433d82250f7a00ac3ea87110d9318a409c821d0a1225d2015c73b0fb208943de8a8d0d921f5c351802b0fa60484397c56311d225f2015ca8d0e761f6436487d70d46088411287bd0c1a004426f848507c61f1c2898399156629dc096802b06762a2c18a82f509761d643ad89530f3e127c24c81110a66355453f85da8d93088411287bd0fb21b243df860d00222a3422f84e50b0a072c4aa87d302423554103864115d209341438bbd0f461e843dd85330a9623bc397873d059e170407783d707c61f1c1c685110e6e12b43918483063212da4aac1cb044215145de89550c8204446aa473b844a1ef4110873b0faa04e44bd87d70a122a5e53b8ab292f719ec2d6871187c61f1c285871106362aca39dc2250f7a088439d87d7074718345468cfd15660f8c3e3851312f61f4c09083a3041525ee2898a7709be25ea53bc62b043a25d64e4897492f70e64289812d14ee153c3df802b12f529de24289b10f1a1e4c47c8751097629dc24c473b8c6a183400884e515ba1e743c78635044233f4562865d0a92106439d4a2b881a197239dc7bf16b61eea36fc58509ba30321d8c34d0ca22a5a04ec5491749004604e82930762004408f82250fed00461108011180a089408f880c8c5f1f043ec801118090ec604e829307610fce08b854512a90ec63e087d904e23142162c96b0a9e1d4c4da42c1890a138c57a409d8c6a18446ae82c105260a3411087c1058a09bc3dd84190cba1e4c3a8809d022208943de81210fa6153c4da87d505ff18a451542c7804a051204ec2c10c2218d414987c11aba0b1413787bb083219743c9873b0f2e1b8c3c688f90442027403e820a813b08943de87c90f4a0b041638297052a0a4c1468221015e02ac018802f15ee1b3c38f87230dbe02741d8862f07ae2acc1f1862b05fe0c6410c812d02722b6c3ea43a3800a004c545409d87e60e8c04e42c585261f0416082c5051a08846288111044a1ef409087d312d6153c3cb87930e021d440be89b502ba1f54120813903b9358e11287bc9ac31f0413687be9abf047c09287f49abb088414987c10f7e089439587bc9ab732143df4d59814220026abc22f101935566aa8d0b044e1f026aac2270fb112a61378a34811309b425440198032022267ec25d0f7601fc5754129825233f26a9c5670bc925fe2bf897e9aa3261432c4d4f804613fc0a44d4d84e2234269dc1ad120510f621e8d3a9a9708744e481509a930db40c8482f8c56087a31fc649048518f633a8649105d098e320863d0c7e098c38687309a8f070c27b4d45835a16aa6a1c07f0f75350614682930f82) (ReplayFast.packedGroup 6 0xb0a66ec7d90c6a185c2a78bf711b62c6e1c184f5045e1ef2394cb090e3a2c6c3944a018f821efc3dd86f100fe00fc553856d140202f266cc7cd198b0f8c3e342c38c2e04643ec87d505861ef25fbc61709be18c45fb877e8023185c00887cc9497020c1848a4a997718ac6824cb7810a3342659c3a71281329e2168c9b810a2eba649c64904e219da5a6c1b5169931f604283bc96eb1444090808516e931de0428d1e98e701fc3b14339860e0ce4003800516e9316631a898a95b309bc13687de89ef008c27b45278a4e091a27bc24d09ed29c61428ad889ef070c53884f698af1594259458393622a4c1ae83ef0b053146205853e948704841178a42989b0484623c22f0cc914fe2a9853f0e6131063288782985701fc137876297eb08bc57048f3822e23ca5adc56509552d0632986068917146c24584b691e7070c4794209810a082251bc26f146d26164c28c0895c3021451c4ad78a9a2eca553c3950ada2d02522c60f0a9e291254bc49118552a363248cea946b1a8c59a49a3839e2bd2447c48f0a022e2450e476b8c060c4c1dc46f184e62a9c614834e8dcb15a42fd44e384a2096c3e08bbf0f7d12a60e18c4c8383183c30e81c08747138c5fa43838c2e04643ea87d907061ef42848139152d0e0e31a87c90f4a185c546845f14fe183416187bb07061f4c280848f12ee33f43df8a3504de1f041498b27041e1c4c5af892309fe2acc3408ad70f8d0e0e3dd861709ea18c43bf878f18122d6c3df42c38c6a18a430b8a8d14fe1c443c983e31566129c3e38b5f0a0e0e6418d8bdd09ea0ccc4e9834f06221f4a131c4e909be21ba00ec01d003612ea063c61702321f6406387bd0c2e0e8a063c61714fe18345e58cfd0c6a1dfc3c787110f761f243d28a8d08be29fc107829309521f0203cc6f10ed500660638079003100961f28024836f08bc17f4123845e268a031c11b14a1017e0958cc100260832012c617151a117c2d6802515c229fc1d5860d00be018c3dd843502460e0c31841238f8219043e487a50caa1df43c3892311de2c5c3418123036e09346ad41b7859a0b2c03086e482471ef40db81d1188d018e1c1805f0f82093c30685ad004a2b8453f89b705861e1c0e88ce880bf16b45708a8d0cf6048c03184db09ca13b402f835080c716b457081230f7600941318062837306e4447401786ea005a1f9c1c707e5309e2a08c26911f096c62c4017802e223a1f9c4e307e5236e30488da9873182463b4be78c122f9a613c609187127d630789f4981b1a8c6b2494d8d4625325cec2211aa919a612e8668972f189464d49ed8c1227b20a7c13f029d249e4938d229703186462b4b5f8c1218c25aac02d1a212d1e3218cba968718946714b0b850631ca53dc50119251f7622f8d348f9704fc53946e98d32329a366c62319b918be3118cd887a318841e844ef8c42331221ec2790f950f562b58c2684ef158c5c04263845e01fc60240638c9229fc546845f0f761ef4306843504ee0744318877d0f0e1dfc3c2892311de254c39e82cb05a218343dd87c90f8a1e9432a86770a6616f42e185850b12018c3ea8b190c52098c1eb87d30f9e10f457f848f16aa0d3a091c12307071ba41a8c4fb0f79048e570802502461ef416182591ab50b0e3de8a7f0c1a18c43c388ef0596072c6ad412394fe183431887850e7a1e1c47780a70c9208d454681d11a360b446b087bf01c60f5c3e7812308421b340b58d24824719dc29985750ac2170c1a78385089611e2012c62f004a0f54570405f8c921eec53d87d3086a09dc1c181231739009614987c1004a18341468ae114fe2a343ee86310f0e1dfc3c286f912a61cf458582c3051a092c14b8649048a117c3dd87bd086a30a433b85331532170c65b834f0f7e0d442b787d3022e050c0a484ef00be28c2585ca7f0c1a2a34570828d004a1f7431887870df22bdc58547dd8c9213ec27687dd100e10d46598277087a2bfc6ac4b0b804a183414b829515c229fc546864908be1f243dd87bd04e210d40e884fb0cee18c429987870f0a23bc39e82d300c6170a57bc01700361ea40e884fb028d00961498ae1004a1f041eac293045e0f52012c0250c5f0a4c3e0402595c219241468a8d0f7a09c4605862f04b21efc552899b004a015436686770aea0d3c05180528d9b10c46ae43b18116014a012c27114fe183427d86310f0a1cf43c386f91a8207443e487a5014e0a5457b83b10d8e1bbc012462f94fe18343de84fb0c621e1439e87870df223bc1388d4103a21f243d280a7052a33b416986c70dde03bc1d8802596860f8c01243d58caa18bc68543b18f921e9414b82950d9a1ccc0e88649051a2a3422f84b50b0a16f42e0853306ae19dc1c68431084211ac19183d5069e0c7c3e783cb01160ec20e9c1d315eb03bc1694ae187ca046608c87d88e9718d43be89230d021e1c477861114fe2a3422f83d70596065c3a5411982321b520ebc1d700a529ee3ea8d370fa504661f281188e77046c63e46f38c5208622d7c78d0f2e248c47786810b6e0b2a297c6350c6216bc29746ed84b6072c4fb873a8b5f18c43c388ef18a2236a08cca8d08be29fc30886ed0de618d43d287c50f9204643e08251172e2a4c5af85af0cb5046608c86ed0de61eec1378a7b09da1f4c0908ad294f71bcc3dd826f14fe1844318877f0f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x109c21c83c7093e020c4cc8c3f14e50f1e312842708720f1c24fcb93069d0f1e21d8d01085e020c1c086250812109c21c8a53049609bc1418c57077a0f1c24f820b044222c43c984a70c6218645e1c8af14570fa43ea48b18cba197c31d8bc2893f020c68a43c785ea22c445c88bf104e28ac24f875511de33bc6ab83c70fb128ae08881171455315e42888131086192c5c987830c0e2134425848309be153c5cf4a53885e228c48580150106294a612c0d10119307660687f904521f0a606c2271ac52e4e3258b9296b719342034abb8242143c0ad4a9b845a0862515cd57041524ae1d2892a942311441d28949157611dc0688a9a8e870f9444f874314220f9434e88d107ca114440e889d0a920afc603860904b608bc59b8ccd009a2d6c32d86330c7620c415a86b7036e169c4f7834d14552d6e30487970f2623bc2538ba1051a06dc44d88fd8c32250a3a1c3e511a20f9450883e5113e08bc59b8ccd009a23f4418863b0c12207412d82bf08a21d0c44e88eb180e15241468c5d0cb523f6312864f056a1a3c346821908ae1b94515474387ca0afc3a188d187be22523a1c22f166e18942288ccd0fca30343a1828b11a11d0e082874316b623f2606c64f19852fde1d3834e97a7157c69e4b5b88462ce25abc54111312c6e0428a509613055c0eb815295a30c4c5ad4aa78272331a54dc07102152a3e1b6857a94870d543964a358c8632724cec1cb12aa30742de4993856a189434e89930d1a16644ce40bb8176019c05c4a2b8ef6090c13780a491ff23fc32f4a018a822dba4e9c8170aea334a459c39d1409221645988850ab222da4ccc22f147125fe15a8218813707ec04d49798aca14342ed49019202196a4a6c2870ce524de4bc856f0f21234e3b88954911f0ffc30348598a5a06b42d347ef89e2045c0a146f190fa1bc23d7c7650bc11d2e325864d069d1d0e469843311f91cbe0938188878f088c1e34729880624da378c8590f5e24ca372c52d16f1105e2938a131266105c2a6865e8a4f184429346c9882e31d2293c6391455138e5848635111911be1178a768587194429341798ca2309208cc03d024a33ea063cd2904b6266205fc56318bd00ae01280111a661f5c015824b008a158c351867919f219ca022c7d909c609746a1402b804a1f5c30b802b002234cc02280bf018e1ef408c81790f0e23bc16581c3129a1efa08cc647084228d2063c045002200943eb872f1a6502fe022802517ed011601287d70f921e9430686170056004469987d90586046455983e30f8e01143de8bcb0faa189c18d8bdd13a6321c181834e808b004401287d7008a1efc2b38d330c2e183401587c90f8a1e943ec82c302320f8c3e38399156618c426d8635092e04740f38a9b0d92177c18188ef0afe0b3434080e30f3a1e3c4d88a930812103420b84790aaa112c28c834e808b185c306802b1a66117c06387c90f8a1e943ec82c302320f5c31a8025017e1ef463c8d19179626c45498bc50e26154c206834712461ca43b48681008a163a05fcd33004a1f5c30b860d00561f243d287d9058604641f187c707322acc31884db0c6a004423780bf13921b2447782cd01c62c64090879d152e1e3c4d88a930a66102425984790606112c1a746c98c6a1e5c3d189b112fe1a02237cd33004a1f5c30b860d0056117c06387c90f4a1f6416183e30f8e0e6455983d70f76004468188ef08dd0b0e06387bb004a1f5c0088d33051a0a4c3e086c90f7e0b0c52187bc88df143c31a87c90f8a117c3cb87a313622a4c5e2846f0a66154c204840d0e3a11e43a180ff0892272469f867e8d931bc42198311154d11be28784410896114c33f89c90afe11bc2dcc5650a5f155c1a743838606315a161c1c305261f0414a8297051a031c3dd87d9004a1f5c3e4860d0c2e00ac0088d3308be09bc61481790f0e1dfc47786f90f1e33c44d8805b0a660b0c275888f0fa90b0e0a4811115a505e63068631179613fc55987d50f8e123c5ee8a6d069d031e008849702f21ef42dc822f018d05e63ec81790f26129c3068617005604fc5e582c2802300443e6423f8c16185c27681cb16ae18c2107c60b0c2e13b429741798c6a1c4205bc6e50cf1004605b80111a661f4c01287d70d46183430b802b181a25343e087bf0c82093411f86310efa1e1c3bf892311de254c34082cb164e15fc0da87bd041e1f540bc8bd30f8d0be628985e282f313840bc82f8847f137c27a87d50f7a083e11786c8816f1f4c3ec87c90f4a183430b802b002202dc3e08251023218c426f8b1a8233185c3a540b78fa60e0c3dd87d90c6a185c08c860d00560044699845f04de083c12d87bf0fde1ef403f84f50c6228043bf82b105661e3c3b288d300a62b4401c8409016e2a3c11f4a018f761efc13782350de210cc500420f87061eec13787d90c6a1f243d2860d0c2e00ac66e87ef0f7a13d410786308707183430b802b070500463e6802500222fde1498d330f8230343eb40119a6600446718d010f9a1f4c14682930f821f641f187c71566185c08c83830f76108c219834f0de22f743df87d504b62fda671c7d31a02004466c8293051a185c3e687c10fb20464674825b04ba338c3df4ce98f9a185c08c82930f820a3466e87bf0706338e3dd86f1060a2a9a1c1c7d90c6a185c3888793094e18c426f8383045e) (ReplayFast.packedGroup 6 0x123c00c4321896a0c822d5c4b50b55145625a8514863f12d418f45018a0200623b0c2650ec1208e2ab85da8e171c2c1304809824e124467047f18d3626fa015c3e500551dee2728c3885471d4c4c5407980f21642134c54111b50826394877a83d318ec151410385da0b9c0f4895a81fb09a43ea810301fa256c10447d585ce0bb40fa895a8f670e7402785130bc62fe445946e988ce33c2332c50d134912862a48aa085871dcc152852d0d210a8e12a8c6c854317f461640b3980a0a8c05982c305410ef620c8c42841307841724095812a08e20fbc2ed05ce0aa44ab40198032229c1ef87d480331f5400c83e511350656116826504110066042801880af153c46d4019874a006411684a08033065400c884d078e1fc402b83bd117e07dc5fa8808877b00643128a2b115e329c18f887116e60f6c45340578032189451588af00ae10b434c86430dd228d4338855d12260d3a02bc8bf189a213400c83c70fe2097440480570f0e23bc04283bd0c0a04ac3ea80eb0306341c45e88230ace129202bc84d101208943048057010a0ef202bc605074a04ac65f80570c610ef618983bc803300640cac89b07ca1f5200cc0850031015e26d895f14e500663ea8a2b115e006445f891b07be229a00cc84d044e230451588af0c120fac1ef8871114e0e9449583bb077a1fc4183825d116a07dc3d980191011007e09586648033144c31a83e511361024217865d0fe21e5c47786c30dc60c241cc888715160ccc00f83210faa0f0c1d280eb077a0b4c166807d032a02bc055809100ae00623d9c8bd119215045f344678c621e1439e877f0f1e15245d888db0cbe170c31c84671485066e32e8c510cb5016e37c88ef0596050c0a480c30336016a360c78f12a6045c63a41f7844a22d427a860b04ba07dc3d988230a9e045c61d86c113e907de12e82250f2e23bc41b81d10faa0fa445783e503ee226a41bc83705a51ece3d9883781d61f523d9c25d116a182c5dd8a1302e6089427a888710ba1ecc41b889b08321c4432f85ef0a9a18c439887870d9623bc37189a305a60b340ca8035126603240564837916a09744c988371785264e11284f50c1607444768968906f08940fbc8bd116a13d430587d501d6284441181f7081220dc3c984a70c6218545068cbf171632b241bc7d501d62844411825d027e182c32e8a930c6618ec460883704da264a508c25d09ea045c683871512a61e3c63a41f7916a13d415f88bd03ee029c6688a0d197e1a745084cd1917a22d430584f503ee097431887870efe23bc3c789a31776334463b883699a322d427a860b0c621dfc3c78a130f0e23bc443885d0f6618ec58f88db0a9a24cc59087d483ef05cc3f8892b010607dc65f863b04a2236c299811893f7254c3c789fa91af235c32f4af5874a3342504c48f14112bbe2888aee935b105456749478c1e251c49f415f8c8208e44d68095012e057a4a3c54f128d06e60dc87d492a32ec45dd8c6f1266254457a45a18c961682674c8211232208a671c84719970f7c3e145518e9e12621adc55102fe0d6c24e4c5d8b3229725c5c4510d3a1f924c4c50d13111f8e13787e295e304445288c5c959f152412f865e8c6f18dc29d86588e3f1c7c39b4a4b8c9e090c42c868c8ed701fc3f545b3873a178a2d7c2930c1209442c141b9930e0afc5f8898703722bc421685af173621b22d7c98715e2329c0dcc7d9130e2bc40dc8a4b0f7506e64c386350c522bc43b586170f921f143d2825d03720a3414981b70f821ef42d78409083e10ac32e834f0f2614642498651094e2b5c303863115521f4c1d984db0fae155c3c845af930e185c578876b03720a3404281b70f7a09743e487c50f4a2e2c1dd8631074a1dfc436878f13d21f4c5098ad68373097431a898715e21dac25a86170f921f143d285830c62136c2d786810f461e74477878f05960b345dd8a93036a0394204841b171606e409f822f0272357c0a945af930e2bc43b586170f8a12d412e85830c6218d43e487a5010a16cc204841f085619741a787970b5e146447782cb059a065c03080e5159d16ce4cc8b8a8b0718d430b877d0f0e1dfc49188ef0f1e298434082cb136216cc2c1476b8c12182c3ec87d3085a123c3b58b8513d221b25c2c62717092bc63cd89870cf6228c31383a515e12fde4c382bf17e32fd460e4b9d983a047c5ce4b8b8f7a136c27a835109fe1f4c3eb87c7091e26942ab856517ee232a4c3c02b0f9925fe312897e8917196c32e835d09161552065c29b0472032c3414913930e2e2c5f8426b84d6244a585cbbb05960b340728950930f113466549198c16137c4c341198506046401e8b0b019e02f211ec91907a208f40d5816c99bb13b43184299853208dc0cc868099a7192433a4ccd89e21d442538c890c61331e3288d24998730ec3184c9d86920d342be47ef838e1fba519c8f912462fec5198adc990f143c6a94c799abe289a56bc4f50c2e18c43bf878f0f0e23bc31a825d13462eec56b88da98eb153c4fa4c5d9096204c08b87f8942b285424e4411850610421e3ca4b078d315e3ec8c3f87be22aa525c92b149621b2529c3df100922c61ef8846893f0fac41f43c791460e941e380830775031e063885110260954415443994262f1441043c7878e0e9421788a2878f10e42138625078e32f41a743c78c4a)) (q (ReplayFast.packedGroup 6 0x944468609068a0d0c19f8049008e010c44089c10d1e1a2c06e81b300a601c4215841f085e0d3c316859f04ba186447b894280e311ec03884769383192c326834f07d610ac4e088649103188c1d2828d0d1e192c326834f0fd310ac4a043cb81c603ac23d842f0fd1009664c884116ba3344012888911020f2c2168cbf18f222441e7c62308a21f921e5cb5d1932210466883cb08a2224463c8b5d19a200944408889074a2e1463685590ce10f2e5ae80251102222464c8cd1079e11ec23b807107320c7c1e580d119f233940854cf996ba0094444888108ee0e6467c4cbf96ba21e62188cbe804b0f3c5ae8cd10b5a009444886430c461a64228868f0d1606cc50e8973085a32ba012cc9910822d74668802519ce21e2682c4310cf1340e1cc85e499fb11443784cfb845a2f3a67cc86507c621e267ac63119df089c3e44ced844233ae5888101021226f453c82e4879f0f3c674cce110c9339e1d2842d128133861f587c8879f18a41e78cd190fa0f7c3e443cf99a2338443c867b06360e941e7890f01be02145c8cb910776116c2164ce1993221041d5802507ca004444488b5891e33d400a88b499a332bc44886430f920fa42168be914b60f7c43e4cc38cea30f465fc421069d326664c827d16ba329c657c87907ca1f22656c4510d15329e6368ca5885a19d264cc6a716bb0fa43e44b0b88ee120406a81090e07014c4de859b0bc513de12e8b0a8533150438140578c6a015a111c6410531032e32080ca8037088c27b40038036000a4fdc60f13f529fe1278b5c8177034c05d41f7846207da31bc60f0c6d25e61c889788f671a7c3d9475d885a3262355c61714fd117e22f86aa8d5f117c357410d88be0432358c45f0d611ace22f86b288b7117c22d447f88fe1d7223cc4790eb911f623e875c88f711ec3ae447788ee1d72240c4810eb90426084875c81ff03fc3ae410182021d72225c44b0eb9108e211875c884310843ae441f883e1d72239c4730eb911d623a875c873f0e7c3ae447188e21d721cdc39b0eb90e661cc875c88db11b43ae446988d21d72229c4530eb9115622a875c889f113c3ae444d889a1d72228c4510eb911ae235875c872b0e543ae442b88561d72219c4330eb910c6218875c871f0e3c3ae469d8d3a1d72217c42f0eb90416082875c886b10d43ae46a98d521d72216c42d0eb91a8e351875c8d331a643ae46a18d421d72083c1070eb91a9e353875c97070db45c149d78b26275a651c56f114d31e6015887898db180c3228b8498bb0de41bd83750c6a2db2628c8911246138a3abc541090a1d5a621c37706f612da603cc07113930be61e86750ac232ba616c391133d2596286833883cb09441498ac90b062aa20ebc1e503ad061e033818691f7078c13c88fa8f3305cc13c8c78817703440678964817302ec3cc80b8982b0ad43128a4a980b05ac2af818e973f18d430c84df00ad225e0428b9e8fa318a4222475d8fa21d7444b4bdb8a1204e408f8bda97f308b41054be58c6a236a3cdc0850f35228e116801e8f3708cc51c475d810a228c57a879a8e3f0d4c17e871f07191ba61148a650f0e23bc0e384fb0c12096c1f286e88e0713b4304863111b61dfc2f989530f1e126432f8c6f0eba10643814bdd89da152430482290d8233343bf879319852f6628889fc922726f44894bcd8a16247a5c4c55709222e2454b4bc7860e31f25e1c7831a39225e1f28896972716643454b8b999a1c5a5c2cd1d12812dce32284930b2614c24e2c55d138929763128a5c96bb0a4407282cc96af0fdc1a74b438d1a333c3494b0794f20baa579c55d12e505ee49a868e82eb05ec0ba85bc95cf2ad44a14aa785ce068c068806f00a52a86379862082bf094c0af4a9596ae2272545c093051a302a544c61716bd1ece2ce82ad0d2112d625a87b294f712d45734859896a351224ac4b509291bce25a885880331bcc00c4a7398ba0062504ca090031296e5c28018949712d4525423d847a0062521cb93003128ae25a8ce8943b12d45794a0d954e006249bc937003127564ea801892eb25d400c41b7836e00624f4c9e90031239e47380188f9712d43e549a7934e006209ec4b5027927e6617801893eb339c00c4201840200624f3cca500310bfe17f801893772f1c00c49b9896a28324d0cb4300310f461e88018933f328c00c44ef89de00624c9c9e70031084e10980188ecf1d9c00c497794f60062004c009003105660ac801892e3305400c496d9342006248fc91f003124ae5f28018923725dc00c41a7896a069a489c9bb00311e063c080188f231e4400c48c997ba0062460cbd9003122fe50e8018917b25c400c48b593720062459cbcd003122be52d8018914f2c1c00c489b96ba0062443ca95003121c64cf8018826f04dc00c485d95120062426c9f9003120de4b68018827704ec00c44cd899a006218dc31b0031166e2cd8018898b131400c45a38b4600622cfc59f0031164e2c98018898f131c00c413982720062310c6210031189e31380188a13142400c45058a0a0062285c50b003118a631480188a07140c00c45078a0e00622d3c4b50b4d136626c801889a7134c00c44d189a2006226ac4d50031133e26780188b4b12d42d245998b320062260c4c10031132e2658018897f12fc00c44c989920062261c4c30031124e2498018891f) (ReplayFast.packedGroup 6 0x96c12e8251190220ca591c9e50fb52bce13d810716212ad61cc850713b30c6c4ec80dc8e071aa408481010e052796114860907d20f941ef8ab513ca2284664889515522a245e5889d09b6189c18d8399119203741818b390752112c1e449e5956a08a45798b231512136c247812b13c92d561d3841f11952c8e4f4887695e708a43048bca95d70c1c1bf89c715af10ac20f8892956b0f941148609027e2ae45e58ab4957322846228a88956b08a44f88a6507be0fa45408a8909ea2ae465589cf11492a0643b88ad139e23124f8c3df07ca0fa42f7861710ee228445688bb074a273c46289410a8208a43048409085e19643f987970f2623bc6138ccd18d604444148ba310a5273e2838c5093870c444e149c1890626be31486069047164c4114985821207d417449518c422e4a4a5c623197924ce31383a511011fc632187f0818b298416582cd07de03140e787fe91cb1a740da8765059611544f8489197d2296a447c25b05a6030c2a4877f0f0a1e3c39e8c3b0b7a119c0cf88828e93223c3a4889e911f08943048775084610cc4478b3907d621a428188d110ae0c6c4648871113a0794450477587d21f323a4c7dd086902d61378b3908121d240bc807f016a2efc092818f188a1dd429989af1141223e21787cc8eeb0a0c3a48774911b32a42168af3069d1ba6090802b1005009601286e88533009414c419b804a066a02dc02500b5119e0128466911300945f1448b804a122a0afc02502bd220e012895089ef009427b487d804a2b5a29fc0250a7d219601288e4882f009420b4841804a2eca0eac02503a920660128cf280670094019412f804a04ba3ffc0251265155601285548e5b00943964347804a0d1a35ac0250d691af601286bc8e3b009438e4731804a1cc235fc0250d7d1b4e01286d28d9f0094367404b804a012a368c0250da10a76012829c8f930e5424047a782720802378c6a71a0918b60848a78862304ac18844e381c612021e5c05115010c466b486010ade0c44258437b99921f321bcc39b066909fe13f837785ce0bb4154896086eb19345cb434587ca1efa1a1cc1b14f204d454d433f8736042423f4333844a2d7a012c025195d0cc6228847683bf115434840dd86360cca024c505024212bc023c01316f9010e2828121144606dc09c82d502a500965ae8025111a0d141a1833f0092011c021837906f60dd406e81df0d421aa444888890c6a185c1e58b6d156a15242a0822110320b845ac41df804a223406e8609068a0d0c19f8049008e010c1bd83751082077c448869d11120f2c19885ef0c361bc41d283c718fa18b4189825d191a220a198c0dd03be224434e8889079621046778025111a182431880dd03be224434e888910820d141a1833f0092011c021837b06ea1df43c288f90e7a0cc45ac8377164616ec3d381d10a661ffc670812112962192198c025111a0dec1ba854109da16ea0efc84103be0d141a1833f0092011c02183310ffe13d443e8b58866308bc1a280430092011c19f8343004a185c271888d0f920f7c37883a5010a2bac69841df804a185c271879f094e22343048cf481bb03744e08be1110600944468c4309b60f2c27a84f309be22243ff88650732077c2c985e303e227240f3884108aa2064448898509c5077e5aa8399111e178c0ef8330911f2d541cc859b06630cc44e743ff8802223a198c0dd005a0cc402983ff01aa0d3c215848096ab0e6406e8b5506660cec1808c5d0b36164c029844f069d31762f1814b09a531461cc831b10fd310e06e89c117c2220c012888d1886222466884511122138c55a879d19de1e3c4208ced049609e44b58818988703744e08025111a2f84441854118ba22442288cd097c333844328cd1060e2e161d28c7c87ff0fdc1ff83b8956b009444684e3156a2a224e0c34506860cfc02480470086185c30d8cfd1121037606e8ce88eb70e9c20f894081bb1d6c06e875707320c1c2868477138e252620f834e90fb13ac27f89e910c91d6e441887d090a00941a28343067e012402380430c32137c621875b0f3e138c448894910ca0f6c18f86f1074a2f824a4c02510fa186444184df090a310c3ad879f09c622443ac895301ba1d5c446839908ee11fc20f834f0b2a1a444ac8a850bc62064289893f0ffd21f6012888d1106183c06e87571292141c1cc847708fe102420f834f14d223242c9895910fa176c348861b0a66224431a8d5109c5252606e8757068a0d0c19f8049008e010c4a486150c2e186c44886f10fca1664317834e9293219444180dd09e60094446860f0eae0d141a1833f0092011c02183db0de2189c5cd841f12920d3c3be87e518a1252606e8757004a2234204841f069e1f9444884e315121e74677878f10822a4c1258cec8eaf0e54215847681bb037466843cb86ee13b4441437789ca27a427c886481bb2224012888d068a0d0c19f8049008e010c06e884107961854313862309ca22441bb84e318ba2d643cf8549094e2064544822105c10f2e44483a5068a0d0c19f8049008e010c48783cb12920c7c30c8377178e2d621bbc025111a0dec1bb83750ead252618d8ce881bb00944468609074a0de41bd80dd112218d430b867f0f3e129c67789b712860f2c31383c891030c6c1e440dd81ba1f221e5c4e509f20c6c43240dd879633bc1d289490c46))) (q (q (ReplayFast.packedGroup 6 0xa5414b8882892b029445086170f5a215c3a7863d113a139424a860913c231ec04487eb044209744ef8a89052a0a5c3c3877f11de1e3c44149e180222a541138be704ba1cb224ac26d113e147432389450cea0ff41fc8247092a181a31ec63d1582227a48bc227095223de12e8a188c7b0294450826d14520afc1368803044a1cfc3c3877f11de1e3c0928a5100fe1f343f5825d01d618f45a682d28e9f1cac31588948e570f7c3e6463d8a6615ac2b3889f1a0209744d840a5814a193c15a89e086e3097447b833281b7193c347824315421a42052c0db11421d3c31e8441014a1f741b88a590f3e129c39f880302361cac13681790f9a0f7c66488950896114c59c81d7071e12041b78d488e7f211430b8b6d06650dc6422826d051a0914300864f16ba228451488030e7e2db4112812718f615cc1b88a890fd606443c387cd04ba06d447789168e5718f43a78845014a110413680d50e560a3412282410c9e2d740b488a100a60e840338a29150a1cfa395c63d0e9e211460887eb04ba038c22080db114229643d188ef059a0884112872b10052a160938c9094b3185c530463d84da08d40b9889f0a3a0fdc31e4a4f87d200423a7c7dd014a09b414f824102d21d3c48ac1010212014a3a7c26d045a040a39fc8990c16185c3d688571006311411286310efa1dfc491878f14c212a4396cc110fd51476136889f0c92147206dca5d0d12036a384c541184e1e4c32c85ef0be624543a78c8a81b709b43278245014b100c06d8c1101491b7609281908a3b227c3398c3d0ac22ce2232c64d0b3225443178d09089908ee44f841d002208ec0cb846187be33241f488950732112c23b423b847619c444f423b913e191c0cb86790a7e227c3238633047510761888b348477185c44f81970cf209c4418867105260c4432280111672089c57e87dd0e260e544918ad508ed065e2b48d2081830afc5b682250c2e015c6158898813718d430b88450c12215c2db89b10cba0d7404d871312462984340851b08c21cb204dc35d0c6a185c3d68857059a0b2c030809b0d022c6428d81970ffd026e1ae87a30e12119420e872d0e7e147436e823b046e030404d45b78c6a185c42287ad0f1a1e5c3c9892311de129c34082cd05962d7c58c8061032e2db42db81d4924f22744d586730cea30f42ac8c42922b182466e48d98a9e2e022cbc395073e014c59c85970ab2177243ec9270fd51ece3f28b388f4f1a2c2268b388b5307ac35489350b5209e417446ed8ada156c59c45a983d61aa408080530b3a1ecc2268471150a17842b68b388aab236452c452d8d221894349868b0fca07b43268b38882306ac02942d18a26340a159c62308a21a3a158c4550d12083e4e485e28403155c2b28b3882ab18a43d340b586ba146c2aa4065913a182430b885710fa0ac4159805300ca200c11281d114ca1bb44ef87870b062074477825d05a21fac071807f177e104400889150169019644e887d05620acc02986090c2e19ec49b86ed103a075c4ef86290272019444c820f0496097463f87ea80cb0474282820102aa16a4296852100ca062a4efc6350c1225c65738adc926f089c3e6487d8c1221f440189370442089c17f801109ca16140448adb103924de3048617126e18c44a184f909da04e44348899130e213446849378c6a1df44918add036d21f63048617027e08940e88a650dda1e1c40e88ef05960b44125825d01c62a943f5807f18522efc59c8011007e03d405a80bc8a7f0a1c3f542738eba19d205cc9f9113d02865b68845044a185c4c3853f1132182c31887870efe1be44a9878f01420a4c14a8297106218a405c881d1812045c0e1889f1a9e050c0a4864910d204b401085071182222443c811304e2293a05cc84501420a4c4188b6d0a7e22644b880b9113e1a8c2b5827510f219e205cc845052620c414682250c2e2db430586310efe1e3c3d6885709521fac1398c29167210cc05c44a98c16089412e8a1310f902e61368c2900fe02e2050c845044a185c5b6853f1132182c3188857027e24dc44f84a90b0616bc40e824b04ba20c44b887eb00fe02d405080b9967215b408c40a18ca6028405c40b58866108c05a4937908a089430b8b6d0a7e226430586310f0e1be447786a3126e21a40118d47103a15ac66a8a7110622bf43ae49378d462114112861716da14fc44c860b0c621e1c477877d12460e6428389d710f224dc31986470d020d3c2bf89de926f19c433a856b049620740e18c548a7f0894280853f16c60e6449b88570c2e18245af8b930b0514fe29f8cc8926f227c18886a3126e314229fc3990a7e123c5368b391192234229fc297052a140411287ad10ae185c1a483ed18a2227c31a8b5f17261e1c46d88ef16ca14fa5b6c845044a1eb442b867b027e136c27584fb09fe311444e8869091e29b45d9839918a2227c3048b9317122ce41f6898713ca1e1c3bf858311de1e3c14a829716ca26c429fc6bf0a7e2db25c4c4fb113a04fc62284db1711314618886a3166a275c621c42116712ece275813f188a13fc43484fb113a136c5d9889f0ac62f8e185879097c322542bf8780976704fc62284eb108a08943d688570cf618245c9898713ca066c5b64b9384b62db648d881c833718d43c3877f0b0623bc3c78295052e2ee435f819a96bb19443298b3896b3) (ReplayFast.packedGroup 6 0x321c3e685e50bc2226457e8a1b0afe1214450828d097218940a6812d1a950cc6128863b0cba0d7420481ad14fe1eb442b8b1f13461b4c3ff87471426146c2458317112a112433f833111410d2601d80a51062094431d86090c3224dc43484e916be1dfc3c7865d06ba102414187eb035a1e1c4778a7f0efa248c47c855503b622740b987ad10ae0e541cf834910062c7c4d186d30ffe1d1c28c8a130a362ce42458317112a112433f837511410d261cf80a5106208bc3e68afd143622841468625166e086c0298bb701be11ea0edc2830fd60294418803b0f5a215c2a389370c32094430489430f0e1dfc477878f14fe220c14784f6835b095c5dd418f801e12c20c6c451079105761558bb712c20b9204dc285124100ee04d80a5106205cc24d889f0c76182401d815d108a094432d879711de063444e818f126e1dec18181ad1142200c6388349051a0f4459c418d82ba211449b818d10060294418849b113e18ec304815d108a094432d809b02e60c0c0ed88a08607211412882930b6d076e0f381db187213a443487dd05a1076e2cc89ba831b0294418849b113e18ec304815d108a094432d8793094e04fc4f682250e7e246c4508c450b32236c296861b0aee22520aec15d113a09e4588809b02ba22740f58279189e04940c8818900ce0daa0aec49b113e09e40528831045a05744b0827f06ee0b843f58bb71132095c542415d8936227c1168279014a20c417282ed15420a3404d818f0936227c13c8609014a20c431d865b0f1a1e4c383875102ba019c49a836b150a14720aec191031a0444093815d11322adc11b403b8936227c30480a5106218ec04d834b0076063c0ed838506ca10443f58257148206d4181884504f208b4481818d03560b92181c8310c760744181441183b60e1404d803b031e126c44f8609014a20c431d827f108a094449b877b148207440d6880283b7076c3f5809b0076063c24d889f014a20c431d827f108a094449b8be711b6228430d88950fba10cc19841db813600ec24d889f014a20c412b81db108a09e411682e108220ddc44c8961176e2a12208c34b05ca0a9c5828a7886d7034c20841db814a20c424d889f0c76182401d82570cb61e5c47781db0607200c0d689370ef5076e0c187cc835b18a408d822f02720874584850b06f5063e27d84ed09ca200c44c811b141100ee04d889d007606b40c784db0605063e05288310936227c31d824b04f2211444e809b031e17942f085a9126e30e20d6c391072a00fe1f388688077227424d889f01360294418836b09b6063c01d85e106ca1b7201dc34b014a20c424d889f0136076c01f803b0fd6095c0d68575190516a624d889f123614242cc88990b52200a2bac0a51062126c44f82570c760444093811b1132200c2ba85990b531cbc45045758c1216ac4da89ed0ea221143c985a9082a19820d6c6090b3a06b42cd88a1031226c408881270f2630c444c436b913a0d2c24d889f013602944188303031e17742f2836503b734ec0c6418f913a182431d81e703d6200c4228251044a27b432d88db0f2e185c47788a10b321f7447241718696049c362836b0322063c0ed8170860715d444c8127117e1b14274830310d115d624b84f3188a21a40f38a2c89370a1404d84958ce619e4322864716721f74218409b8136227c14285750ac2125459c41858c16126c4da89c081370294418809b024e159c2b9855f113a2ce45d188451582061440184fb069106160938b7d045e28a40c28c169583182431d82510cb61e3449184db09460d2440185110a0a21a458983db1142287c44a43498c1218ec128865b0f2e23bc42b822503ca07444f68c7111422da4314828d0c9a2bea04dc7cd1132026c44e8349108a0294418863b1582044408d88030452309c3c98aa113152b061a48ba310892a8612b827f0fd52a1645084ed014a20c431d8c5917ce1e343c984a714671f3450cc221114227941ef8cc9100622540acc1590e5718ac51943498136227444c80a5106218ec12883491142185c00884ed044e236a1a4c34906da0d8c395889512031f741984349813619541a48b390a42192c312868b0aee23ee39588948aef1f74228434986920d342bb409b8dda0fb444c80a5106218ec04d88a10c9a2864422825111f61fac1418937120231fc401490189ea240250cc27919f523ee052883104ae1bb41f6809b11422ff431d865b0f2e23bc47d490193da236c2cc861b0c5e225247dc6ed126e18943e6874f8c9a0fa447b844d192d026e5fe8899014a20c404d825713621e5c477872f1006061c4228011044e0a4c47b418783ce046c13c8b1111f629e415381868e5f185c27a863d97ca189e11487cc8137029441881730fd609fc42282510022089c149809a84ff0a0c116827e8207189c18d8a7c814b029408188448a3b1cbc44c4103853e09b4116810305ca02ec4b040a584da029444f851d092b191c33a87dd0841029624a80a511421eb442b863d11320044113874f15121e1c3bf88ef0f1e30443f588f7122e0a340db88028e9f125405288a10c7a1d3c0088899188a13cc0f388690e5a089c31a860904ba03ac1f482d10a6624044f0c28d036d1d3e44c889d09da278231ec2bf04da1eb442b8c7b0112246c3f58221113a18f439f8a29100518f612e86090f0e1dfc2c188ef0f1e)) (q (ReplayFast.packedGroup 6 0x7c442282270e8609fc4b480e301ea03ac1cc84550eba11f213fc24d04b221f441842739006076c434801904e607ce0f984b484e708bc45081db10d2226426f8485003200ec40e87dd035e21140f88a7902ba0bac1398101022211ba0d7c7cd1132137c30c860b003216b401d881d044e18c43c3877f11de1e3c604889f047606bc43c8645124d09ce125827d148a227a0d2c513135106860d281a1121a1682135c51303e229a2104c9270c8a191c0cb86f1167107e612a88de83cb0f9c22841af850e09c43f58afd1061057e2188670829b199c44f40b3835e2b7a019c9230e0e095431a8545022e071c2788447168a30cc644853d02260d6c5b585f70bea016458b80cb175a00cc0af8097081e19f41fa40a58076227c324826b016626fa04cc265054a0572032c59105fa1c843b44019813220c444c860b113a00ec40e8065014a0a7c1168c0305ce02ec037872712ae07e452e8803034622841f98018814b0264418889d113213b4305803b103a15144228c07014a200c1128ccd0ee216f42bf8a5d114200441f48186814b2274422803b00ca0264418889909da182c40e822f014a22840088227136e1dfc3c78c091a9a227a052c2b5182a06da032c0991062227444c803b103a1eb4125827104de099444f87eb108a301c0528803029a0a3415a806511410536117889d036e1b7c4508a5d0c4a2ab43798208814b13b42a28bdd0d82284411280110e2a1dbc07280ef1a3216f40cf829c8133227444c84ed0c1600ec40e85450132029408b81c703ca21141128b81029a333431488a10e2e1e4c3b8874103d216f4146889f0afe0c3c34641e5838e045c12584ed0c16151413d827d0fd6227c31d81e91866111c3c9802f0ea2127419387dd0e3d02963ee88030132092c44e88990c1600ec40e854504e6029413e8233113e18ec0f4878d0f26129c0f281b704fe06d4175810102121f340298b37143109fe276860b16d21b7c2bf88a10d2211444cb84550119029604c889d113200ec40e8845180e24dc0a680a484e70264125889d113200ec40e828d04e62114603823f014b22843e688030076207411380a50a7e1d0a11fc011044e08fa139c24b113a13b4305803b103a151413e889f0c7607a43c68793094e0aac4508a3317cd046e53c810903ed0266433811a812f025c04c886480bb13b4305805d0c61061e276860b136e017666687870efe1dc437c895300b9057611982e505ce04044ab405d8a8a045c0e38149093a170c02e83290e3d046e3ee88990c16227401d881d108a301c126811b0f9a089c0a6818718aa0a340f2879303d2057444f41e589da182c2538ccd0c62200c30c81b6830f00ec40e8227029a22843058717199a200c3a1815d861e09ca0a6c24d052608fa08dc899007620743e680a5849a13b4305822701d60f7c16988950e2a1c5c38c878f094e1cf40f489b70c62255444f88a1061e18542bf8cac80d3182c1128b8b1a0d00ee034889f050a00ec299849480d300ec05288310c1201a413c827f045a1fac1708377152a05740f5818711420b944018c450f9a185c53c82290aaa0422034c845029a0a0c639803b0a6621140348629152a029441881190236069c1bd41db87d61f320d3c5990a0e30b45a1864d0c962ce20a6c069007614cc05288310fd605340b88a95034e046440141a78a0e182409f8225188a046c4cf8599073217742aa81b50cd105c6093889a829b01a405288310c12195401d853310ae21a40a6889d152a049c2478a090962200c11281e511420f9c0b883db112a114450f807106ce10fa0b8c48f0c521a4c1e8837d02e20d9c23b845108aa0c74029813b0b4613620b8cb39155e0ffc23b414d80d20294418803b0a66246c08c811b0b3214b41f3844d08aa1ebc1cf839516721a4c1e8411b9006089442b88a10b5e2ae208cc11b045e04e428481e702a501a60348803029a28a2034c06910d213a430c80a510620944304863b007614cc19983490efe1e3c32e840902e204643f541718076029441882510c761824034886909d21864199877f0f1e19741ae82250f0e23bc58f877d124623e41a485ad02e61eb442b855514fe268c0d68331072a1b4c3ff87470a32284c28d8b3909160c5c44a84490c5619fc3e6874f114101a60a68619014a20c412886090c7600ec29987ad10ae28a440184eb066608943c3877f11de1e3c58f865d06ba0d240ed83650fd6155453f89a3035a1ffc28c8a131132049c28684ad02e201a436b81a70c022ce4349844d0d1d0d9605288310c320534514880309d600ec128863b0c120ccc3bf878f0cba0d242048533023301fc08c43499062094431d860909d61864199877f0f1e1974204878711de089444e8a0f01c6053a0edc2510c761824199877f0f1e1974112878711de2c7c3d68857073215545dc840b0fd6076c3ff8a13167622620edc29116f505360ed889d029a0d243ba83988693053449b81db113a0a0c3f58619014a20c412886090c7600ec29987ad10ae0d2440184eb066615543c3877f11de1e3c53f8b1f134606b432e86bf06ba1cc428c8a131132049c28685e5034e1b5c25687650c020af422a868e8693079c502414d926e076c44e82830fd61864304803b0a660294418817310d213a45af85550efa1e1c3bf88f9124623bc3c783490662200c08d822f03ce) (ReplayFast.packedGroup 6 0x9c441882930f9a2c041ef8be0829b053444f41f38622157411e8672829b00646518503091e053447d419b89f618c44db861b114222540a6c31b143e21c459c412f8036227427d87dd003200ec40e860904be04bc3b787710f1e129c0f4865b187626c41998a65106218cc4508845044209945e7412f84be182427d81c70646215c25085bd0afe04bc3bf878f17762ec463789b10d6a0d1c3998769071a01042c8412f891e140c3c088950c36189c53241238af614840aa40a18242028205fc42915f102862478bd8812b18ec12a8609088d006e00d88fa80db0a3c3ff403f89560d7c2ed401b814222842bb801b007e186400c819b0786028445086250246211401d881d0f5a08042b1831104fe28d405f814d03e624dc5cb868b0d1e181c41887eb00aa15fc1468483165a1c4c38b870711f2129c036880309d62f2c1f3812f0bd217b404a406d845e01b2100c123108a0284450801b0076207444f820110061f3411387428403182412d86190c4a070c2758225179625a43c3877f01c623bc3c78d19051a1a3c319864f034f1974204814e807f0284450803f08a2069a01fc0190a1a00fa0f9c563062225320d3c01b003218642878803014222843128123108a00ec40e81a7113e053451a41a78386089426d825b0c122d7c4b487870efe038c477878f1a320a34348868f0b9a18cc5d4847c833718141d4820113010536311842108a20c9a091c0a1114208b4155812305d60bf405088a1045a048c5f5827b05560bac5db80190c4a014c2ce85a117be19341008b390bc204341ca41238142228415586251536006c0f880fd83c22b7a050c019014214341bd40bb881211f205cc22d04ca2c4460180bb1379028600c812b0142006c05c880309d600644e1889f0c3a2a5c07e81e1137a048c0a685330c79053636b8adf144e0b7c10e412383ea078400c89c3113e00ec40e825f04aa1fac418816f0ebd03f600c80a1003602e440184eb1386227c33d803b103a0dec3e6822913ca1df43bf88f912461e3c07e824b04be2b4c3f540fd864618d4304861d17ca2f142998553095a17742f284830afe0e6425b84430cfd03d61cf8a7881730dec00c80a103e208cc60040a18cf6006442280a1126e0dec28680b9106203d444f823b13120a1c3f580fd10061ba44be8a9709661b5c5c18b8f10f22ce4196861f14fa225207ec845017220c4149864100320dec28680a1126e006c30e803b103a2c9c38989230d0215fc2ed87dd073103d642280b910620a4c49b803b103a03d439f88f51a3103d642280a100320dec40186e915dd02e6050801906f6006c05c84eb01e902e600c80a118be227c31a88450076207412d837b126e006c30e8be51512154c3be87870efe248c477878f0b1a02e407ac8030183048457740b984b61eb442b881901821faa023c04709650286422801b0c3a006401d881d0a66158c44f825b014221a4274893717c9028600c8845007620742b1889f04b6006c299863513da200c33d81f304021f343ee83df08c20e6444a842307ee11fc08580d101a6048a021c44d12a1006e3e6801900360284110822700862112050c01900360484504820111ce00ec05088a1115e16643a1862f108a03d418e40a18032006c473889f0242282410085330142211409c8c52814318d430b8609091e2e4c4d8878d12460f7c6648461112a0fe45e6401b8032200c11480b910060064280801b108a0284457859901ea0c743178201110e333c0f0822d183503d600c848f14da03d42ab8b390c9a22cc495891281eb16644578501157a1e42050c8030036211401d881d01fa200c4f2877f0f1e228431a86090032123c280865b0a6612b400a87908037182400c803b103a1eb442b82bf1726006c45089e50336028200dcb630c42006424781a714da155c2328b38803300ec40e8899003203d400d8655029a211449b820911421f343a1880303861f741ef8cc9053a2252104c25b1132185c1948010829b006c07a8899003200ec40e814d0f9a0824450861705620ca602b84f310d20fa455a88d0856300ec40e8019003603f611680fc841303d400c8599041226f415786910fba1152104c5990c421f343ee88d108a218bc3f28691167229e41cb8a9d021211f207ec25f04aa1fac07e8830835f185c02b414d81ea00643e6822917b6200a00dc7cd113e03d400c85ad0036200c3ee81af114208240a68927108a191443c823a8413006407a889f100606bc450850904fa211411d88790926164c314813909a106be2848643117a2544459844d056227242cb419797ae20c200dc019113e006c422827d0fba05362d682088037226444f80f5003216b401d881d057e1f7405088a1061e188445e8951124e0a34226828704e2065c3f58831034e03ac00d886881eb1f7401d881d01ea053442281c30f9a08a444c81db10d200640d788a1053a2342193c4310f650a761cc84510c4611fc23b87e501c6102414e889f062f10842188b38853b182c2a7825b16dd05363e680f5045200ec40e8899022e23640a642738202114c23f40f58032200c13980f5053a21141198ac3166e2edc02982fd8fba042214ec7dd04e619ec3e6803b1006089c3a1830f01ea00640ed88690b5a0b4449381970cde118207ac27310061f340ed88691132137c30c860b003200ec40e81b51392))))) (q (q (q (q (ReplayFast.packedGroup 6 0x914394834285471374242860f0a8218ec1518498869300ac44a43438de6189434a86b70c9627fa0c6c3a50c460632198c3e5075628bc1888010865f0e6c02943298d261a3a193c39909010c5e1cc85da85fb02043dd42df8f9a1f0451b87ba85630ac413287e285631f8441542a18f8608cc3de41f78ac619da08dc2310d4e07dc08d810112ae0b9214ec23103e20a7435482e4853b1aa408d429b846a053a13fc6bd0d75063e133855f0922063c602423b861e30bc3394237940e228411b80830d4626444884237861e08dc2ac894c846f08dc1878af8846f10a467b421d8a22257a104cd17151a1ac42164201823e1f6c1f28c47114107f6315834283bf0f9445041db82422a5a0cdc3df07760e944564161885e1fca0a6c6a9165d04de1c285b1174d048e28481391181043627584f513f222ea05fc42d0ce102963078b7680df097412d82510fd6207463d88308093102c3ff403b8e7a23c424e871f0b8500963d688570076207400d889d0092139430c806f108a301c012889f126e02863048b5f0f0e23bc4478ba0804b006418887cd004a09c462f80a10ce90096012880300de21143e6822700320c4400d889d0076301c024861909ca20743d688571062093457187dd114205343f580a501d6060c29c854b12d20f7c38985e90bda225438382b3051a08dc11c8161012d009603788450f9a089c00c8311004a00ec40e81211a1620c412687dd029a1fac0528533199219c42888d3d062d0096110801b007601bc6038845004a14cc00c889d103a152444f83110ce6092c024827110622b8c45081fd0ce21f343ee831719920f7c2488cc1112a12b41598451065e3252012c2210036227403788450076301c024861909ca207442b8025049602fc44f860912d21f340758466817f0094125822100320c4414382710fd61f34052c01b007601bc6038845113a01244188ae3114213943ee80eb07be0b4c44a871908a2188c39e8ae50d150096110801b007601bc60388450092186444e84e50032207442b822f10061f34012889f062219d433980a18aba0fa418b40258c12096c01280eb12d101be11680190142227c13e8311137e30f4339855d167202fc00d83170076029417282e700de04345c383ca814b0064050889f062226fc13e86730aba0c5c61e8b39017e006c44e85330092139401d881d014a048c17680d3021a013c2d3895d10620a344508641170e2ef40e388028247028444f827d014a20c4146801b113a006418886730a66012427281b502462c0c45041238142227c00c831104fa19cc2ae801b009229ec4ae40a18fba182400d889d009200ec40e80190142200c09082330e1e20c40f487950e7a1e34491863b0a92139409181371142066c1c285c30b7606d42bf81db00e224d434841db88a211c444a82eb07b624d41cd8868833711dc22888fa826f161458685bb08820e1423b41238032182400d889d0092139401d881d0142200c09082330e1e20c40f48a910fd61e5439e87970dc61e344918bd10a9218643d68409024622842c28b17174a2ba42dd81b5039a0a3414d82eb0d7e2df4071873900fa1f3405783eb06b20e32091c2ab0076195400d801900920284401812104662a444708a8f02460bac23687cd0542282c664412394f6077c4ab40a18036227401d881d0a92012430c84e500321f740508123106218ec12a862711b5048e20486090f9a08a4318877f0f1e2b3c61587ea814300ec40e801b113a071c30485490092186427280a1020e1f343f5822904be236c5d2863b114220c41328c148143006c44e804909ca00ec40e8a910fd6097c0508831012a0e1424040a18076207400d889d038e1524304804909ca2e944508265169d012600d801900761f74050814d026e0124091827b020e288c401814f0c9e066c45041238076006400d87dd0142053409b80490c66048c44f8609113a20742a48845180e096c5b48a410cb615fc1c2879711de055440184e319e104de44f8609113a20742a48c2b106218ec12a812315222114603874916d204bc40140498032123c09b88a103360124401419b8076006400d87dd0142053444f8123113a20742a48a91108a096c1128be68247227424784db09f6200c0908a09095e0da4091413780321f74050814d091e006c44e803b0c42076c4348503033613ec4018121026e282425783690af61484438868b065a115424081f3820a014a0cdc01903b621a428187dd0142053444f86090036227401d881d0a92029c24788570f9a066c4228c07044e1d0c12d8803004a17bc30d8be116d1066e05087dd0f9a041c512414d814e0c443ae8af8814302841bd412f8afe0552050c019025e0284401412f8036227427d803b103a071c00c87dd025e14cc2a488a71136227c08883110c4e19c42108b3903e622840cd87170f9a1bdc1ef8143112a04b4426412f8036227427d803b103a071c3f587dd003204bc44f8311194605343c3878511de1cf42de857f0402228431081f30f4d080600c8627062200ec40e819b0aba2ce421089bf0cea21141388b271061066e00c8627062200ec40e8c5f0ce620c413e8b271089053600c87eb025e227c3138ca30036227428187dd091e066c2f385e9029a22841008421167215745f1420180320c4400d889d09f600ec40e81c70a06123c4df8675108a) (ReplayFast.packedGroup 6 0x1243ec860909ca2b6c06289870c2e19ec3d287c5008a19b43de8c0d15920e5c4ef87c10f0e1dfc14a8297177e23bc3c7888305f9012607481b90b5a261c07b87c105262ba43d0873d023a1f4c024842d17ee077462687bc83bb0c441498ae90f4623bc6878b2704962c74062411d89ca161430b82bf0c1625544b880c5190a307207bc5ad130e19ec15f864904e203dc35884b50cea047433940f781d206e410487d3130e03dc0e581d1018a32143de40f78c9216c429984850c1613942c285bd177a1dbc3b8828d12a6129c1218245153203dc4db8b7904420772104c5ad057e261c33d8209018a072c02480e9037209c4216864909ca16c457f85330ade2ef41a7828d0b2e0914436831f0806316a074c1b909ca16142d689870cf60afc2f486330c6a19043ec87c101d226dc3c2873d04ea1f4c0248209018a072c2de85330c7a16c213ac1b909ca17a407489b70f0a1cf43bf89530c6a1f6432087c10be618cc2c285ad130e19ec15f8955018a09d407b86b1096a335433a811d8a46347207bc42d0b6234e42998561069e126417a83ba81d3190431a82bf1739018e12d825104ba031417e80630f810126024811d130e19ec0dc83e70b4a27143e340498fae261c0248311119e0f9c1d287c7119618ac5e140498f7a07441a88c0d0c2e1e943e287d9008a18245328be712d21e1c3bf85470a6e03dc07488ef0f1e0b640248a92823b1f5c21f87d9008a18244c381b907ce161427287c715b60c1c28880c5023a12cc2998ac517cd10fe33d82bf0d62261c33e843f092a347233ecb290fae03c41428271018a1f040e5893b02a919b662689868c7b261c31e88cf07ce0e943e38c23060e232c68e8203198118f618882bf0c7a187c60e463d8a66261c05f86a30fae18f4335c285018918f60dc824b03962b8c13887c08c3f2fd44c345f5930e0a4c3e082710bcf02143b145cd979606e22b3c567018916de12f86c08b6310b433b45a98c3228ea07dc6d30dce03ea133c465188907ae0f5826705d116864fc88748b2f0e9c465417182e203122c5c36d069d13f63e384fd0fad05ee350864d089a05ea20bc78f082d15ee1f287d28aef241406245758f9e0f9444a409d838e02722a9c3111289145e27d8acf0a2e152e2a485bc8a7f115423f453187321a7423b4009827200221bac45506e914b650987fe8a3b07ac062451b84ce031201ac0350d961cc228cc41501e22dba0d4c7230da105ee19f817a81bb0e6428380dc82db27bc0b681a909a10a0614080c489c71eec1ef83e507d61fb43f587e709730e9465b44b58fba233c1d28cba895709c465241f98a9e07e2254c11f188e1f32252c6210b322d0a144c311086a0a220f9c0ff03e50d961b2884b0cd619b404289290937181409584a486cb19b404284a9018a126c4248bf50ff2061c1108365041512a642786a309370f644c78846892b191460f448b88a20acc19f893488e309f4353842d0c8a19d2233c6a7194d0cbe48a847b0902115419743cf8d3a0f3a232c3e500210d7e30484f516be1e1c3bf88ef0f1e268c32f8a1317760d7a230c48f095e12c4280857a887f0c4433a43458d520b9c21f82e4818b0d140624443954e0b92068c0d100a510fe08089bc818b2074062843f0406110c40f83df0f7d110e1d28d14818b219c062443f903a03140428bf8809f0e54027805111aa07f404644298d520b421e5c3a5079510463548107085e0c9a1bac95706e9103e0968abf0271102e34e885c833b12dc25d819d02610316062881707d61efa1e0c13f1abd0a662168bae818b0d1414c80c486470ad409e42998f7e20741f483df085a2e6c40f40c5868a20745fa8813104e0d1440e87bf044e1fd406287df07d203ac14c8811064618941e083df103d0f0631d881304ba182440a87ab074a11441e48315063618645e584eb13da1df43bf835b12d223e43c78291051e2cc40e78bbb0cba122c367841b0a761c7214cc3e904ba0a643fa40c5818a1fd41a2881d0f7e0f1c48583c106450ffe2178b7e8647209c4f2877f0f1e1e1c477877d124620a431a86171026182411388150f56204406382930b5e2c7c5908b6513622a4c34086830d9e0fbc1ae858b0e3903163fa8813104e18241a2881d0f7e089c40a87ab04960c8c3ef8ad9078e204441489e50c820a4c30b85af0efa1e1c3bf89ed124623bc3c786810b1a2a4c2c5835d01890c8e12587f5104e204c1a2881d0f7e029c1f4828b05330f7c40f83a50c560a645aa837f188210ac40d4299874a089c1f48323102a20841ff89cf063620941e4829908a227c21ffc4f501d6089c1f48609102a1eac30c8bcb05320dc43c3877f104a0a34477878f122e20a4327869d05650fd63048225152612a416c80c487970c6c41b83cb121d0f060958a37014e2b6404181111a2a180c1d2881f04420ffc1fa83c1001e0f6405e8105184a269a1ffc8210c320ffc1e082f512310ffe30c83f5103e24bc51543f587b210ba1e5c0df08b505060a085bc877710944e6423d8cde08f21cbcaa91646231a019c2550c1e31643c687970f261c043a8803286eb1a841ba43958d520dd648a82ea86d717fc1d28c2504350da60ee896281af035c20342a98c5204e42858a9b04620aa453c895714c50d9e249853086cb10b45bf435f8a9a1ffa1adc71b05990d0e32782b50486)) (q (ReplayFast.packedGroup 6 0x43c05b41298732141c38140b7937e09f405b410f81461f6c02487c30d4610c443c85fb0ab2238a051c6a30c86028c08788790ab216544ee85dd199e11a40d08053057a1a42087c6a3021e15a42ac834f089a11dc2b48559069e113432186a30b922372087c6a312e5028e35180a3021e15644b9410f8c4a1a8c32180a3021e1a2c2e28972821f1a8c051844d069e15a44b940a3885a19ec3e687db0d320f8c3e38399156624041e7887880f7048452b40378c9e09144d980a30b4e014c01b812880071a4c3de802d062a0e6c0ab832108a2000c3e985111395000e15587c30f7a0af453b87d70d26055c272839b01ee0ad43e082bb051a18943e2860b090a062c3ec863b04a20a8c331898b05ea1e340ad870711f2084425d8587021e000c0fd877700f608e20c5c4e50c861a64345847f0afe2874379895900ce16a40c588f9018a1db44aa415b805a056c039833c82af04e428581568423137c24b860901ee1f5c28a898b0a82198c117802d0f1a2da408888f9036a103c0a8403f8aca00fa0f2c5990d2e18bc32185071192359c25240f78c32185c3ed82110fae166430d87cf01ee1f340f2821f198907b60f680c483cb03dc10887d70c361f3c30b87db0c3218043ee82fc81ef08443eb861b0f9e185c3ed861903ca180407b82fd8d3a11444a840f78c3603dc3e741e58c32185c3ed82110fae166430d87cf03ca1f1c10fc5070f01079630b87db0c361f3c1d286150c32290c50f834f04221f5c0f283e70d3a1d5a0f2c6170fb6186c0f287ce8423186c3e786170fb60c043e381e50421049e09380c48423084418087c70c361f3c30b87db0c32087c3ec864305f9087e30b87db043e0aac3e186930422186c3e786190c2a0e241c987cd078e0e943dd8a1f14860d3c1e287bd183a0744334842b00e10f162548393860233121c4c6170fb6084418087c70c361f3c30c868705fb296c182421f86021f1c30d87cf0c2e1f6c30a821f0d6e1a5434886cd0f82180c321864b069e0bf41f187e90f990bf63ec8619036e1ef418087c70b5a0bf41c486b3012a0cde63380c4843f0c043e383e70c2e1f6c30c859f0b46084418087c70c361f3c30a8337099a087c1e283b107261a1430343938d1e01c4326834f08560c1219bc6170fb60c043e3861b0f9e0634182c3e30f99084630d87cf0c2e1f6c30c86150c02181418282110d2a131c1e442118c2a186c3e783050c0a0f3430b87db056a1f04349828d0c2a186430d87cf060a0e4c59e87c3066e123c3e98601042210fc26084c707a61a2c3de8c1d0d3207443ec83f504a227da21fc61b0f9e18541828ac687a7047c0ab43938c0a180426584c907a50cde1808788860b186c3e786170fb60c040f287c68603186c3e786170fb6186430a831b060204ec1c986010c0a124c26484c3087e116422b8053069e00a41828336887f25b410a86948727186430d87cf087e24cc30a86170fb60c041c987dd02760c6c3b3821507621a54014839b098a0cea21fc3930c32185c3ed861b0f9e114452d87dc887704ac28189fc87271864180813b0c2e1f6c30d87cf0636180c325864d069e0c1421d845900a600a41c983348877185430c861b11021f3a19bc393066d0fd612888ec8747333446943018c2e1f6c30d87cf0c32185418d830109b2180430283a30d2a114465b87dc8747185430c861b0f9e0c6c18084d90c0a185c3ed84ef0d260e8c1a7845707910c0618086150c32185c3ed861b0f9e0c6c27784bf0b460fd43498689074627441a743a38052186430d87cf06360e8a1fac615043e0ec40148a1f069e0e8e1c9830506690c0630a86190c2e1f6c30d87cf063613bc26a84d30c0a168c180821f07620e8c22b8c8e8747186418d861507910c0618d868907910bf630d87cf0c320bf43eb84ed06a213e453587d285fb186c3e786170fb618642cc82fd06361f1c27984ff0fa605543de42fd8c2e1f6c30c88af141a1f4c27a87bc84eb2d1c34b86d919fd082663b80c483ef031463b87c083bb1df449186090c6a163414a858281d302143bc4063891e26ba024c61f01d201243eb81b9130e185c3de8c0d00c607740fb86a314e2107406287d3022e24620fbc8cf07ce2e543e3830706021f4c2fd8919022e03142b582850ced077621688cf01ef0f9c1d28cb70f8d018e07480490fae261c17a83bb03ba1eec07b860b0fa62214031842d1a3a0f9c24886650f8d077621d8ca081ef1ef460685cd0f0e23bc07480490fae261c07b87c105262cb4593842d0d46070653880c481ef1ef460685cd0f0e23bc4c380e905ea0eec02487d70c9209c407b87d3110a07dc2d885f51a3a34bc08ec809018903de07482710c921ef460685cd0efe254c4c382f5037203dc29985b1170a233a07bcb810582044458d80c481d31f640dc861f0f7a13ac30b83330efe1e3c3048635130e03a43e983a3018a03dc32d825d023903de0dc87d90c3e03a43de86350fa60e8c06284eb0c2e0ccc3bf878f0f0e23bc3be8923130e1e943e280f7023b29543dd40f78a76153430b825d07e903a63ec81b90c3e1ef4275861706661dfc3c786090c6a01243eb8987008a27b4549853308120c4c031cb950772303c43640498372261c2c284e500921f6407487d30a8203dc09f8063038103de3ec86090cf61ef460681d118920e5a074c1b90b0a) (ReplayFast.packedGroup 6 0xe9441b40418a92183412d81cb0a4e1b245d88ba105a60f8435e834701861b9c3b480f9008216442df41858c2e18d42bf859b0d020a341ca417f82561c3a07ac57f01ea17820b1c2610e1a1cc2086c273137903b612d86c08103183c2a0898b0ea6322a00cc0690cd609d404083e5003102061c9866b0ce619143238cb9038100c61f4803101da231c0b18201101e020442989e50efe22ec071810d081205fc0c2419b822e153c12f89fa830b1aa427a822d017205345f681170a9e27ea086c0310102214c35480e3064e21da040c3e501d6043445087f30102066a0b9c29f02e505fe3548af282c301d453c410d87ca03ac0b088a081db077c01882370fe603b40758849061e214c21689be80630fa4100880f0062231c4f2835f0f0e23bc2f388530d52043405c883c821b08044078031118e27943bf878f12a60d7c2f687f304be18240ef863b02c622ec2a78661081204320b1c1df0b9a21da086c4f5022e127417a8b9507be22b2018c35f0bda1fcc0ef8201101e08a443187b90d460c3c255810d085a080c05f8ca5107a26fc45d85330ad215641258853022e224c1f683a700621d540c24031838623bc38082c9038a05fc0be8291051e1b3c01881630e390d7e0ef835f118e1a8c2f9c30f0cd632921afc33710a60804407822913ca1e1c47785ed0fe6097416981bd16ca18243bf878f177623dc14681df0b5a0f7c43b8a81115a17344dc83a51176284c1af8b21107a09b42228ad712810d7e12e88630f720d7c20d8b668bdb077c100880f046e231c4f2878711de0e0442985e7050606822f3c25b19e117361cc850d060e34345aa8aeb138e224c1908565114d16a64ad81090fa9169e32389be8b4b1f1c1f288688b2f0b2c405458d8a1e2a5a2c3c4df09da0464163458384da09e4415457d80d21f622bdc57b113115ce3358571810a15b6092820c83d7183c0e88a00818b10ac4214037806e03120b9c1eb018905b60b9816c86cb05cc1b2446182e61182144c289018915ae63d80c48ac7304406245618f5e03122afc6ed0189156e69c80c4831f063c062455599b6031211dc23b0189046608c80c48aa705cc3a141d783ae03121bbc377018914c63cc80c48a2b25dc06244f982e62a3a277c173193910e60b9843889ab321c06240c782e6031a269c73b018913365e980c482f305e406244cb986a0312264c1730dc9131e54680c481130224062443d887a0312262ca2101890f561ea80c489872e8c06244c18d8a0312170c2e1018912fe5b080c4897b05cc57644b582e62cc2254c961018912560b989ee88b31d940624445954a031221fca51018910c64cd80c4807300e40624181830203120ecc1d9018905ae0b580c4883b158406244078abe03121fac1730af900f601e80c483c7078c062416f82e605ba1e9c90301890f3e2b980c483130624062419183220312145c17305150f1e2ad80c4878b15b406243938ad60312136c26d0189049609280c483cf079c06242838506031213cc27901890e2e14f8445130609942214389891e10ea1bac62319590d8e46b8b5e86a3048410543298366169a17ec6a104620aac59b837511d50b2e5fa82c78daa2272142c27d023509d62a980c482d305a406241318e461bbc18c8131097908f639680c484731a644d585851141087e3048554829b05340624211873214342f242038ac602fa0c5c5330ae2062c2de41fb83f6084418f832104060dfa108c18d10da2594454420388561d2c24541fb908e213c41f8451079e14c43ab841f108507961c686bf0e71062e0e380c4821f321406240b1838e2e3204dc133058d01a6087818b000603dc05887bd01361f5c1a881d103ca03c4034824f07ce0f844b487c70f9a233c30583a5178e1f4a034c1e501621ef40c587c100d203140018c770fb901a6138800301e203dc04d87d700d20f843e985e70f99079602487db00061eec1e387dc83430e2c062409b80921f6c34b81e50f760684062856b0135068600180f100921f6c34b81c307ce1f1c0fd8259034107ee306860b0f9a1f4c2b1841d1a3a124433241e58c860a1c13a41a180921f6c001896909fe13ac46781e50f8d062e15f8c1d0163000c08f86db010a1f72001c0cf03161f6c187862500060acc34784550146088449c40a3819e062c18787db01461f5c0d080c50c4a000c15987cf0c361a3c22680b107562fd444687bd00ba1f4a058cab30f99024e226834e800707ec13e828d012630741108a3903f6080c009800503f609f41468093183a1f0c5fa87cd03161f6c349822504420f8c3e3800306f1024e05187d70342031406781fb04fa1f0c0e582710f82092c0c5830f0fb60b2c38987170e0e129c05887cd085a02fc10885e90bda182c11c87d3012615bc2ae834f089a0e9c5ad421191fa22443e7861b14de18c43de84ed13261f4a058c0a30fae068406280cf03f609f43e181cb04960b2c38b84a703160c3c3ed860d07ae1f3c228868b016219c443c88fd047902c60c587db08a2033c0fd827d061e19bc29080b083f7033c0c5830f0fb619cc33a8ca510f21f3429086250d1611445e041a1819e062c18787db01360a142b08cc283170124087c6670f85033e34c86a70fb602de02487c281631f0c02487db08f611dc0388363069e0ca42ff8407019e02c408540a38d46028c3ed80490f86))) (q (q (ReplayFast.packedGroup 6 0x2db41f28068811718a4018834710de22dc1d2835f106e24cc1e5808b1722004c1dd4127806213ac27d84f509fe0afc093834710de22dc4e783e90fa5049e01884eb09b60334093818d86360ce2093c031019a0e94275848f0c5213fc11284db193e215443a89af024e05ee41681318b5e27940dc412798822b44329834e819b0afc0158b6c813309940fc400182f60fa466481bb083e0d3c0668491026220fc04c8031085e10240d28875024e1e4c25389e50ffa08cc09083510b1a0edc43984af00021412093c4e30c1208dc549882d04be049c0c740cd90da18ac098883f01320fa466481bb085e138c0bd841f069e10240d2887510da06340668793094e27943cd87fc831b21bc0d28875026220fc04c80310c2e0fa466481bb085e138c436831f121e1104229846d08d600041168873071605344de882d04a625ac175878d051a2eaa098c3e9199206ec0bd841f069e21b41d281310062188c0c6864b063e124c303413187d2332443681a510ea06ec204817b083e0d3c21784e3039a0974113860915261e4c253862b0261073612e82270c120e940e6803115261e5c477862b15fa310441641cd874a252a0ddc86d173633220d4c23103f90696664886d07d2339a0bdc3e910da33241d287e8826319ec4f28a890ffa098c0918cb481b710ac18640cd8c12124c11b8a5b0ca220b204cc3e90d42026422880cd1992063418f80db0262107c0aec42b069d04c6350807108f624d448a85a30d21036e325859f06e903361f4809908a2188c35083e507da05ec32580b3069e10ac01240b388ee0e3c1a7409985560f7c04c883310da0e5c1f486a107d6036c204841f085610b4066834f1156092c13c83d10c76000445480b3034a22944a3880481b7036c4368309072d036e1ef87f111560fa4350886d065e0e5c52683b90c0624ac5ef8001115103361ef83e90d4221b41cb846711560aac0ae8805013220cc31d83eb0812107c217842b09c60d3c12b83d1000222a40598985073222941648301128e0f1a04cc3e90d420a9432782b301320e5a059c6a1057e07ea04cc86d0d421d841328085041a2ebc3ad83ff08560d3c39482c280030f7c1f583e90b5a000401886a10132189459e82fd0c6602ca000c4e50c32182431a858510ce092c13c8549013a2e9432d80db039a06ec3c68001091a23e449184b7161a2b7418c80cd0351036e1c084e30b0a18d4298854904be2e94599865b039a06ec3c688f9124604c45868add0e6e1d14066838d0682112204cc3e507d21a840128099074a063465b831e81330f7c2d68609013220cc06d88fd0efe1e3c0f4833681b70f7c1f4822905fa201204cc86d07d21a8430c83df07ca16b430482a50132099440280db149608a4532854900ba17fc3bf88a50f1e242446543ed8d42122a134c4ed04d10e5e1f288d086bf1a8c001835f07ca00921afc35f084232ca068c219043604ec068435f8d4634b41af86a3004a0e4e1f2800286bf31b405f43479096119444c433199561ff427988068647137c27588068603078455542c980a6245429f428f87ca200a133c1c3096a213a041c08309c508ee56984e282db08045a88803196e0e940b642018ffa05fe1f587bc80870fa43de4019857e125c27684f309be165c3fe83990c520064406817f00621a74539899f00861fdc0da81df0f2e23bc60e869d101a096c1698ba101c60a3455183f506da12020bfc4df09da165c27987fd092e099c4e7816d900a024e1ef87bc803313b42cb84f309be136c15f84970d460062021c3990815006e021803080331fe43fe80190c0619141988647003620041848569086e280a00cc7f90c52024c00d80190ab215a41a78425074e2fa44d74019803219cc3388271086e1094400849302da2dca049c7fd075611941f08031073212944a889d70ad2024a099c42f09c503e6537896900b61e1a018c201101e08ec4638b230f0e23bc07c813310a61f6c0188c6b118904ce11d88c70fb600c44628201101e2c8c3bf878f0c1204cc116833703d205fc41e40f989c60804407823b118e2c8c09988630f721f6c01888c51522214c1f288a101f2132a11dc7db04760a3c1f486a6851f08ec3ed803102661ac41f288a1085a21dc1ef837f115908ee3ed813306220f9445083e9017e15bc2ae887716aa0d3a099c8bb04760a3c100880f0fb608a4018813311890a3e19b8852820f041c271423b917608ec50388a08477080440782250fb600c446281330fb600c44628201101e0894305823b118e0e5c2a0877f0f1e2924104883c84771f6c01882bf0cd608ec358842d18da19dc2ad841d1966224a13ac4850aa1098654884e28267045c27a860b0a8a071c0998ccd170222843b886290b7a01e431883970c360c3c4568891074a27d46584133838e151408b84f50c1633345c087710b7a01e431883e5060221da03cc545022e1e1c3bf86f912a61fbc59f853d022601e4099423784ae259a101c25711bd036e3508773054a036c0b48455122a12a417441a58d3e0e640d2826b065d07e635485a90689077e30581f8816b18244d886350d0229641f780b4806f1114327862508620914191803713e5070630c84e50143072c050404b8efe1e3c3be89230c6a185c0ee8a93052e210402583ef0ed2163c33f40f9844a1e1c4778d190c12070c27d888e8187) (ReplayFast.packedGroup 6 0x22642a284ed0c16003c01882250746045c5c0807914de17bc2f88c65004a227c3ee8698802300443e640359776284c20980348023004444f800f0062011e01283e90d31004611388990c16003c01882bf0caa009400882c7152a1acc2768047106218ec1288a4904d21dec3c987950c2a17c41f58cc9072e1d4439e8499063611443b382f50792180c4d083b100aa0de438f802d0b8607444014047808e158c16384ed044e182c007803109c60974075804b10060744026c18312d21c543c788ec809709b411781b7068625fa023c00f002f0ad40184011804a003c01883e90d39003e15f867b002e195401286af0d5a16b4008800f009a03744184011857e005c32a867b008e004444c80250d5a1abc113861704b6015c5cf84db09e621a41cc89d9072d011e00b806f0092089c31a86090c2e19ec42b87ad008e200c4f2804b0f0e1dfc0ee88db11de1e3c299865d06ba013440c8b2709c630ac418404d857e005c32a867b004a1ab42d686af001e0182023c2bf002e195433d80250d5a01bc02482270c6a185c2878121009a236c2998046809b048415f80170caa19ec01286ad009a22fc2e38154809b0afc00b86550cf60094356850f03b6048435784e910d211bc1cc838300a2013459c844f00be225431583a907620f3202fc3c30642278a00bc0171006227c05a8196802f227c05a88310c92185c33d82250096017c44c8d130c621e1439e802504e2033c0738927030e005c2e185c10a6615fc11c867710f205ac1b34017913e02d4418822500be2264324827101ce249c0c38125113e02d441882250cf6012c02f88990022185c68986310f0e1b8c3bf89530f0a1cf4067864904e2039c49380a30df21b0c477820d00fa01fc27180eb120e2e641468297002e051c0488397025a021c41740a384e2185c2a185c306aa0d640518111041a01f403f84e301d6241c54580a881cf017c52740cf913e009402f801103a22caa051c35306ae127202fc89f016a20c41388c73113e02d44188271057e009433d80cf0d62017c57f8c930ade2ce407382c70096089432484e3014618fc123828d080a346c38c873d031608e403140a3913e02d44188271124a0afc44f80b51062009433d80cf0d62039c271825904e2017c57f8c930ade2ce4163804b044a05bc051837b0356060c60583970e32100c109873d0472062a02fc27100be21e2073c271098e15ac43c842102d6331a067c89f0fba0d7a05ac049019e093411a889f016a043c40140cf819e0fa402440cf913e039c067802481cf227c11a802513560a4c05a880301ce226411f810e81cf089c01289ab0526039c3d188ef15fa315427181cb0511039e01289ab0526190430b8681162604ba05ac227113e20c414986410c2e19ec012804b01ce02d438987171246129c58a86810c620fac220857f1a2607fc1f483970472140c4ba40e79062093c271824d0496068205ac22718aa2b340e889aa80c320c414986410c2e0afc3048251126e0c0c32e840900c2226405a84f5029e038c1ad40b580920afc012867b0caa1ab42d6883104a21824149861710ae1eb4401858716be0d6c3c381dd01e6039c47781d518a9018632a893700920afc01286091062190412883030cba19ec35685ad0d5e0a4c30b88570f5a125c05a87a30f3e23bc2538b2118aa0b345af873f036a018466484db03aa0e640c985df13d615da06ec609057e14cc2b38a490022089c181400f858e009434e80310c2e0d7c44f86350c12003c29985c70ba6159c2af88990022089c06e8793094e2d7c664839709be112c4ba40dd8cb6097411e400f858e009434e8031009209b415f82c7004a1a74018861706be227c113811916be1cfc664839709b6200c1cc81e70782177c0c8818902d6216400780dc82333324163835f113e009434e80310c6a1dfc3c78609073207e444c8011044e158c271825d0cb6197413680310efe1e3c3c388ef10ae1eb432b856309c603ac48b88f705a6200c14681b50a260f0408c84450bbe21640c441f9858e143418584c0839b1a7401840db96aa0c1c28689c7069e2b4430280da8377114401840bd817a138a0dcc44b08fd069611686a919d5063e1ce8cde8263101c2aa40cd910a09dc461404b809613fc045c0010f8d012e02584eb0711012e27d84f509d613fc02584db027e21bc45b884b011603346228ab514e9033601888b706be22e4680839902521aa4208832709c6102420f8a690a3a097c5498793094e27943e9408b87d213d43e9404b89d613d427d808b019a216c0188225034a22e4680804b026220d2025c2bf00620d1c104818f04b618d442d87b1044a1e1c3bf88ef0f1e346421c865b15261f4c1ae8b650095069645b83d906bd05ee1d38647135d033627d84eb09fe123c066843b10e5033606684eb091e10ec27584ff0b41033601880cd006213ac247862901160f0c27f822509b627a464f8855063a2754568834f074e2d040bd418f93ca0122093c409085e2a4c12e84e2811700c427d84f509d613fc11284db011621ac45488a5091e049c455860916b20d2418389a50a2a14cc0e1818f138e15941a78b550a32233421384e2831f0c1c53683a7138e0d3a093c4eb09ea022c45284fb115213fc45a886a811700c427584fb09ea13fc15f81270116063c4fc8c9e831f13ac27d82bf13ce)) (q (ReplayFast.packedGroup 6 0x36299800d0acd05861d580d282ab08cc0f8812117922aea095c24b0349004e1b6835f000e004c1a6812a8027004c280836d06be0fd410d4013845a004a069ccc91989004e354800700a20db41af80d30bc61474009815389de04ae54383408027014435480d30bc614741b6835f0aae04ac230801317f1034e35485d908ea0e7c583400d84be2f9a003c2490a4614941168629135e296c1da83b30416001c006832f063a24c44ea813b0bae175448a816107290146028822d0a42171c1b6835f069e0fdc1fd841f056600940468b4b0692172429085c700160db4299840904ba197c3cb88ef1566079c0ea80e319ae0a22028c35f053a2d2c1af85c7053a0094028808d03f607fc1b68521069e0acc1fd83f70c1a05542e4825f07ca0f8c55981e70f8616940ea80e30512004406987bd02a625ea053c0a7040d02361f280b680a3148416b82ab00a206cc0d8859b042e318404642ab85ae14841af836d02aa0fd41a783f907f60aac0314217855606cc0d8821685af172c1b2429d8a4209261b6894882ab055410dc279034905562b38154841f0acc1a741e796ae11fa0aac35f0a42171c005836d0a6610241a7841f056600942bd834916960f94067825d01ee07ec32f84df0f26129c5af414d922a05320a9c12107ea0f020a5c10704f60bb206fc24d048e014a027c51307321aa449e40278a120794151828708d20384107401b839a0ab400d834e8017086c110836d06be0d4c00580e7004e079c2e5815507e9002e027835f00160d4c10d822106da037c2b38557069e0fec1fe841f056602d410380a7029604e401583488297155c2b3850f0b96054c24a813504920aac00b40df84361864027835f00160d4c110836d0a66037c26f814b069e0fd41fd841f03ce02d414e857f0b8a171c0a98135081e0aac3ac81d312a60a24270823d14ee169214ec0b50272033c1a4414b8a4a148409c8351057904e60e6833c81bf1f4c113884a809f002c10d822106da11ac1fb8469069e039c29081390bc6272407080df08a6085c190814b0676013a09cc21b0016144c027c86d000202dc0dd400b86a6086c110829d009e29e416b839f0015009e284813902a5002e0f8802700161b6a027c1f1009d0d96354820d05d60e54236835d83fe09da1aaca8704f50d4e08f821a858b1f6416287d286a31aac1a4c3e50f850cf60e982a284370ca419e841f07f20fec1fb834d044214cc204835f0fb21f343de8609183a1aa404c81a501ee1f0412582790c7613bc330878d11f20d0c1a486070436123c2518a79054e0b541cf82ab0bc50d263158ab28437181c54d821b0906123c0968adf09d612ec028808d062a0f221a1c1d3041a0a2219ec36d06be0d3c19e8a87183a0d0613d81a4867b148c1e385250aae04cc110840906be307435483290fb21ef43e9825f01721f0431d8947135e296c1da83b30f9e082c003832f07b61f1a197c3990a0e0cf2194c22902d90ab60ee81db069d035e06f80d68187030c1568932862f141c2d9430d909e0d7c428430383aa06ec48e418d8bca11f407f845882f3141c18b416b8f8600041f283df0a0602d40c6884681b305ac1a6817904860364634430181220aea17ec017050d0be600b82c90de6090a164c1ad002e00c2161c3a5123d0af65fa80b4855b037c15642bb85460ca414442b993920be2145c3c70ac1029e053828a8217029c08542838506138a07fc0ff09c5041608284e2856f10d427142b58866138a159c42309c500e601c84e2807b00f4271407f80fe138a13dc27b09c5027e04f84e2855f19ec22f42ad8cf6116a155c67b0b550a9633d845c80631a5401842a38d1600c2144c68f00610a1e346803084ef1a44018427188aa00c2137c6a1006109b62cf803084cb0adc0184253857200c2126c2af0061091e1568030847f0aec018423d857a00c211cc4570061084e1528030841b0aac01841ff8b3a00c20fec595006107ee2cc803083f31a7c01841f38d3600c20f2c62100610776326803083b7192c01841d58c4600c20e9c625006106b632780308357097444141378b6a04da008c225002106863078bb4832f08941b8409d89ce02720c8c1c70a2d062e1d58364812b13ec04a41898c163332068c62901a1006627a8018816313c4058418784a20a8a0c1c22514dd05be31a8680828f089468c4131845a0e2a097c1f10851048e28088228233079c26a410f981a2bda079c4910261017e210805e819b125c06640e78c52048a06ec2cb189500061f58000819f1194007402b8056003a05ac00f108901ee288807a81530bec0f240a383e6138a048c44d006102262008932810f229403cc3a514cd01be1e78407069d01b634c803080c308b454d84430435017e35385a680af28540a14037932a00c2008c61909d6070c4b4400f8fba017c02b8011001e00c442b87ad004a1a7434c82c7113e24dc0e0856b011209b415a822f006d017e0078031004a1a7434c889f126e20c431d801100de182402b82c709ca186442b87ad187218c429b85470f0e1dfc477878f00be138c0d684f703a629fc036405f8022015c16387ad10ae0704141807f0989015e008848f08760dea025c26f09c5011e14384e28023003c0188011058e00943ee869c802300440258803008e24dc00780310aa61f32023c00f0062011c3e6404b8022) (ReplayFast.packedGroup 6 0x2a0c48a400d801a11da0bcc3990a0e05e40068b0a8487076c53d82fe8433005c222421383c62f52107c213050d082e18d8216840f02441a141c986ee18b40e441f384fa07cc03041d994be152a030c20d03a601820e4c2e505ce076448a41b981062c920d1c23f0431012e02581ad002e0b2412184c90431005600a83348337185c30c8177842e0c6c00041438fa60f7c452857b074a050a0b4c1ad04a605a2063c1ad04ca031a01ec03d017905a656c809f0489058610681d3050d05560f280df055a03820a9c50d060e13020a3c1bb0511050e65b8000821b07f41a740e7899e080418e40e183f607e414340cd841a09bc17540c782d2090a049c13506d23062024c001016d009e01380010091009e0498026815f224408180c2812701241f480cf010a0a6203bc60b1a4d009e0138875019e01dc25c88aa810f020c099898e80ef0f7c3ec4027819e01dc4068617004e340460686310f0e1f6437c88b90046351c043808d841220ea043c077181a185c0138d010c621e1c37c880d11721f640118d4711de033c1498a1b00f3020c141856c80ef2fd406740279172033c27684df09e6009c06e406b82662eba013c875004e015e1f487d8804f273c62b401386be1f64103802700ae227c1d2842b083e004c2bc852b0a52299a009c35f0fb21aa400383990026015e1af8c3e804f0d7c1f287d8802704342f0400b800e177423985de800f10241af85ad0a660db40058007004e00343db8861019a15e41ea8d011172004c42880cf0266015c40680b701d6039c12c861709be2e04318835b12d204543c38295052e07240bb86e30da202b405780770d71015e12c861709ea045c0e18631170225a43c3877f01de039447786f912a60b640a181131111004e070835f06da009c00685790a4614940aa835f10ea0f6c03c400d804e001c005836d0a66102430486350cb21e4c2538a89001a004c1a785570661004e1b680270016001c3048533081218d432c8793094e2a24006806b0a5e098a006c00d0016001c3048533081218d432c8793094e2a24013836d01b6004c02b84df069e149429180b707be021a02bc6090a6618d432c8793094e2a2402b806b81ce0d3a02bc9cf01b601ac02b87f880d713d445283df016d015e1a7880700320f1a009c099001b002c00386090a66102431a86590f26129c544802706da015c354800d073216e41358323002500361b68007004e002c29984090c1218d432c8793094e2a240068057816a0f8c1eb8057107e0d3c2ab80ce80af16e406783471086211c26f88c8804f001c20f80270d52014604680b4804f107c003802706f600340464027883e0094003800b0a6610241af808d07ca1f64028801302a6013c0b083230361003e1f2800e800f01440e6836d000e0ab41004007841e001c1cc81cd00160db4299840906be16e4680802711560d3c45283c700ae211c12d865f0f2e1e4c477875100d60ae440280190582066a035c1cd04e209dc14687cf0aea0b34075813280af001c0e68153037209dc13889bc804f16e40038399039a162c04985e3004e07d44de80df04e209da013c3c70a4a186c1af802700ae315c275861b06be340400585330812338c12d824680af001c1cc81cd0bc606d429183c70a4a14cc204835f03ca13441518287025a068c138828d00a601ac19782f500ae13d445c884b04b623fc0a34057878e002c299835f018e22e408b8056818f0f1c292835f1a02073400585330812091c10580c6848f235c31840278c360734005853308120d7c1238027101a201c3fc825b00320d8a123c00707320c844ed40938b160f1c30d835f000e14cc20484db0a26091c671809318ae0ccc12d88d68493074c11f8286848f175c0dc41a5922a091c0d241b9800e07341b6835f02a602640d2835505d1001e00381b90b71083e1fb83fb0271001e00385a5000e0004182415590ea0f8c44f400786be07341b6841f000e21d42bc85250a420554100c1bb03aa0a8a003c20f195604cc00585330402097c003819b063e085c25e8b811149066e1af836d07ea148429281cd0a6610240f282a3050e06ec14684bd114a27ec38a8013028e211a003c35f06da08041fa85210a4a04cc1078cab039a002c204824903ca0a1c146829d03361c540a383db000e20fa124c249053b0f6c43742498a66045c5c04201883e0db4100420f883e0db4100835f06da0fd429085250492083c18f821710d909261e1886c842f06ec0ea890e841f073401381e5100a06ec151420b83ca0bf20dcc3fb07ee014409c40e18132054c0b080e0834b1aa4236835d122905862ab86a906da01440b0800d16ae09da0b0c0510aae1aa41b6835f0732026428680250bc6078448a820f150e06e455941538d520e6402881530a1a178c16a81a482a70264070c36d06be054c10d409980a2004c070822d013103861cc86a90bc626f4139832110fd02661cc86a90bae026423f82eb01c20d9420f8161074a0a9204cc0db0266107c028800b06da11b4084809904030f1c1a7409989b60264299835f07ea253c292852314f21aa41af827717ce1f641ef807980f222aa0b0ccb7001905561ed88aa801b004c354800b0a6610241af8161004a04cc006820706be08040aa82630361081e1af81e6801b00340f3c0010fb100363e58533001a06c631a8d01153d)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec2e880bb128d0256240847b073206ec436403b841a074c08b84f50a9e182c13781c700c204c454d827b04961f0409685b70c7607a404a86f516d21bfc3ca81450afe00bc1958277007606ec559408184d217c404040a7820e291c17440a383ca076c136828680eb10ac3e4406b800a09bc02ac27900c1012e13d8060806307ec0bc402d810601aa002c0750009008e07483f4800b00141c980b4800b008c05a83e5000a050c063803907c6169405481d5037603dc117805b00e2047c029846f00aa0e6c0ab802d0596012c05380308097072c24284df07ca03dc01c83e304b6153c3d287c50c26028c02584790f8210240ef863b030e28fc3c9866305f60eb41c681150bf22b2c39b40a7835a029a018c4190286121412d854f0c26072c26e8acf147e1e343cb87930f2a23e447787510e7a12644ce82fb0afe04dc0188315051a12ec16788e901ca28c2063c0b5000a02a406382cb078208bc038805b12f6034a006c00d01a5031e01180b50286001405483c1045e01c402d81d700a600841f2803901ee08bc2a084ed0c26097420c865f01a61e343c9802d02ae23e43a88151090a126409682f509760c541bc400d8732003416840a9816a0f5c2ba409187ca0af203acbf5000901c611e8ab080b7074c02d4037837607540d68385073616ec2bf80370061008e0028bf50045019e04186da80b704d40d1404d848a06ec5f94023869202d2010c28300fe134a002c16d000a050c02d807507560894026803901d6019c12c80210046050c1d58225007203ac12c802100e20d7c2168b9b011f0f7c45440718072230c0388c3e80cf050c27a860b009a00e402d8075044a0014033806d039a02444614067828613d4305804d0072016c03a8225000a17cc06388c300e222ac04781fd07b6019c054408f809a01d4002805b028617cc11280390c1613d406388c303a6023a063c5f3012308240e880eb1076093c4b483df0002186410588aa804701b40e688c28043151427881c3022e23cc1698021004600ec38c404d80b601d411280050286013404881cd0fae031c0758a110f6a217c27a825d0c1e25a40de81cf01aa035e10488388123001402d814309ea024450880ed01d61dfc14c4091800a016c03a8225009a074c04880d701fe18640fd808f811e03ba07fc05b00ea08940a1860f000a097427a804d012203ac06b81d306b60a3407781fd00ce0002077c075000a0a1c13b82ad04e210ac3e481ed0215035e075814309ea217c3da82091072035c0de81cf018e035631d825d0c1e2d7c06a835b11b61dfc148853b0f1e2eec3ff40d781d6050c27a825d0c1e25a4063c3df033622a2048c14309ea097430787c50f4a03dc1048b5f01aa1f043c3877f11de1e3c4d18a7f163e2eec296404d8286097411283ab009a03dc048805d041101360e884f504ba183c075804c812303dc3e0863b04d1019e1cc80670eae252423b408f847e08f4029839f018e024404740678122057403340d58c1e106c2a6824680eb02d4559805b016a0f940a1800500ea1f5c606803909ea0f8c2d28399039a07540dd847f01c603dc5af81970efe0a343c782890c661c4203ac3e50072089403a40a990ea0c3c33586730cea10844e9407584ba106427a83e30c2607442a081eb048e197c51f80ef01ca17bc2f887970f262da447786f90ea231c40878499033e02a202dcc1d00b621441c980b5085a000c5cd88b080b7050c27a860b0f860f9405a8075039a213c2a0805b0812332c42381bb172a0bd41f5883f04c624ca03ac0050f860f9405a807500e2338a033c32707320354085809100ce031c0fe834f06120f141b9407183760c0c1d2875701fe0d3c0ee841f01ae11ec038810a81ff076c0fe8200818f0a2c0f6834e811f04e413b81dd03b608f42b083c5069d01d63e183e5016a213c02d84091996211c0dd8217172a11dc038832d06f9016e00287c307ca02d402d86190c3605dc423405b810a050c27a860b0e121504578824704ae20aa002cc1d000a1ef414781330106263c52940058286001403a805b00720f9405a8133011e0d7c04183eb175e21d2047c0750286001402d803907ca02d40998083010e25bc04788c31156186c02e408f808e01b4652405b838613d408b805b01da1c5437a85e7011e052203ac7c30286001403a81cd017a04cc063839908ee06ec45840c780021f0a05ec3e5016901d642783e5016a0174043861b108d00e600187d8800b050c13a826509ea182c1d583e500061f143d28b4b04321f5c14e8283000a038c07f810500a6064c06387c104a203dc5af835b12d21dfc14881cf082d0016141814f02d2068422c8039073e01d400280bc853b0f9410c87d7039a0acc15a834f03b607f41008ab284330eac1f280031696182c2a08283053a1dfc3c78a490f82068401c8105043201fc05e421987ca0eac0018b4b0c16150414e877f0f1e29243e0828305660ad410c834e853b13d414cc0f7066509d61418349016a020c2b641638f1e058c32f426b856e09aa07cc1d101f109ae023867480b7096c08b81c300b61d543cb8c7484cb01e405a41a185060682131c27511f90686063816900a5058e3c789530c1e068432c863705f618e431d816280b723bc02d82d2842707e42838317186e0552049c231053e146c10980931229094e106823103a6) (ReplayFast.packedGroup 6 0x12242c4838d0e6e1b1c377809a801b00340bf8bf5001a0fac182400d80be1ef43fe800d07be12e4402405f80be1e6c006c05f16a601d443482a900ea1f3411980050016050c00c8635001a1cac1cb4075800a002c2d6801900d6034c119801900ea092c12f81070552001400c8635001616b403081430c1615142c28485001a248c56e828d05c606d42a580a50ede0ebc610407584660aa400280190c6a050c0058ab313161cac3c6406b8caa0f84157802480bf001400c800b0b5a01840a18545016e015c02f800107be12e4423405f84b6089c5f3405780a2001200cc00b000a185c0a1801900ae00e402ec22907ca017202bc05700be199c406405f8032017c01c83e50151017e02b80190509015e00c8005004e1fe404880388033015c33380ac802718d45308681088215fc4ba400d8286002c26e80050b0a183c2a2874d0eda1e345ff81751361002e005801300c200142cb8143001a097c0d782290fad0036035800b058e021c04787d68017002c000806b00321aa40058013000a050c30b805f04be25ac3c984a7001a009404c832900ee2e7c55a8a5280bf01ac1a080198016000400980050016050c035800d016a01d44e7805f04be25ac3cb88ef00fa006419481ae80fb22c411389e111ed01d600680b500260014005814309be017c12f81af17ea0ca202fc06b001a00b405a400d87ca002e00280130c6a050c2a7806b018e0afc354861700161e943e287bd022e13d4006805f0f8e0f8c012807504be16dc4b58b450f3a1e343cb8793090617dc243848910da1c1c37187010ea202e452d81c5093a1f0417a82f70196088c5ca84d7012e03ec204807d015501d60358341018d017e006806b018e1aa4009812900be0094193817900ea107c2c9834e80bf01ac0068ab5156500360a1800b0f7a045c0098005018e1954035812b0589002e009800500d6031c35482bf028604fc11981f10296097c4b5878d1246003401280990f8e0f6c3e783a500be14240c2800b1281017e00286170286004c307825f12d61e4c27981af0ea21e3447c854f0caa12141628499022a0c940ce822b0dd61c12006c06b018e08cc0a18013000a1aa40f8814b04be25ac3c689230c2e18d41d583e30f8e013c2bf867f0882003200cc4f500321fe2009c06b000a009c1868013058e230c216847104fa1a9c02f89bf111619e430180e880270204000806b000a009c18680b10192004c3548327122a08b4153836b1281026603586a906be00141cc812f013213bc1938477061204045ca82a481630f94040c03900d702cc05883e101020fa406681430c16097c0028bef0f1a248c30b863507ce1f3403587bd09ea2d141ec84830f8e141c16187ce80d701ac3de40cd87d202b43cd87cc81930094352889e818f02dc00240bb8352047c0f740b187d202b413d83e1164a020c3e640ad800a02561f480b681030fa42be404b83aa077411c8288804701fc21e40058046012c00282790ae21f72032c3f70575012e01180050286012c05880950102019413d81b90159019630581c709e2151408b825f082a26b41f38a3f03221e5c3c983870e021d440be8535093a06641f08064815b02c40a18005012a0204056822907c21f32040c0050102015a04ac095000a02ce1f487d6812b0014058804b00461e2c0f281f903f6025410980b3137a07d40f0824d02aa038413b836d0c060e84074814e816707ec0fc8507031e176c1c88154816300140218023009608340db40ad89ea045c30581890e121dc423184a0812b06b4107402f805e02b2025c023000a050c040804b012a01ac02b4095822e182c04a80570a9e24fc5c0875107d20f8411087930fae07a416f404b8286137c04084850046001402585970a8a02cc05880568167001401183e904f61ef41f087cd010621ea025c3e903f2012c26f84850fb2153c058c25f0fba233c1d2889681532fd444f409583f2012a040c1f3004501ae2a7825f082a304c49f4023800a008c15e83ab0fb9019e08f806680d30fa43e1403580fe10fa011c00507d201a401183e90009008e3de87d90f86008c00281430c1e1f143d28c0d09ea03dc31887870efe23bc371878f01da01e4307841501e209746958bbb0c6e0b4c5dc8413037a1ffc0648035015900c61f080b4804702d41f080058046001413e806b00460014106830f04de0b9c018827708da19d2035c22d000901860a184ed01b9008e002826f004608341188253019a07c44ab827104ee090c1a1403b83aa051a018c2e705ca04043934023800a09bc01d802300c20d0c0ee81db0af20f94018842b113d018600282710376074c106822d127100c60598000804705b40a1806b007600141378061041a008c13b834303ba076c01881ff122a025400080a908fd00c6137834303b60774030888b07ca000444e842b0165008e01d806b0286001410680610376023c0408271137a09bc1ef8001072e20cc1cc82550c7600c44a38409012a24540ff822d02c217841b581db004500c613780308103001413780b880c308a408b854f04de309c5c0877103ca02c42bf820d050e18cc040824b00c102a61b08399111500ee01c806b000a09bc0a187bd03a6083401d87d7045a01840988a9b04f6092c3e0863b015224540d281ff049204ec3018947083225043e640a984de0bac4de827104ee)) (q (ReplayFast.packedGroup 6 0x15d41d48062806301040158013006100ae01180090c52004c11680c7041a2a6c09d816d0152009c00d826f122a009409880a3029e2a1c27c809b01a5008e009802b01aa004c5a5822d018e0024009825f0152008c06180d2804700943e688030d5208a401182c680830984020801300a3034c05a404180260024028826116a602a45a5801b058e13ec05a860d183a025c06a83e5008a03dc3e280f911b62994088863b0f0e1dfc3c287c111de1e3c39e8041006902a600987dc80a3004c1308050814b0494141823a814301ac0928056812f14cc2a480aa80ef02cc135405f8166017c0af40238a9213ec5f3401b83f602940e680230732025c056801a807f1aa41cc851d009e1792011c023015207ec0e6803f0559008e0f280a903f60734073401580be0062009c01500261f1200ac0150152008c02f807502f60d3a011c0b30172018a00cc075069d005601480150046079a004c22f00110056042899901b2005401183ab01b6004c07b87bd0f4a1f5c27e87c301420114104807900321f0202ec05d069e018403b40db8442002460e40d9802602da021c22f008500160a9800480c7018c00240d582d60012068c0f30009033e06d800480df01bc00240c181820012066c2110009032e2aa800480f701ec00240c9823a0012063c2e100090026004800481870e2400240b989360012059c311000900fe01f800481632d5400240af843a0012056c123000902ae0b880048153123c00240a78a060012052c5010009027e2dc80048137229c002401f803e001204cc1190009025e4bc800481271334002408f96ea0012044c339000901160228004810f0dfc002408193c6001203fca6d000901f63c1800480ef12c400240758aba0012039c50d000901ae185800480c30f3c002405f8ade001202ec31300090166256800480af12cc002404f8ace0012024c121000900f6183800480671444002402991460012013c26f03ba081a011c9e9000900660e88609030625a43c3877f01ca23bc3c78b1f0355005600281e5091e14040fd8ad1055a133c52d89e90639004e00289e9000100362a4825f1361002e3b180058032001405b83e9002a003401186270286008c27a8013002a003405a8107000a002c0148033113e013c54a81b108121dac0134033948e1a9c15b8cd28053050c01184f50026005400680b5020e0014014889f029e102401281b10d522a52014c0b5020e0adc0a74027816a291c01e4023802a003440180b50016004c011400d804e004c0058a47020e00cc110800d053e0b8c254809f04820604261400d802a00a4019800b0026291c11081c90d520b1c0a18229007215040028635020e13d430b860b019e053c3e28409056a0acc235865902c60d3c3c6879d01a62acc315872b0ece12fc249831b042a0a3400684d8806701240198015058e013e009810700161aa40b94049806601240028143005213d4544877d1246004c083800b0c2e00540a782c7000e147435480a7051a03d40b740338092001431a8143005213d4544877f0f1e318c3c2873d12a6129c32a8013020e185c3058015019e150413481b105de044c204840d0536002c385800b000a050c37e86bd090e160428f81bf02c900a6013800b00260f9401187bc802700a400a80130c4e004c00a8027004a1a9c44f86a9113a001430b8143152a00a427a80770f0a1cf43be88f9006606c4204800b04f21f341cb822d00ae0162014c013002a1f3400a80130052227c01380250d522a5444e804f0442001431a88030286182c00580931062080c3c6800102b20e5a027c00500260054014889f0c6a009c00588030c2e050c01286a9113a09a412b8093106100a6013800b002a004c40182810235004e01380150016013c0248419000a18d432a8143002613d4013800b04f2182c00a854100521964110878d01a62acc0e4872b00b20a9c14f82db00ae040c543834b06da0dbc1e94059897e04240684057853e0b740a7404f84360b1a009c027001609e4024841900ae016411083e50f7a013c00581e3000a18d413c86170286182c2a083d70cb21f3c3c6892300260a3417181090351004e31a8add0a16004a02cc0570092009c0058279000a005406783e50f7a0a84027814309da00a202bc01501a5013e2cb8345029a06cc027404987ca00e2014c005077a050a013c057002b00a400280270c2e050c3058019002a04fc0058c1d00ee1dfc3c780490812107c2158127046e210c41585830ca20362024cc9b000a00640244027803200140138851001615ca019c14309ea00142c28b8102822fea014c00b00f100660058336802b2fd40b6400d8afe05ba005c00b003200340a180050c2e0054014805d016e1f143d28033032a1f02014c0150286182c0058005001a0fcc1f383e9119e1f1c0618089015d00560068019001616b40028617028601ac02e87cd15660f8c02f8005001616b40a1801900d6015c083827b00b20954305800d07e61f1c3e0831b045a1f4414f813b05c6306c03f802900e600541024059801600340e38143022e001400c86350b5a0184305854517ce262c6198447168a2dac114879706b201641798487091216243d28701071a00cc0be87350df6059a02fc1430c16002c002800d07e6071c08b80190c6a16b4030854504be16dc6198447168a2dac37a835900b2) (ReplayFast.packedGroup 5 0x72c1f4896905a60fac1ef85e90bd624b438987150e320a5414b88f912461b8439e82f1003a12dc58685c10b7a0c641ab85390e4a09fc35f83ef07e200ba015c009001e165c008860907d200041ef88c3085a021c0204015801a015400d8025016e213c0158c1d00b221441f480bd001a018400a80b1093d018600680b3017e062c2d840598012139430e86350a92097c46d4055801a002400d8025016e0154007822701d601642b9806100c620340e8893b0119018e004800d004a006c02a80b7001e089c075806109ca016430e860904ba25a40e8816c80c300242b9861d1186165c304825d09d60d6c14980d680b3003405b8055001e023c0004055801a02dc023c0bd001a0fa4000803d016203240628c9a8057003404880b68037003401280b7014a00ac60e8047001e006c0168000808f003442787f904ce015442880bd0017011c0054055801213942c281d9151100ae00680b700ce02f2012c00d016e02f400680b70036007e067800080370254006c00d00aa016401c400d80aa003400d803e801b0034030822d07c6007c012400d8012098431a822d018e006c18f860900c6003443680290f1a00ac62d4063845a0154354801f058d018600d808a80b3006c000405580361e2a025c009069a0c0201dc1bb007609dc30085cf0b960162020c8ab06be22a201fc009063e21b410b80288057248c587402980023362013c009069a019200dc6670035002e041800a8037006c3ec80291691006e014802b00120984020826f004a1064308801b004e1dfc47e807f15660f940dd833f01be012c01d82770c02076c2bf834f032201ec3de402784c21064020826f0f1e2b3c02a401b8012010413782c700360c84040820d03a6009c54d809f001203f4066402b80520024130860900560b1c030806307ca01fc12f809d0f7a00fc559407f8442031a031c7cd0452200c01f807e80c300242728609136e1dfc3c7800d066d00ae30486350082098401583990d5201cc12f8025083219743c689231566018c139800700c1020602083990101006e020826f03760cfc06f804b0076076c1a7801b058d01fe55988fa80c70024354861d08ee12042208101137a26342f14061937a0332020c041119d014600481d3035a04f2020c4b90fb900fe1168033017500c602480ae805701cc01f4023809e01cc050401b8c0201fa009c3bf0c0a0e9c06580d100c20d3a004c0c30012004c3338050801300243ec80c307d621d2004c0410046004c01580b50062006c16380d3002600245a984fb016a106460e8609012e018c12f83e501ee091a031c0a7002602d40928093015601841a783d703ba))) (q (q (ReplayFast.packedGroup 4 0x4c12c80eb000a0eac30480110002023c06787a90ff607040154013800a0054017803e8017001400a802d007d00161f4857d00120fa400b800b000a0964078860900221ef40218ae0800b00241f4800b0c3215cc3ec80050f7a13ac10f81f6800b1e2c0068573024a0054002803d0062007435985fd0c020214009802700dd002e1f4801f00161f6200fc00907d21e943e28079002e0eac0e087d70f1600240418af500e60c84044401b802a07340278399003601cc2ed82b3056a043200ec03d0066015a00bc00d0f86005c0488c1c802f00343e180bd001200340208017003a007c27286190f86005401288510c12097c2a482470812011c04388b0808f0024006831f107e085c1ee88468083003402387c2805f049401e80b1019202145b8805c804b0054424805f0166007c2d6806100ea074c025834e802f0024006801d003e13942d68619002a00bc3fc802510a21824532877f0f0a1e3c39e80a504ce07a42a5882b056215fc0d681d3002e0b240268050805f0034004801d003e139430c80150092009442886090c621dfc3c7802103d20ac450b4025909201da00fc00d0f8602f4006884f0f86007c00ec00d00d1006e0e6804f00e60e64066818d04e2116200ac00d0012187405b80250036015400a822701d60964015858509ca) (ReplayFast.packedGroup 3 0x2d455981bb03aa00a43068619000a106400587bd09d60ccc3bf878f0cba28f431987c11ac2008c17c400b8012003400b8001001e1f7401c80b5000a10640018045002a00a4306861900161f5c27282470a660302005c1cd07320262002c00d0012049400b8001001e1f740018045007200a405a860d0c3200d4010801b0f821ef43eb84eb066607443bf89690f1e038c0068017001e195402280b50c1a08d431d81a68003002400b80150756001400087c50f4a00e401f80cf005e07043eb4001800a0054005800107be02c400988ab016601b402f8019017d004e00a81d5074a1fa41a782ad00f9002e00480170016)) (q (ReplayFast.packedGroup 2 0x2acc014800303760114002800b0fae07341cc847f08ee038c0038011019a2d4c4ac80490075002e0068009000a005c000800f0fba000c0228039002a02d455981bb0052183430c84e50396152447e8969048e236c3c280e3081218ec39e8479006e1f02002c00d0012005c000800f0fba000c0228039002a) (ReplayFast.packedGroup 1 0x1a00540008221183a012402d8003016a2acc01480710066014c035815a800700345f880018012003400b8015000202d4007860d0fba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459767 : (runProg 6 (evenMask 217) (s2459767,get4 s2459767 0) p2459767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h44 h60 h64 h66 h76 h90 h91 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2459767 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u90 Z1328 90),(R u101 Z2316 101),(R u121 Z2939 121)⟩,⟨⟨(R u66 Z484 66),Z4118,(R u66 Z484 66),(R u66 Z484 66)⟩,Z1541,(R Z2487 u108 108),(R Z3233 u64 64)⟩,⟨Z794,Z1749,Z2674,Z3534⟩,⟨Z1103,(R u101 (R u71 Z1999 71) 101),Z2808,Z3860⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z1394,Z2358,(R u121 Z3036 121)⟩,⟨⟨Z635,Z4139,Z635,Z635⟩,Z1581,Z2567,Z3300⟩,⟨(R u90 Z905 90),(R (R Z1817 u67 67) u97 97),(R u101 Z2729 101),Z3639⟩,⟨(R u71 Z1158 71),Z2060,Z2847,Z3884⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4068,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1494 u89 89),Z2382,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z707 7),Z4161,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1607,Z2623,Z3335⟩,⟨Z971,(R u37 Z1875 37),Z2764,Z3746⟩,⟨Z1191,(R (R Z2169 u108 108) u122 122),(R Z2884 u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1521 u26 26),(R u44 Z2436 44),Z3183⟩,⟨(R u71 Z751 71),Z1647,Z2650,Z3452⟩,⟨Z1028,(R u101 Z1933 101),Z2788,Z3805⟩,⟨Z1217,(R u60 (R u44 Z2235 44) 60),Z2909,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3994,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2329,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z519 u27 27),Z4124,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1546,(R u57 Z2497 57),Z3257⟩,⟨Z804,(R u66 Z1753 66),Z2680,Z3596⟩,⟨Z1124,Z2028,Z2815,Z3866⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4016,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u60 Z1414 60),Z2365,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z674,Z4143,Z674,Z674⟩,(R u91 Z1585 91),Z2583,Z3310⟩,⟨(R u66 Z909 66),Z1831,(R u101 Z2738 101),Z3663⟩,⟨(R u71 Z1167 71),(R u121 Z2102 121),Z2856,Z3899⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4072,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1499 u89 89),Z2404,(R u121 Z3138 121)⟩,⟨(R u7 Z719 7),Z1627,Z2633,Z3372⟩,⟨Z996,(R u101 Z1891 101),Z2768,Z3756⟩,⟨Z1196,(R Z2217 u108 108),Z2888,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4105,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1529,Z2463,Z3188⟩,⟨Z768,Z1656,(R u60 Z2655 60),Z3489⟩,⟨Z1051,(R u101 Z1937 101),Z2793,Z3824⟩,⟨Z1222,(R u60 (R u44 Z2242 44) 60),(R u57 Z2915 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4001,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u91 Z1373 91),Z2341,(R u57 Z2952 57)⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,Z1556,(R u121 Z2519 121),Z3261⟩,⟨Z864,(R u66 Z1757 66),Z2689,Z3613⟩,⟨Z1128,Z2049,Z2832,Z3875⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,(R u91 Z1425 91),Z2369,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,(R u91 Z1590 91),(R Z2592 u122 122),(R Z3315 u124 124)⟩,⟨(R Z938 u27 27),Z1848,Z2748,Z3670⟩,⟨(R u71 Z1174 71),Z2142,Z2862,Z3927⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1504,Z2414,(R u121 Z3149 121)⟩,⟨(R u71 Z736 71),(R Z1631 u64 64),Z2642,Z3385⟩,⟨Z1017,Z1905,Z2772,Z3778⟩,⟨Z1200,(R Z2221 u108 108),Z2895,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4109,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1533 90),Z2470,(R Z3205 u122 122)⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),Z2660,Z3506⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 Z1941 101),Z2797,Z3828⟩,⟨Z1226,(R u37 Z2291 37),(R u57 Z2920 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 (R Z1389 u89 89) 91),Z2348,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,Z1568,Z2562,Z3293⟩,⟨(R (R Z889 u2 2) u26 26),Z1787,Z2700,Z3617⟩,⟨(R u7 Z1145 7),Z2054,Z2837,Z3880⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,Z1470,Z2373,(R u57 Z3111 57)⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,Z1595,Z2616,Z3321⟩,⟨(R u91 Z952 91),(R Z1868 u108 108),Z2757,Z3696⟩,⟨Z1184,(R (R Z2164 u108 108) u122 122),Z2872,Z3937⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1514,Z2427,(R Z3179 u64 64)⟩,⟨(R u71 Z745 71),Z1636,Z2646,Z3427⟩,⟨Z1021,(R u37 Z1909 37),Z2781,Z3786⟩,⟨Z1210,(R u60 (R u44 Z2229 44) 60),Z2901,(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1537 90),(R Z2483 u108 108),(R Z3210 u122 122)⟩,⟨Z780,Z1726,(R u60 Z2664 60),Z3515⟩,⟨Z1089,(R u37 (R u7 Z1973 7) 37),Z2802,Z3837⟩,⟨Z1231,(R u101 Z2307 101),(R u57 Z2929 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3990,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u90 Z1331 90),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨(R u90 Z485 90),Z4120,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1543 90),Z2488,(R Z3234 u64 64)⟩,⟨Z798,Z1750,Z2676,Z3545⟩,⟨Z1114,(R u101 (R u71 Z2000 71) 101),Z2810,Z3861⟩⟩,⟨⟨⟨Z161,Z4012,Z161,Z161⟩,Z1411,Z2359,(R u121 Z3037 121)⟩,⟨⟨Z641,Z4140,Z641,Z641⟩,Z1582,Z2568,Z3304⟩,⟨(R u66 Z906 66),Z1818,(R u101 Z2732 101),Z3645⟩,⟨(R u71 Z1161 71),(R u57 Z2074 57),Z2850,Z3886⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4069,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1495 u89 89),Z2385,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4163,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1608,Z2624,Z3339⟩,⟨Z992,(R u37 Z1879 37),Z2765,Z3752⟩,⟨Z1193,Z2170,(R Z2885 u64 64),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4101,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1525 u26 26),(R u44 Z2446 44),(R Z3184 u64 64)⟩,⟨Z758,Z1653,Z2651,Z3458⟩,⟨Z1032,(R u101 Z1934 101),Z2790,Z3816⟩,⟨Z1219,(R u60 (R u44 Z2237 44) 60),Z2910,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3995,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2332,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u91 Z538 91),Z4125,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1550,(R u57 Z2499 57),Z3258⟩,⟨(R Z805 u76 76),(R u66 Z1754 66),Z2683,Z3602⟩,⟨Z1125,Z2031,Z2817,Z3868⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4050,(R u66 Z183 66),(R u66 Z183 66)⟩,(R (R Z1415 u26 26) u27 27),Z2366,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z675,Z4145,Z675,Z675⟩,(R u91 Z1586 91),(R Z2588 u122 122),(R Z3311 u124 124)⟩,⟨(R u90 (R u66 Z910 66) 90),(R u44 Z1836 44),(R u101 Z2740 101),Z3665⟩,⟨(R u71 Z1169 71),Z2117,Z2858,Z3901⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1500,Z2409,(R u121 Z3142 121)⟩,⟨(R u7 Z720 7),(R Z1628 u64 64),Z2636,Z3380⟩,⟨Z1002,(R u101 Z1892 101),Z2769,Z3757⟩,⟨Z1197,(R Z2218 u108 108),Z2889,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4106,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1530,Z2464,Z3199⟩,⟨Z770,Z1657,(R u60 Z2656 60),Z3498⟩,⟨Z1058,(R u101 Z1938 101),Z2794,Z3825⟩,⟨Z1223,(R u60 (R u44 Z2243 44) 60),(R u57 Z2916 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4002,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u91 Z1375 91),Z2343,(R u57 Z2954 57)⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,Z1557,(R u121 Z2525 121),Z3262⟩,⟨Z868,(R u66 Z1758 66),Z2692,Z3614⟩,⟨Z1129,Z2050,Z2833,Z3876⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4057,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u90 Z1431 90),Z2370,Z3105⟩,⟨⟨Z685,Z4152,Z685,Z685⟩,(R u91 Z1591 91),(R Z2593 u122 122),(R Z3316 u124 124)⟩,⟨(R Z943 u27 27),(R Z1865 u108 108),Z2753,Z3689⟩,⟨(R u71 Z1175 71),Z2148,Z2863,Z3929⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4078,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1508,Z2415,(R u121 Z3150 121)⟩,⟨(R u71 Z739 71),(R Z1632 u64 64),Z2643,Z3386⟩,⟨Z1018,(R u37 Z1906 37),Z2773,Z3780⟩,⟨Z1202,Z2222,Z2896,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4110,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1534,Z2475,(R Z3206 u122 122)⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3508⟩,⟨Z1076,Z1957,Z2798,Z3829⟩,⟨Z1227,(R u37 Z2294 37),(R u57 Z2923 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 (R Z1390 u89 89) 91),Z2349,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4135,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1569,Z2563,Z3294⟩,⟨(R u90 Z901 90),Z1799,(R u37 Z2703 37),Z3619⟩,⟨(R u7 Z1146 7),Z2055,Z2839,Z3881⟩⟩,⟨⟨⟨Z289,Z4063,Z289,Z289⟩,Z1471,Z2374,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,(R u91 Z1597 91),Z2618,Z3322⟩,⟨(R u91 Z961 91),(R Z1869 u108 108),Z2758,Z3710⟩,⟨Z1186,(R (R Z2166 u108 108) u122 122),(R Z2880 u64 64),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4091,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1515,Z2432,(R Z3180 u64 64)⟩,⟨(R u71 Z746 71),Z1641,Z2647,Z3439⟩,⟨Z1022,(R u37 Z1912 37),Z2783,Z3787⟩,⟨Z1212,(R u60 (R u44 Z2231 44) 60),Z2906,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4115,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u90 Z1538 90),(R Z2484 u108 108),Z3211⟩,⟨Z783,Z1729,(R u60 Z2665 60),Z3519⟩,⟨Z1094,(R u37 (R u7 Z1974 7) 37),Z2803,Z3854⟩,⟨(R u57 Z1254 57),(R u101 Z2310 101),(R u121 Z2935 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3991,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u90 (R Z1335 u89 89) 90),(R u101 Z2320 101),(R u121 Z2942 121)⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4121,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R u90 Z1544 90),(R u57 Z2490 57),Z3239⟩,⟨Z799,(R u66 Z1751 66),Z2677,Z3581⟩,⟨Z1117,Z2011,Z2811,Z3862⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4013,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u60 Z1412 60),Z2361,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4141,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1583,Z2570,Z3305⟩,⟨(R u90 (R u66 Z907 66) 90),(R u44 Z1820 44),(R u101 Z2734 101),Z3651⟩,⟨(R u71 Z1163 71),(R u121 Z2093 121),Z2853,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4070,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1496 u89 89),Z2388,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4164,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1611,Z2627,Z3341⟩,⟨Z993,(R u37 Z1880 37),Z2766,Z3753⟩,⟨Z1194,Z2211,Z2886,(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4103,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u90 Z1527 90),(R u44 Z2448 44),Z3186⟩,⟨Z761,Z1654,(R u60 Z2652 60),Z3469⟩,⟨(R Z1044 u5 5),(R u101 Z1935 101),Z2791,Z3820⟩,⟨Z1220,(R u60 (R u44 Z2239 44) 60),Z2911,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3997,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2335,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z4128,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,Z1553,(R u57 Z2503 57),Z3259⟩,⟨(R Z806 u76 76),Z1755,Z2685,Z3604⟩,⟨Z1126,Z2033,Z2824,Z3873⟩⟩,⟨⟨⟨Z186,Z4053,Z186,Z186⟩,(R u91 (R u90 Z1421 90) 91),Z2367,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z676,Z4146,Z676,Z676⟩,Z1588,(R Z2589 u122 122),(R Z3312 u124 124)⟩,⟨Z917,Z1845,(R u101 Z2742 101),Z3666⟩,⟨(R u71 Z1171 71),(R u44 Z2119 44),Z2859,Z3921⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1502,Z2411,(R u121 Z3143 121)⟩,⟨(R u7 Z725 7),(R Z1629 u64 64),Z2639,Z3382⟩,⟨Z1006,(R u101 Z1901 101),Z2770,Z3775⟩,⟨Z1198,(R Z2219 u108 108),Z2891,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4107,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1531 90),Z2465,Z3200⟩,⟨Z771,Z1658,(R u60 Z2658 60),Z3500⟩,⟨(R (R Z1070 u69 69) u81 81),(R u101 Z1939 101),Z2795,Z3826⟩,⟨Z1224,Z2276,(R u57 Z2918 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4003,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u91 Z1384 91),Z2345,Z2999⟩,⟨⟨Z602,Z4132,Z602,Z602⟩,Z1562,(R (R Z2537 u81 81) u97 97),Z3263⟩,⟨Z871,Z1765,(R Z2695 u124 124),Z3615⟩,⟨(R u7 Z1137 7),Z2051,Z2834,Z3877⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4059,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1447,Z2371,(R u57 Z3106 57)⟩,⟨⟨Z687,Z4153,Z687,Z687⟩,(R u91 Z1592 91),Z2594,Z3318⟩,⟨(R u91 Z948 91),(R Z1866 u108 108),Z2754,Z3690⟩,⟨Z1182,Z2150,Z2865,Z3931⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,Z1509,Z2418,Z3158⟩,⟨(R u71 Z740 71),Z1634,Z2644,Z3388⟩,⟨Z1019,(R u37 Z1907 37),Z2776,Z3783⟩,⟨Z1205,(R u44 Z2225 44),Z2897,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z386,Z4112,Z386,Z386⟩,Z1535,Z2476,(R Z3207 u122 122)⟩,⟨Z777,Z1712,(R u60 Z2662 60),Z3509⟩,⟨Z1087,(R u37 (R u7 Z1962 7) 37),Z2799,Z3830⟩,⟨Z1228,Z2299,(R u57 Z2926 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4008,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 (R Z1391 u89 89) 91),Z2351,(R u57 Z3010 57)⟩,⟨⟨(R Z625 u5 5),Z4136,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1579 u27 27),Z2564,Z3298⟩,⟨Z903,(R (R Z1813 u67 67) u97 97),(R u37 Z2710 37),Z3620⟩,⟨(R u7 Z1148 7),Z2056,Z2841,Z3882⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4064,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1475,Z2375,(R u57 Z3116 57)⟩,⟨⟨Z704,Z4158,Z704,Z704⟩,(R u91 Z1598 91),Z2619,Z3324⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1870 u108 108),Z2760,Z3733⟩,⟨Z1187,(R (R Z2167 u108 108) u122 122),(R Z2881 u64 64),(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1516,Z2434,(R Z3181 u64 64)⟩,⟨(R u71 Z748 71),Z1642,Z2648,Z3441⟩,⟨Z1023,(R u37 Z1913 37),Z2784,Z3789⟩,⟨Z1213,(R u44 Z2232 44),Z2907,Z3960⟩⟩,⟨⟨⟨Z440,Z4116,Z440,Z440⟩,(R u90 Z1539 90),Z2485,Z3231⟩,⟨Z787,(R Z1734 u2 2),Z2666,Z3522⟩,⟨Z1098,(R u101 (R u71 Z1988 71) 101),Z2804,Z3858⟩,⟨(R u90 Z1325 90),(R u101 Z2311 101),(R u121 Z2936 121),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3993,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2325,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z493,Z4122,Z493,Z493⟩,(R u90 Z1545 90),(R u57 Z2493 57),Z3241⟩,⟨Z800,Z1752,Z2679,Z3589⟩,⟨Z1123,Z2025,Z2813,Z3864⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4015,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u60 Z1413 60),Z2362,(R u121 Z3039 121)⟩,⟨⟨Z652,Z4142,Z652,Z652⟩,(R u91 Z1584 91),Z2574,Z3306⟩,⟨(R u90 Z908 90),(R u44 Z1829 44),(R u101 Z2736 101),Z3661⟩,⟨(R u71 Z1165 71),(R u121 Z2096 121),Z2855,Z3897⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1498 u89 89),Z2392,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4167,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1612,Z2632,Z3353⟩,⟨Z995,(R u37 (R Z1888 u5 5) 37),Z2767,Z3754⟩,⟨Z1195,Z2214,Z2887,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1528,Z2450,Z3187⟩,⟨Z764,Z1655,Z2654,Z3472⟩,⟨(R Z1049 u5 5),(R u101 Z1936 101),Z2792,Z3823⟩,⟨Z1221,(R u60 (R u44 Z2240 44) 60),(R u57 Z2914 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3998,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R (R u90 Z1340 90) u122 122),Z2339,(R u57 Z2951 57)⟩,⟨⟨(R u44 Z564 44),Z4129,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1555,(R u121 Z2516 121),Z3260⟩,⟨(R u1 Z814 1),(R u66 Z1756 66),Z2686,Z3610⟩,⟨Z1127,Z2048,Z2829,Z3874⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,(R u91 (R u90 Z1422 90) 91),Z2368,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1589,(R Z2591 u122 122),(R Z3313 u124 124)⟩,⟨Z924,Z1847,(R u101 Z2745 101),Z3668⟩,⟨(R u71 Z1172 71),(R u44 Z2128 44),Z2860,Z3923⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4075,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1503,Z2412,(R u121 Z3144 121)⟩,⟨(R u71 Z733 71),(R Z1630 u64 64),Z2641,Z3384⟩,⟨Z1016,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2771,Z3776⟩,⟨Z1199,(R Z2220 u108 108),Z2892,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4108,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1532 90),Z2469,Z3204⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),Z2659,Z3501⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z1940 101),Z2796,Z3827⟩,⟨Z1225,(R u37 Z2278 37),(R u57 Z2919 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 (R Z1388 u89 89) 91),Z2346,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z605,Z4133,Z605,Z605⟩,Z1563,Z2541,Z3292⟩,⟨Z877,Z1773,(R Z2698 u124 124),Z3616⟩,⟨(R u7 Z1139 7),Z2053,Z2836,Z3879⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4060,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1469,Z2372,(R u57 Z3110 57)⟩,⟨⟨Z699,Z4154,Z699,Z699⟩,Z1594,Z2615,Z3319⟩,⟨Z950,Z1867,Z2755,Z3691⟩,⟨Z1183,Z2161,Z2866,Z3935⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4085,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1510,Z2420,Z3178⟩,⟨(R u71 Z742 71),Z1635,Z2645,Z3390⟩,⟨Z1020,(R u37 Z1908 37),Z2780,Z3784⟩,⟨Z1209,(R u60 (R u44 Z2226 44) 60),Z2898,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4113,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1536,(R Z2482 u108 108),(R Z3209 u122 122)⟩,⟨Z778,Z1724,Z2663,Z3510⟩,⟨Z1088,(R u37 (R u7 Z1971 7) 37),Z2800,Z3833⟩,⟨Z1229,(R u101 Z2304 101),(R u57 Z2927 57),Z3983⟩⟩⟩,⟨⟨⟨⟨Z141,Z4009,Z141,Z141⟩,(R u91 (R Z1393 u89 89) 91),Z2356,(R u57 Z3011 57)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u91 Z1580 91),Z2565,Z3299⟩,⟨(R u90 (R u66 Z904 66) 90),(R (R Z1814 u67 67) u97 97),Z2722,Z3635⟩,⟨(R u7 Z1149 7),Z2057,Z2843,Z3883⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,Z1487,Z2380,(R u57 Z3117 57)⟩,⟨⟨Z705,Z4160,Z705,Z705⟩,Z1606,Z2621,Z3328⟩,⟨Z970,(R u37 Z1873 37),Z2762,Z3742⟩,⟨Z1189,(R Z2168 u122 122),(R Z2883 u64 64),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1520,Z2435,(R Z3182 u64 64)⟩,⟨(R u71 Z749 71),Z1643,(R u60 Z2649 60),Z3443⟩,⟨Z1025,(R u101 Z1932 101),Z2786,Z3801⟩,⟨Z1215,(R u60 (R u44 Z2233 44) 60),Z2908,Z3961⟩⟩,⟨⟨⟨(R u90 (R u66 Z483 66) 90),Z4117,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,Z1540,(R Z2486 u108 108),(R Z3232 u64 64)⟩,⟨Z788,(R Z1735 u2 2),(R u60 Z2667 60),Z3531⟩,⟨Z1102,(R u101 (R u71 Z1997 71) 101),Z2806,Z3859⟩,⟨(R u90 Z1326 90),(R u101 Z2313 101),(R u121 Z2937 121),Z3988⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459767 ok2459767)
