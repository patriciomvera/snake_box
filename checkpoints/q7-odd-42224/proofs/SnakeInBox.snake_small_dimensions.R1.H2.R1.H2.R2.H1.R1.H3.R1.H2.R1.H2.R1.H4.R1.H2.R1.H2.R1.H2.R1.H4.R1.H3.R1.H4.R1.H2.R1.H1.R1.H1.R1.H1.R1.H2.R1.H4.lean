import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902597) (lf 14228676692) (lf 29139809902597) (lf 29139809902597)) (lf 811075) (lf 15772442787)) (node (node (lf 647215) (lf 3408231) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 1925327) (lf 15772442795)) (node (node (lf 117110136348821) (lf 15033171975) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 12544182333624451366932) (lf 2056371)) (node (node (lf 6375596059) (lf 109962706092076) (lf 6375596059) (lf 6375596059)) (lf 8389140539) (lf 139103322218715) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 126457259802696) (lf 99517145063557) (lf 99517145063557)) (lf 125908377215173) (lf 61029808365639)) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 14832738501) (lf 15906676909)) (node (node (lf 819742003801809030) (lf 13087473688) (lf 819742003801809030) (lf 819742003801809030)) (lf 1387137825643986964) (lf 12618104422856315682838) (lf 8389615675)) (node (node (lf 53330676293663) (lf 13893009460) (lf 53330676293663) (lf 53330676293663)) (lf 8388976669) (lf 8265136760400524181660) (lf 3227913))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 1035941177349128326) (lf 57731139051561)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 1712209) (lf 17114718443)) (node (node (lf 1269787) (lf 10469531676) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 14564368537) (lf 8389501021)) (node (node (lf 88521223381137) (lf 125356540198966) (lf 88521223381137) (lf 88521223381137)) (lf 96111964126363120197550110) (lf 1843297) (lf 3522841))) (node (node (node (lf 110511187370117) (lf 3277149) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 12214255623) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 696403) (lf 130857723101360)) (node (node (lf 88521223397517) (lf 13087604776) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 14698569883) (lf 115457138711704186097745982)) (node (node (lf 6644097059) (lf 12885450816) (lf 6644097059) (lf 6644097059)) (lf 7084410014100092207262) (lf 1013431976714764496) (lf 3506473)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 15302418532) (lf 55528357404677) (lf 55528357404677)) (lf 1859779) (lf 55531981545509)) (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 59930565189677)) (node (node (lf 7822230220957885309074) (lf 15436144742) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12282405043) (lf 121510599237781) (lf 137454121795762)) (node (node (lf 10805829783) (lf 123156845821996) (lf 10805829783) (lf 10805829783)) (lf 3959791645) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 14228774996) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 108203214782563847118569510)) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (lf 1062946280693858444) (lf 14832738445) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (lf 12148056213) (lf 5973385289) (lf 17114833147)) (node (node (lf 35736342700049) (lf 126455917625396) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956091) (lf 69825498701915) (lf 3244303))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 102815008792731) (lf 13892812828) (lf 102815008792731) (lf 102815008792731)) (lf 1581239) (lf 14564270233) (lf 16980590812)) (node (node (lf 123705863938193) (lf 105565599039546) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 70925010329681) (lf 3522847))) (node (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 86321931657363) (lf 12885426183) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 679955) (lf 974947)) (node (node (lf 121506840682645) (lf 116559507521576) (lf 121506840682645) (lf 121506840682645)) (lf 138001528610971) (lf 53332555817045) (lf 140204578693311)) (node (node (lf 11476967587) (lf 13893107776) (lf 11476967587) (lf 11476967587)) (lf 4362592289) (lf 1013430876934635680) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 16913031292) (lf 95119098552483) (lf 95119098552483)) (lf 55531042054213) (lf 13134550210374361710628)) (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 7315529805) (lf 15906726117)) (node (node (lf 30238247673875) (lf 85772107743256) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 990910679573217428) (lf 974951)) (node (node (lf 12819095707) (lf 139649520484396) (lf 12819095707) (lf 12819095707)) (lf 4362510365) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 15302516836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412634141899923931268) (lf 1071984270166999206)) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (lf 4228243499) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 10330573015638421438472) (lf 138548666662936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638307581975) (lf 5973286937) (lf 17114816747)) (node (node (lf 87045020344130017658339344) (lf 105565330604086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956079) (lf 8523604059) (lf 3358995))) (node (node (node (lf 40134925950981) (lf 3539285) (lf 40134925950981) (lf 40134925950981)) (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 99135164195684672269221896) (lf 15638257833)) (node (node (lf 46730922074131) (lf 10469212167) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 123709085556881) (lf 16040960233)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (lf 12953493673) (lf 6376087635) (lf 70927023824959)) (node (node (lf 123708011454609) (lf 12482895930) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117023) (lf 106389051217826615441096736) (lf 3178789))) (node (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (lf 11879653543) (lf 745551) (lf 109412288176133265261609002)) (node (node (lf 117110136283283) (lf 13422362631) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 981901281160872082) (lf 1007699)) (node (node (lf 990879889489084564) (lf 138549740404776) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126004372998078634) (lf 68725987057749) (lf 140204511576254)) (node (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806492703664705503264) (lf 6778806307) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 13893173320) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 2214731785) (lf 3309935) (lf 2214731785) (lf 2214731785)) (lf 95119232770189) (lf 14027432133) (lf 130307900350637)) (node (node (lf 3691192343) (lf 100065759117336) (lf 3691192343) (lf 3691192343)) (lf 6863008549520194945170) (lf 5570617367) (lf 1900760)) (node (node (lf 14966841503) (lf 12080144436) (lf 14966841503) (lf 14966841503)) (lf 8389140509) (lf 121510330736797) (lf 3522821))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 17046683727) (lf 1368103) (lf 1368103)) (lf 6912811079) (lf 1908841)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 1712335) (lf 69826438291503)) (node (node (lf 14563877013) (lf 98966515908636) (lf 14563877013) (lf 14563877013)) (lf 11437512780695877238806) (lf 53332287234073) (lf 16846119099)) (node (node (lf 123705863954589) (lf 12214460470) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 140202699612319) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 15638241481)) (node (node (lf 46731190542357) (lf 11543085063) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 14027399313) (lf 15906709713)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581225) (lf 16846135515) (lf 69826438225983)) (node (node (lf 8265006124671624741008) (lf 125356808634426) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866543) (lf 123710025212121) (lf 3375401))) (node (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609451) (lf 1679555) (lf 15906726059)) (node (node (lf 117108257235077) (lf 1105999) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 46734814781461) (lf 679987)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (lf 9224227823600260169882) (lf 68725718556749) (lf 70927023841345)) (node (node (lf 55528088969251) (lf 13423370312) (lf 55528088969251) (lf 55528088969251)) (lf 106115624206496) (lf 15772459235) (lf 3359031))))) (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 15033172035) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 1794243) (lf 9224444023324234498218)) (node (node (lf 117110136283269) (lf 15033491552) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 4228112407) (lf 11543371820) (lf 4228112407) (lf 4228112407)) (lf 3959857197) (lf 123709890977949) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 138551887888456) (lf 125905424130181) (lf 125905424130181)) (lf 117111478853765) (lf 108203214782563847118798918)) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 15906480325) (lf 16980484301)) (node (node (lf 819742003734659206) (lf 109961363914776) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170917) (lf 12618104422855913029654) (lf 8523833451)) (node (node (lf 35736342732825) (lf 116560312827956) (lf 35736342732825) (lf 35736342732825)) (lf 11658900732827557789724) (lf 9298167940976811278492) (lf 3326217))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 138552693194836) (lf 56628540153895) (lf 56628540153895)) (lf 1646665) (lf 1621353597059760200)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 53331750395977) (lf 16040943791)) (node (node (lf 10404224882845128286226) (lf 13087506460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282290327) (lf 15101272265) (lf 14020102025499227553884)) (node (node (lf 106113677893785) (lf 126456051843126) (lf 106113677893785) (lf 106113677893785)) (lf 96114251527134608856825886) (lf 53332690051153) (lf 3195163))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (lf 57727112224777) (lf 7969930299079227113608) (lf 1908937)) (node (node (lf 46732801122309) (lf 12214919222) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 6107603027) (lf 130857454665904)) (node (node (lf 121506840682651) (lf 109962437656616) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124557991190806554) (lf 16846119067) (lf 115457138711701987074490430)) (node (node (lf 6644129827) (lf 13087801408) (lf 6644129827) (lf 6644129827)) (lf 9371810785588483047582) (lf 1013431976714764448) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 15435874371) (lf 55528894275589) (lf 55528894275589)) (lf 1613893) (lf 59930162274341)) (node (node (lf 1695889) (lf 3228009) (lf 1695889) (lf 1695889)) (lf 1053944579064430763) (lf 1679437) (lf 68726792429645)) (node (node (lf 7822230218758660702340) (lf 16912449543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840499) (lf 119311307415701) (lf 8523800679)) (node (node (lf 12819112095) (lf 125355869110316) (lf 12819112095) (lf 12819112095)) (lf 8389091373) (lf 123709890928845) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 15033172047) (lf 125906229436549) (lf 125906229436549)) (lf 125907840311429) (lf 108203214782563297027211302)) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 15906480269) (lf 139104127590573)) (node (node (lf 10330573015638421454868) (lf 123155503644696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 99517749035156) (lf 5973385241) (lf 16980599019)) (node (node (lf 53328528744465) (lf 138550545711156) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 8523620447) (lf 3260687))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 12396644407632502292496) (lf 140203773485287)) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (lf 12282306713) (lf 1008925627771322520) (lf 139105000063196)) (node (node (lf 123708011454621) (lf 12482797626) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 24740957888517) (lf 3473761) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 117108257235091) (lf 12886007872) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 14698586323) (lf 974931)) (node (node (lf 121506840682637) (lf 123156577386536) (lf 121506840682637) (lf 121506840682637)) (lf 102816351084699) (lf 68725987057755) (lf 140203773386943)) (node (node (lf 15235063971) (lf 116561118134336) (lf 15235063971) (lf 15235063971)) (lf 8657575999) (lf 1859683) (lf 3277107)))) (node (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 17046683715) (lf 99517145063587) (lf 99517145063587)) (lf 46734143692805) (lf 13134568224772871192612)) (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 97318390292645) (lf 5436448781) (lf 16980484331)) (node (node (lf 1677910035) (lf 92369177608216) (lf 1677910035) (lf 1677910035)) (lf 12282388627) (lf 972894631594852500) (lf 7986798647)) (node (node (lf 14966579355) (lf 100067638165556) (lf 14966579355) (lf 14966579355)) (lf 8389140533) (lf 123709890863261) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 15436734566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670170696942895236) (lf 1044962122311188646)) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 647239) (lf 1957999)) (node (node (lf 14563877015) (lf 139648178307096) (lf 14563877015) (lf 14563877015)) (lf 11437260579116744491030) (lf 53332287332425) (lf 17114816731)) (node (node (lf 87046201075363972919820304) (lf 12214362166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956063) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 99135754527523827993837576) (lf 15638257865)) (node (node (lf 46732801122323) (lf 10470088732) (lf 46732801122323) (lf 46732801122323)) (lf 35737416572945) (lf 14027432081) (lf 16040960177)) (node (node (lf 102815008776339) (lf 138548935098396) (lf 102815008776339) (lf 102815008776339)) (lf 1581237) (lf 104576584825608357357961242) (lf 70927023726655)) (node (node (lf 7084274890716363292816) (lf 13893058618) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 106390194929471084095537184) (lf 3309861))) (node (node (node (lf 95118293049477) (lf 3375461) (lf 95118293049477) (lf 95118293049477)) (lf 11342749833) (lf 876623) (lf 16040960235)) (node (node (lf 86321931657349) (lf 13422878792) (lf 86321931657349) (lf 86321931657349)) (lf 7084346957107568115856) (lf 1744981) (lf 1007667)) (node (node (lf 990879889489084556) (lf 139649252048936) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126004372998078618) (lf 53332555767837) (lf 140203706269886)) (node (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 7181492323) (lf 3473717)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 97926681079912863791333380) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 3342703) (lf 3288473609) (lf 3288473609)) (lf 130303739125925) (lf 14832771277) (lf 139104127639725)) (node (node (lf 3691175955) (lf 102264782405656) (lf 3691175955) (lf 3691175955)) (lf 1482805) (lf 12618104422856315781190) (lf 2056315)) (node (node (lf 1318945) (lf 13087703092) (lf 1318945) (lf 1318945)) (lf 3557138461) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 73735) (lf 3293515) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 17047347326) (lf 30239321546787) (lf 30239321546787)) (lf 98531217785703672605851654) (lf 57731273498697)) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 1695943) (lf 13503516619794991923246)) (node (node (lf 10805780617) (lf 100066027552796) (lf 10805780617) (lf 10805780617)) (lf 11437512784544503480342) (lf 15101272277) (lf 9372081034554964132026)) (node (node (lf 106113677910169) (lf 13893025846) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 1008928926708908190) (lf 3424537))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 119311039013063) (lf 15638241449)) (node (node (lf 29138736029701) (lf 11543830572) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783085) (lf 15101206673) (lf 130857723298000)) (node (node (lf 981886983952621714) (lf 100066832859176) (lf 981886983952621714) (lf 981886983952621714)) (lf 1581209) (lf 14832853147) (lf 115457138711704186634747998)) (node (node (lf 8265006124671490523280) (lf 126456320278586) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866527) (lf 123710025212113) (lf 3408169))) (node (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 1794253) (lf 16040943843)) (node (node (lf 117110136316053) (lf 1695879) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 51132995510293) (lf 13651140118577370775602)) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (lf 4362559541) (lf 68725718556701) (lf 70927023611969)) (node (node (lf 55528894275619) (lf 647235) (lf 55528894275619) (lf 55528894275619)) (lf 565315) (lf 15369789603) (lf 3408183))))) (node (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 15033983072) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 1876069)) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 1925315) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 15301640199) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 119311307530437) (lf 1859763)) (node (node (lf 86441664369572614550798358) (lf 13892943916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 3959857181) (lf 139103053766869) (lf 3227907))) (node (node (node (lf 78582687194285503361908741) (lf 3342663) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 139651399532616) (lf 99517413499013) (lf 99517413499013)) (lf 125907571875973) (lf 108203214782563847118798886)) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907596) (lf 13758931085) (lf 16980484269)) (node (node (lf 1253401) (lf 10201194520) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 1777753) (lf 8523833435)) (node (node (lf 53328528777241) (lf 123157382692916) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 1826911) (lf 3162383))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120453701) (lf 15638257893)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 53331750395921) (lf 17114718439)) (node (node (lf 10404368998033204142098) (lf 109961632350236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 123709622395033) (lf 139105000063196)) (node (node (lf 123705863938201) (lf 138550679928886) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405495) (lf 70925010329693) (lf 3277083))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 1908905)) (node (node (lf 83417800140907063963435012) (lf 12482723847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686313) (lf 5704933395) (lf 129757943038128)) (node (node (lf 86322065875085) (lf 11274936360) (lf 86322065875085) (lf 86322065875085)) (lf 105015911211163) (lf 9224371956933029675162) (lf 115457101795695841518534718)) (node (node (lf 87650737709102135901454371) (lf 109964048269376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1581121) (lf 1013431976714698912) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 15436636262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412161093) (lf 13134568226422340206660)) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 5436448837) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 16912539772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 121510330671253) (lf 1040503)) (node (node (lf 14966595743) (lf 126455380754476) (lf 14966595743) (lf 14966595743)) (lf 8389091357) (lf 139103322218709) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 15034081376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182341) (lf 131407277777123)) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 8707854109071898083468) (lf 130307497500845)) (node (node (lf 10330573011789929414664) (lf 125354526933016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1499191) (lf 6510288969) (lf 16980599003)) (node (node (lf 53330676293657) (lf 139650057355316) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 6510338079) (lf 3293455))) (node (node (node (lf 22541666164741) (lf 3473749) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 48933166948361) (lf 1908967)) (node (node (lf 1220629) (lf 10200743943) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 14027432137) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 1499305) (lf 1794139) (lf 16980476124)) (node (node (lf 106113677861009) (lf 13087752250) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117047) (lf 70925010329633) (lf 3359011))) (node (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 647245) (lf 7449960547)) (node (node (lf 99516339626131) (lf 1105987) (lf 99516339626131) (lf 99516339626131)) (lf 12953460905) (lf 14295916691) (lf 974899)) (node (node (lf 121506572181645) (lf 125355600674856) (lf 121506572181645) (lf 121506572181645)) (lf 138001260044443) (lf 68725718605909) (lf 140204511707358)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 6913040483) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 17047249022) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715013) (lf 13134568226422339960868)) (node (node (lf 927837191354318982) (lf 3244399) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292621) (lf 6241755205) (lf 15906726061)) (node (node (lf 30238650343447) (lf 94568200896536) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 990909030104334484) (lf 974903)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 4362444829) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 16912449615) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 778319) (lf 69826438324327)) (node (node (lf 10805780629) (lf 92369446043676) (lf 10805780629) (lf 10805780629)) (lf 11437512784544503578662) (lf 53332287332377) (lf 17114816699)) (node (node (lf 88521357631641) (lf 13087719478) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148527) (lf 123710025195679) (lf 3277077))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 138553901154406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 99135754527527676485877768) (lf 15638257833)) (node (node (lf 15944596496389) (lf 11274616839) (lf 15944596496389) (lf 15944596496389)) (lf 11215841098488869093392) (lf 15101206729) (lf 16040927441)) (node (node (lf 120409073868947) (lf 139648446742556) (lf 120409073868947) (lf 120409073868947)) (lf 1482921) (lf 14967087323) (lf 69827243663455)) (node (node (lf 8264866511433774596240) (lf 116560715481146) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 106390194929471083827036192) (lf 3227943))) (node (node (node (lf 112710479093893) (lf 3391845) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 15906726115)) (node (node (lf 99516339658901) (lf 647175) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 51132995625029) (lf 811091)) (node (node (lf 990878240020267148) (lf 98967589650476) (lf 990878240020267148) (lf 990878240020267148)) (lf 1126004372998013082) (lf 68725987057741) (lf 1148555359906676926)) (node (node (lf 24741763391523) (lf 139650862661696) (lf 24741763391523) (lf 24741763391523)) (lf 12953575585) (lf 6913024035) (lf 3506485)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 123158724870216) (lf 95119098552453) (lf 95119098552453)) (lf 97926681115943859833552900) (lf 1062977070777794724)) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (lf 97318390243469) (lf 15906513101) (lf 16980484325)) (node (node (lf 3691241495) (lf 105563317338136) (lf 3691241495) (lf 3691241495)) (lf 3557187621) (lf 12618104422856315781142) (lf 8523849851)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 8389042221) (lf 139103053652125) (lf 3383707))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 123159530176596) (lf 56627600613411) (lf 56627600613411)) (lf 927851487757353094) (lf 57731273498665)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 1827023) (lf 13503584176538449985582)) (node (node (lf 14563942553) (lf 102265050841116) (lf 14563942553) (lf 14563942553)) (lf 12282388647) (lf 14564368585) (lf 2072701)) (node (node (lf 123705863954585) (lf 116560447045686) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672815) (lf 1144037465621381278) (lf 3473689))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 128107668906183) (lf 15638241481)) (node (node (lf 46730922074117) (lf 12080021511) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 8265082710607389065360) (lf 130857723297968)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 1384601) (lf 14967070931) (lf 115457138711704186634747966)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 123709890961617) (lf 3424553))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (lf 129204361732267) (lf 1925325) (lf 16846282987)) (node (node (lf 99516339626117) (lf 14227767303) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 12544200349672429731908) (lf 2056419)) (node (node (lf 6375612447) (lf 11543273516) (lf 6375612447) (lf 6375612447)) (lf 4362559533) (lf 105181121531399715726917660) (lf 70926889394241)) (node (node (lf 29140078370853) (lf 1695811) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 15772475619) (lf 3424567))))) (node (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15301640259) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 59930162520101)) (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 1925339) (lf 68726792478821)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 92484965266054652776169490) (lf 121510599237829) (lf 1728691)) (node (node (lf 10805829787) (lf 116559775957036) (lf 10805829787) (lf 10805829787)) (lf 8389091381) (lf 121510733455517) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 14227767375) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 108203214755541699262988326)) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (lf 1062944631225090188) (lf 15906611405) (lf 15906480301)) (node (node (lf 18143619768341) (lf 13892780056) (lf 18143619768341) (lf 18143619768341)) (lf 99517816152213) (lf 6510288981) (lf 8523833403)) (node (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 6510338139) (lf 3211535))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 125359358771296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 40136939708425) (lf 15638257893)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 53331750363153) (lf 16040911023)) (node (node (lf 87421711769747) (lf 10469629980) (lf 87421711769747) (lf 87421711769747)) (lf 1499317) (lf 15101272217) (lf 16980590828)) (node (node (lf 106113677893777) (lf 139650191573046) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405487) (lf 53332690051105) (lf 3326235))) (node (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 83418980840616371454885892) (lf 12483354682) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766673) (lf 745555) (lf 1007735)) (node (node (lf 121506572230805) (lf 13892911144) (lf 121506572230805) (lf 121506572230805)) (lf 138001528610987) (lf 1810525) (lf 140204578824415)) (node (node (lf 11208532131) (lf 12885549120) (lf 11208532131) (lf 11208532131)) (lf 4362592305) (lf 1013431976446263456) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 16912449603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505183301) (lf 13134568226422340206628)) (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 990910679573217476) (lf 8523800631)) (node (node (lf 10671579287) (lf 138550008840236) (lf 10671579287) (lf 10671579287)) (lf 4362510381) (lf 123709890928797) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 15301640271) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7822338331541218279556) (lf 1071984270166999238)) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1695823) (lf 139104127393965)) (node (node (lf 10330573015638421454856) (lf 126454038577176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307680279) (lf 6510288921) (lf 16980598971)) (node (node (lf 53330676293649) (lf 102266795671606) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 69825498701855) (lf 3326223))) (node (node (node (lf 40133852209157) (lf 3490133) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 99135754527527676485877828) (lf 15638257865)) (node (node (lf 29138736029715) (lf 10201653272) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 15101206733) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (lf 1499289) (lf 6376104027) (lf 2089087)) (node (node (lf 123705863905425) (lf 109963645616186) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117039) (lf 106390194929471084095537232) (lf 3457315))) (node (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (lf 11342766245) (lf 630851) (lf 7449960491)) (node (node (lf 117108525670547) (lf 1597575) (lf 117108525670547) (lf 117108525670547)) (lf 11879653521) (lf 14698569875) (lf 1007715)) (node (node (lf 720662262378037388) (lf 126455112319016) (lf 720662262378037388) (lf 720662262378037388)) (lf 855786745484361882) (lf 53332555767885) (lf 140204511707326)) (node (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (lf 4362477601) (lf 7181475939) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 13422420040) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 130304007577771) (lf 7315628109) (lf 139104127639781)) (node (node (lf 2080579607) (lf 98966247473176) (lf 2080579607) (lf 2080579607)) (lf 12550824083) (lf 990910679573102740) (lf 1908953)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 8389140525) (lf 139103053717709) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855876) (lf 16913129596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 909391) (lf 69826438324271)) (node (node (lf 10268876937) (lf 94568469331996) (lf 10268876937) (lf 10268876937)) (lf 11437512784544503578646) (lf 48933972287513) (lf 16846250171)) (node (node (lf 106113677910173) (lf 109963377180726) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148511) (lf 140202833862815) (lf 3375385))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754527527676485861384) (lf 1908965)) (node (node (lf 29139004497941) (lf 11275395112) (lf 29139004497941) (lf 29139004497941)) (lf 11215908654132681342992) (lf 123709085524113) (lf 16040927409)) (node (node (lf 837756402579759250) (lf 94569274638376) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482905) (lf 14832853203) (lf 69827243663423)) (node (node (lf 8265006124671624773784) (lf 123157785346106) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866551) (lf 106390194929469984315408416) (lf 3309863))) (node (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (lf 58826892337187) (lf 1695949) (lf 16846266603)) (node (node (lf 117108525703317) (lf 1695751) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 51132995624981) (lf 811059)) (node (node (lf 990879889489035404) (lf 100067101294636) (lf 990879889489035404) (lf 990879889489035404)) (lf 1126002723126591642) (lf 68725987057693) (lf 70927023841377)) (node (node (lf 29139809902627) (lf 13422362691) (lf 29139809902627) (lf 29139809902627)) (lf 12953460897) (lf 15504023779) (lf 3522869)))) (node (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 1892455)) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 14027432077) (lf 15906676941)) (node (node (lf 711652314142883974) (lf 10201096216) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557072917) (lf 12618104419557378146326) (lf 8389615723)) (node (node (lf 53328528793625) (lf 12080242740) (lf 53328528793625) (lf 53328528793625)) (lf 8389042205) (lf 9298167940976811344076) (lf 3178761))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 125358553464916) (lf 30239724216359) (lf 30239724216359)) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 1958095) (lf 16040943847)) (node (node (lf 7969714099905612644488) (lf 105563585773596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292327) (lf 119311307448473) (lf 8658067565)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672799) (lf 1144036915530023070) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 119311039013061) (lf 15638241449)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 1728595) (lf 1071986469257216176)) (node (node (lf 88521223397525) (lf 105564391079976) (lf 88521223397525) (lf 88521223397525)) (lf 864791196094234776) (lf 14967070875) (lf 115457138711704186634616894)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 123709622460577) (lf 3457321))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 1794255) (lf 16040943787)) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 12544200349672429731860) (lf 2056403)) (node (node (lf 2080595991) (lf 13087637548) (lf 2080595991) (lf 2080595991)) (lf 4362559517) (lf 123709890978005) (lf 3162371)) (node (node (lf 55528357437477) (lf 14227767363) (lf 55528357437477) (lf 55528357437477)) (lf 680003) (lf 15504007331) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2e2f6863d16ea2e7c3074bc98ace1d225e3c2f706712f1629e87189787166c2884bc1898e11525dfc8690bad2ef62f985f514dd2eee2b884fe97731bc427f4bb7822a044453f4bb584062e7617b8320909310445ce47ef8fde21245d9c321160f1be427f47df960e1f7a5d8c1190e2a0cda5c5c4390c4d29e617382db01291f0629c8b8a8f7722b43dd479b8f361f023d3c7a70105076e3948a3b0e56285452f8a4514f2076a59ac19302b52b6e329871894bf2b6c3948a150e5628ec52f81da8f2b1e543ef4af3810620fc45787a495b71ca457989f50e5e277c4aa8b35068e0d5c4e3893305fe0e9c38a8119034603642958ada975f127424d874c975b107c32e86168fbb22b43ee4bab844e0caa5d4c6450c312e9e06c8b8a950309b41f88a810fb920de41b8474974b1f7c44e87bc974704c45d0caab10912e7e43a87da973b17b43064af386a62cd244fc5ed09c21c442808af3108e230444f45c78b8e04aa5cdc04b04d92e6629a81ad02552e5e2b98b829727184437a8500970714cc5c94b358e521cac39789df142a28ec59a8b8313592e562088af8972710442814b8b834a2e2a5c8c543171f197438c4b8d8a6e2e2e02c8130971307cc1904b8781be14025c2c6670dc92e0e51d8a15070a0e0c4aa899114be20e6357874c8f1711d43c58838970301dc1544b7f847e0ed419a47bf90de1efa539c6fd0bf229cc3a24b7d95021eea5bdc283054d2de6389824306692dde01e803f06712dd631e824304cd2dce121863f04d12dc60ed874709422cd2429c8c110a508de18883c506e508be1178007046d202e3d5889710152dbe057809496db1b0434986da96d71afc2fe862e85bf0b7c04a4b698d2217e430b4b6781f2144a5b2c6fd0edd2d8e3948b1296670bc417080949067136404a47818f0220cc23a41db8e9a1d2434986a31665075e0eb808703b52d8604d809907e11d8e270851c8ec3114c04e844e8dcf1d8c373876096bf1bb4379875e909722b44254b5d8e1e0ee419b4b5b96a202545acc14907aa0dca5a8c27b16a12d5e210861696ab05345764b53906a11d25a8c3d306e12d3e1be89dc969b292c1cb8988969726bc1c1897696930f641ed8094968f1a744f74b4584fe0dda5a1c72f0e6a2962585c3c716152d062d5875e967f061c590c37306ee062c5904b3d85b2025259dc6630e312ce63948748966f1c0c2884b358e562cce39684888a8b13542a285e896630e3c1bd8978965f2b044594b2d879e0f4404a4b2b95521402594c39312612c9e2928af8964b0e3c1c9898e96470c5c18a801496430afc04a4b1f8bee185a58ec21506552c6e34e861896331a142b38744962f128c2508744962b1ca43a24b138d8a1dba588c73506f12c3e5448626879b0f343b74b0d880610142334b0b8792025243cc879113a2132584c2b903160252583c7950fe52c1625c84bb08d121d645b887496070f2c1b94b0187961dc257fc6a50e8d2bf6275851095f711a4233849908691e4e3c9886895f3138428047c391621f0a57bc2e505da25ea57ac6ab0e8d198610f866104e91f9645887e49403280400a4af389c21bea578c4d508d12bbe47f8a2901292bb627680ca90ef22b443b49cd939a239c00a4aeb85da1b8a574c6470e312b9e3ad8ae595822192571c33915c32a1c3ec4adf8bf6186a56ec19302b12b6e19b8ad982561fe63fc88c10f6d2b5e04184750f4e22c441a4ad58c9a1c62569c7030a0a186a568c58f0a212b3e29d8acd8cae1c62565c51509461d32564c72f158f166c3a44ac58e521d1a558c81510db21bc43648bf956222fa441c8ad1105200e3cd8802958715cc0d385d29583230445f4abf8e5e1c2255ec5ab0ba52aee46287fd915a1ff255cc8c5156f22b442b4ab589d61c22559c2430c492ac6460880e955f1a8417582a901521b923fbc79b0fed2ab63f78aab916e1ee2554c7970fe92a3e07584ed0a211e763ce8a230ee20d5c547899c954f227c37d479f8106017c3d288af0f3d2a96080832a8f5f01bc154479181061e443d74a8f870e0e4c5474aa38aee174a550c06f01692a7e1ac8962953b195c5484a9b8816140254cc6a1044e186254bc2cb0dc92a463508618909f0d5c4ce47978f2e213a546c2a9054a07a414648b5916e22d253ec4db0bc91e7653e876d0d8a288435987710f3a2a443a286850d4a1a744c08a1f151a2a561a389b6952713bc3844a918d8228644fc8a5f128a1d1c3528981072a0e24547c9e50796273a546ca8b06aa258a545c7130bda07fc121860f0c4a2a26439887f918221fa543c8c10ff12a16002800f04612a0e0f58602950322b44094a7f8002020c3c188b10f4d1e1e36887468f0b00043c3878494f7227443c479d933a1dc453e876d0d8a288435987470d0a1a9434e8981143e081c2f6860f10e61e7443f8a7f136e0f3453d4a7f8e261894121838f12c60d644f24a7d8eda1b1451087470d4a1a744c08a1f0c7a258c1aa8359133a29ee1c789e4902f1e6c40b4a798b0a165c2444a7789c213fa53ac8b7109129ce2c08591091129c6066832a94df000423a8785115620da536c58d0e891fc63c987f094d7136c17786e294d31fe419b4a67916e1fba532c3650549298e0e481b901291216242801494c31c5408c852f0a3d297e2c4859d0911297608e85ad075a296e28e86f9066d) (ReplayFast.packedGroup 6 0x31c0914c6780de0a82632c6ff0a21318e5018a2b120229fa623c4db0dc930d613f8c5700252d4e18b8c4700212c4618b8c250b320534008873706e52c3617384d701692c0e276850e942b299c3fd4a118e721592506c5f90e11282618883d71621281618b8315090528060a88739046d27e617d82fd0f09278e25384a30a2926d639c88ad06e5266e0a483d506dd25fe18883d712c31cd41b849438e6a2c0a16dc2db05ce23fa490c31715d923fe585809502920dba457c55b0e7222bc47dc31506ed23be37f851291a71c1c28a48c1926a080c4a748b785ee0cda458c2f7066922be39c8483115a0c5c1bb48ad82aa120a455c011111522a620185148fa31a8434a801310c5083e3bf87850fa220dc345820e914f0a9415086950d42004c0048232914b27a4141800913d209fc1418011111d228e0468b0c90171c54405401592060052450c90d11412276467889c912f238c44b488f91d6223a446c8df1119222e47f8a00910b2424445486f91a62212431c90710dd217e487886290b7235c42f480d91b6216a244c8f31019110647d8488880b0124202443f8976110221ec4bb087910ee25d843e87fb12cc1fe843a891323bc244401380261222004c009091100460088488802b281400a48a19422005244ec9210029225e4da8014911f278c00a488d93360052445ca0d002922164a1801490df282400a4863942a005242fc9610029216e4bf8014901b27e400a448389060052202c4050029101e203801488f311e400a440388060052204c40900291e3e406878e8f8f20343e347a3901a1e8a23ac86308e9020e43180828003218c0004789912e1e2241dc8ab11151f5645587d48f6722ac3d948239156208a40cc8b116a51e0e45887828f3322bc3cc418590320612012c81900491f8e40c87e28f6322b43d8482b915a20aa3d6c8b70f5920be437885a905b21bc41747a9913a1ea23d2c89d0f491fae44e88848f9f22744164671918219c22a9c8c10aa5079646081e4817b230405e46fb914a1bea3e6c8a70df51f2645486fa8f63228c37d47ad91421bea338c88d0ce11ea644786708aa7217c2a94475907611d2183c7eb060d07963e681e48f4b1f3c0f241858f92061205ec7b10179020e3d680828f331e94041478d8f52020a012c799004900063c680008f131e24000478f8f1e0002222c52d08892c8e2418b229803318c61a4bbd97fe30025dbc03d176d2d6e1888b5a94bb1c5452e4835896e20d25d3c40117792dc62998ba6967f100c5b84b0d81222cfa57dcb0d15f52a2e31e8a8a8f3f00ec3cf480b8a56202a539c40914e5318e1748c1c96f71a6c5bd4b5186222d4258ec30d16392d7617f8b5c848f00fc1234245807e091235ec4b70d79132625884c888370fec20d46bb896e1aea20ec3fb0839017e01d805e80bb00ec02e405b8076016a21dc0410875132e25884ca97e712fc5f9442f880610ba033c04300cd137625c84dc823f011408f4123808a048a090c0450241094e023825284a3011c1284257808e095a278c40709e110c620184308867100c2194a8388122a0a301c4090c0516fe25e85be8b7712f42dd45bd897a16f2220c405088110f6202843c8d9f12fc3674255808e095221fc405087d01a6021806897e30b045f84c618bda1892405c4e1023214723d5c7ab01050f0640583c08f071e0c0004c5f8822114a584c24304d120164608804815f02bc5844c5d8dee0c82553c8c1154d316e17582dd0129316613f837098af1cdc1b84c5589de032a41ac4750d7620d4458889298a70d941504c518ab215543b84c4f894e12a41524c4d808a011c1a24bf793a62fda625c7030dfe1a0a624c311188f1cdc1418370988b1b043b74c439226080c4964c418936129c3704c3f815a00da61ec40b17a530ee39b86730edd30d661a8c1c98730e7c1c3893c986f13e427e4c358e6a0f2c1708b3302920dbc1b9831517e21dba3e5c7cb010511162e784450a3506c604181b10f971e9445787ca986729940b74a69918229a2618c4bd0972179a617c04b027d2d961e1880b9016020a3d5c8970f550dd63628b6517bd0dbe1ba870106dd30b6342874295430ba40e38aa09857080c4c54c29894e167a613c2f716f12c8e2ad8c2502de01cc5914c258ab2156c1b94c2393ae16ac4ef4aa189b22a82610c06f02dd307e35386e0981b1c743af4c019802303221ac403086930761e583f89837193c36286e298331ffc359889d110a189260bc6c10d2a1b8260acb2d012a0b6c1fc47df86421f7c1334c1396ea30463ef832089f31bd427c8610981f10dc6024c0d8dc61b9425386730911302e1d28c098d661d72603c4a109361182602c40b08c1300e10381fd12d93006201840508c10f761ee83df01292ffe25f84b90dc52ff6270851e97f7121c2cf4bf98bee2f7a5fbc8e701292fd61eb877097e717dc2fc86ce97e319fc1444bef844618625f6c21104fe0a825f5c27f03e12fa6327863097cf139c2d3851a97cb22e43a14be38e3a1ddc3af4be180de07040bb477f915e1dfc000481d915620723d0c8ab0f412f7e362862e90af174c3c9c79310ad2f76351874497b71c544e34bd990fe1f625ebc39313e920f641e847497ab0c2c1954aab8a6a037c2b88aaa97a71a8430e4aab82621fbe55587ee97a3198c5e7c5430e312f3613282390689)) (q (ReplayFast.packedGroup 6 0xc5462c4db3862e05341b94db1976235f440542ef83da0a2216fc2ef05bd10ee38c864d0cc610ea6d7c2f7075e0cda685c2031a161bdc37a8b2b0641342e1018d0a9b5b13542354dab84862de43148da98fd61ffa6d3c033086123be47784a118c93696379875c9ad31a246b44da389ce13a45374da1822e044c53f4d9f86020c0c3c14d9d83fe2f2a6cdc7130c7e366c37b86f516f235f428d4d9b8e26090c3138889110e200c4178b790df2146a60fc2eb09a6307a6ccc7030a25365e29a88571015365631f84390e22114c22a840b0982185c36d85eb1b271acc3114d9185d20fe26c7c70d0b561d6a67dc70d10a62b0428d8cfb0eb536360f982649b171a3467142c58c6618bc16282509b1314046c3cba1025936161138bd29b0717ec54c4d8189aa150c2f44d7f81b2068c5c64c758e2614dc2708439023231d419c4d7d905e2002638c5f70c6618bc3668251000e079c5d48c710c352b9e57385ce9177138429585710e8622cc45c88bb10a6212c43684ff024e037c4d64d6f92a203f46b74d7b927603f444b4af98a562be26bcc0ed065535c629a85711ae21d0a6bbc7cf109935d62958a768cdb19b455341278ae2138438685ab1776147409385d299a70ee417f8cd315762ec26b9c535177535c645c884b0a0535be4a880ed110935b62fb8a989ad706b42b885d709fa123426442e785ce1eba6b4c5ef19c52c360378b0c9acf03f4076888a9acb0abc41a4d638bde1832658c66f19612dfe17f8b7e9a830bfc08a8d409ac31bd43134d5f8d821cc43b64d5d906e17c43c24d5b866209aa5c9c87514ea10641028b9291230e041c389968d1f1fa416b44758d1e11d44484d5989c613f26abc6b70eb935560cf8115025d354e02c845286c7253407680fd0029078e55381e306c535461ff83fb09f932262f88c889a9f260c46c897d15ad345668a874c9a9b1cb46884c79866a31e419b4d4b83521e32684cd09025d35262fd84089a8f01cc01b4d4584da077c1354d4380ee12b2684cd0904d535061db83369a7f28dc00980090022228269ec72d115728a4455454f8e5a1cac49380090a9d34ee395872d193934e6395872d194f1a746534d378d463272653ca310d46004c0048ca69a6b1a744d34d338d3a262a698c72b0e5a327a697c6af0d36327a696c3a50edd34ae1df83bd0f4d32260fc860e8afb03b407e89cc8a9f249c395872d191112562a784ff092a15f2694c0ed01fa2272693cd1905fe26ca692c5690ba50b2601e803b025d095612a82c89a47123c24685029a43132443685d490c3101c20487088f1712c425a85d4892b13fc24a85008afb1e2c430857c9a3f0ffc1fd85009a3b0b4c0d483f08a9f138c2a784fe8aa7138c2b485a90aa51f2e3cc87a710361e0c27284ff0a02125420d41b38f9606ca68dc4b7096a1d6a68cc3ff08022a9a1ddc7270b5e0eea68bc74d0e923456395872d0d4634464b38d109a2717042a54d118012004c008885a8fab0dec4f942478faa091a687c4e30ad213fa1ddc3bb0ebd192620f86490c2d22ae00488aa9a1b0df44c34d0b8c2221f443d87f70f2e0c8437c8b869a0b34145244d098472043c1a24d0792f60d244bb4c9d93d23272682c4e119a9320e0048c82985707f46154d038d561d32680c4cf0dc933fe34e874499fb00f401d812c99f710dc359862e99f31fac3f94cf787620ecc3c64cf58872114a676c5ed0c7a183a3c0c4c90f0220fa5b8c0d90ae633b45b84cf388a6184443a882899e3213453d861099df21f43084ca98d4a32a2676c7b914ea2e0a675c6a3190933a63a687490d261a8c3968cde99cf1aa434b8c9e99cb1c9c1d48cc2993f268464f4ce383fe183a670c1ad0346253266fc9bb00260024008889699bb138429a8b9919b7147466cc8530f6d335e53a850299ab14d406c857309fd334e3938cc2975317dc5d44cd188161842667c0d301c629ba666c69d0e99332e3ad8cc99572146a663c4110c2133162b4856f1079330e3868b40876b046438a82ff0fda1fd454388530f7e2ec419c851f025a0edc1da824300b2014c411c78d10460ff2660c713048618f465e45c78232138429a87ed0fea214c3df87970b8d32fe1218cbd8bda189a2e3c80b0b8e13fa65dc64108222e4a65cc6a1196f195c36e4c858012321265ac5250a6e1c6432989ce996728541904cb1828a0d8a657c5a90b5e2b5a656c053035604c2655c04d04d102f62728111017931fe5148c9118fd32a64c286a3191f00246474ca78022218a652c4e509fd328e0ed8748994326843a687490d261a8c3968c9f80260044004888c993b004c0088009111d326e55d875c991b1acc11c8c8c990f274c6434c9995aa295264bc5ed1715321e6488c86992b03f40bb4c5f8c82317a649c6a50e9932463a4874d0e561cb43578008991f0044009880c991b19343184a7183e629c2645cac10eb9322600980111139321e3a4874d0e561cb43578c85802600444e64c83802600444374c8195aa290263fc7490e9a1cac39686af1157004c4554c7d8712244263cc23f18f131ee2d2877098f308ec5db4c77825a1fe45ae4c75900220bc28f4bbf8f762efa0fac23b03ea09a236cc6d90e8931be637893706fa24f2639c6470bee186c30c8c71894610ba637c37f072a25e2636c1ff04d931ae387833498d31b2c3174123831e) (ReplayFast.packedGroup 6 0x4645fc86330c5e277c11c86b30e3a0ebc638c75d15760cea418c4431bc2392471d89af11ce39641d283ab075e277c38c88310a7610f44eb811906ea38fa418c2591c7626bc72c83af13be378472487190a4a016422188e711ca272c4e889d51ab620c442e8e5313b231c44ed8e5b8e26046421c8bfc98e310f46384e539c7626bc1d789df1bc2392438c8525074a0164729841113b6114c21b83749cb3392402c84431bc238ec4d7810d13ba239c21e8715023214c472a82390486276c31a86330d661b1438289df0e3a1d74465879b0fc604b41368a711b7d395e0808ad09cab09ac570833a9ab70eb41d5879b0fc6356c1358d4503520cc43d3812d1ca3034406e87829bc339446f04d5b8f361f8c6ad812e9ca318e47248e3b135e23944e589d10e26090c3318657139e276402c8e531ca2205c40187e31a3a0cd419d826904d60c041818115040a0b3453f4e518c72198c4e7865713b217b471d89af04861c4c7284e538bda392402c8e3b135e090c38988e5139627447278e5191122e2a727c3ad0756200c3f1826904d608140fc82d3176e1e9c726cd9f0671326e38786330c5e08e43598c9b1161392e07b85169c93246c1ab810d13ba0d6c6df89c89c8f220453a84fc9c8b1c4c1218b73088e189a716ce2d0b9d169e2d685a715ad390e3f5884c9b2716946c94e418d66363a71fc5c913b538f629e8b3a977f2efc0984e3b821a27747138349139138e62088d0a9c6f159c27f4e3587620ecc56b4e3389c2037c5dd4e3185520a8433c828c954706945514e2f8caa18d26bbcd7708ad37666ec8866888b21b422284fc9c5b1e4c28d4e2b9c5630322e4c0590c7e10e4296871111ca272c4e881ad025e1edc3dc87bd10a621fc45a87cf17ce147c29084550de21bd42e485ad0b86130c263862315ae0434335874313b938ae55c852095bf195c56f4e2988161832713c3471b7d38964ef86c50472193431a4e23881610444ea853b0202163c28b4dcf9b9e1482710c74b0dfa186256ccad9116d30265608c088b9720043fe882f118a172a70fc7dd0f7604c418f826c9c23384430b4e198e46386270ec4e10a35386e227862310fe209a70cc72515ad383e28d8df98dea188a6efc119190f14bc5d886f90a3904360868355190d370637a8612821b04341a38c8699db195c30b849919d71b9436d82bb0d9d1f0606b87c0975f1b9436d82bb17e522fe1018cec8b9714743788cc2821b25746fc89d9135e172c4e488bf0cc619344e789db021a1a143528dde821b383c48d8ceb13ae370408689d516e224f245fc9af1c1e246c2e589c919d6275c4e98e190e361cb439581db190a1dec38783af0d462ebc36d86e50d660b2c3ae88bf1bad38662e589c913a61d1c3a486930d461a94642858918dd385e21b85209c2b1be43758c789bdf198c6f74ccf8ad215bc6674e138c66079c1624df98cae37e2708c035085d383e1ab8c87990e26526ffc63b0bda37fa706c4390c45321e2e589c907222cc449e810d0d36321a558cab107e1382e2d2876c903f1e3c40f4e098a7a2b6a703cba1173137be2a48718990f274c64386af1bdd381664389789bb329d427f4dd7835a0fc22e5cceb13ae0d6c48d852f0b9618e433286570cc619344ae89d9139e276c02c84391b82275427084110692114c4d7882710a629826e0c9d31bae1a4c3518dc11bb232126ffc85510b221d43e787eb0c22114c12e86269bb7188c4438883105e231428d86f11b1d04364e9874d0e8e16242ce8dda82130424002810c9a071cac3a345cb8b96276c1ac895d06b6246c38c852506a626541a489af13a6239c38a81191a06275429e89cf087a01646fb80cd1bfe375c3a486ff0e5a1cac4f18c849bef0bdc701812d04721ee43198a670bee2ed44ec4d0385ee33ac4eb80df0b8e0c845da8df713b1172e6f885cb06b6246c1a9899519d60d244d78bc513aa037c121871305ee275c08c85c706720c845da87fb03fa276453a89791aea159c6814df5840618422e5c349135e0d4c4ca82f71bea33ac4eb89cf06b60d6448d895d048601642e54e0386721fe409645cb8a721c4c21c811906721ffc40087cf0f7e20bc22a812f0b961482700c5731bf937fe2a0859b1236035c49e4dfd89c213fc28d8dfb94ea21526facdf513b237e64e98b3e9bef07cc0fe8ba90d5625e26fac349135e33ac4eb871906b60d641a9891b12ba265432089cf0a7a27546f9c0df0b8e2ed26f8c35912b937be2c48c849bdb1a8c3a64deb942a0ce26f4c53b0e3132d632084111969379e3cb88009bbf25e46e5c2cf1b3921e643c84fc99d7372c6ef89d30e921cb43958cea9b97377c4e985910b02372a65accb51a17037c6854de5831a16fa6f1cba10255378632689da9bbf274c3a3874d0e5a1cac2c88c849bbb151c38c4ddb8e5632126ecc72d0e91375e3a3874d0e5637026eac51d19b204aa6e0c9d30b0a37026e9c7290e1137460d2812a9b3710e46cd4b3f8d3a1d1c59f86fd0c2d373e41788869b9b16343a44dcb8d2632126e4c64100b22e961368ba5025d21ae3e7886a9b8f1cb467f4d939b261db26e2c5f70c651a5e34b87469b87076c67f4dc18b2e321258dc65b163536fe1c98381132936f61a3837b135536ee4e48347112136e626684ac8c2b21e430a42ef857a0bba6dbc20b064136d66d988a118b3))) (q (q (ReplayFast.packedGroup 6 0x39be4948527125539b63bd8cc29cd706b46fd418f831e047a22ec63108ba18da734c0db009e04c2733c5b31cc71ccc3b84e618bfa1afc31b4e49805610d271dc57b1ae938e629b86411c713896002800f0465376e1cf839113e5320e1858372929325246414ccb88721c3429685ab1bb61bbc37a8cca96df061c5b74dfb80b214e409842c38e5e1ce469f41f1857e0b0c0f84319802600440048441063221826fbcdfb067137c65dc87429bc3080c17e80cf064135b628086f50c1935762f78d5c98bb317430846cd8d9a0f3c3b74cdb8c8a2c7a65ac6451ad92f762ce8bdc9847071c6114c8785ca2e02611c1b7012901e60b8816f095201e25fcc4a5085d20ce60d8b0710652f163228bf8960f1b1453fc76d03321dba4eccd610a35273e3798bb093972a1c53a8b07066d043629d883080f704344ee807b12ba272c47389c8939701ec6f848e786aa36fa472c6b515ad20c633287189013067c2d68cdb025d01ee5e289db0c9a01ea2e4c7f9176101ee2e489c91bc238ec5e289db04b2239c65a89d51bd2382421e807b1cba308a1e1c23f047629fa03dce491c7626bc38a8119178a276c4738cb513aa382421e85c9139237a44eb852f139e01646438259021a277403d833910021ff43df882f118a04bc28e819b0de235ac4ef877719860e946c8839d12f101ee7248e3b135e1c5408c8bc513b6239c65a89d51c1210f46f489d70a5e273c02c8df701b6321c08689dd11ca272c4e88239047618cc2f585f713b2080c320807b17621fec4008875105e1844307851d081e1a1c6d1407b996a27545e289db1c12273c473843d047223947248e3b135e1c5408c85c91bd2275c29780591bee033c4e580db04761e0c40486350d6608fc08689dd13a201ec6958e2480f714bc03d81ab078604bc38e87771062363a65ace3b135e392408c8715190e2f144ed810d13ba239c29580df196a276473089d71722273c21e80591bed398606f852b09c2046438a8bbb1b1a171c42883210f3637ee12e812c996b2f144ed8e491c7626bc6f989d70e3232d42a189ce9bcf0ba435086170c321b941148499085d321e71d89af05ee321a6f0c3531329363608c82f71c66379c19c4bc5978a321e4ca85c906a627225e2ce3b135e0bdc64382430e26187c7248259024a04344ee88e70cc610fc08c8d5b0672275c3fd852f14ea38cc5e24c879c7626bc1218e49139e31d631f8713023214c421c8af30a3e1be437a83391b52189a579c71310ba216440187eb06721bdc31345c99c9238ec4d78259021a277447385c90ef21df44ef89d715e6275464385250a86273c21e87151ad6276c121863f0872396c63a88590dee1fac3134d6b8c9a3972643caf313aa392471d89af0e32198c32b864d139e27644ed8713082214dc21c8dff1cb52bce08689dd0b921df44eb8e491c7626bc47289cb13a214ec71e8719139e18e432b864d00b227644ed8713048617b408c84390c4e22244018e4f067517266f085c9139e2bcc5e2cbc513a92e8e186830f13992bce71d89af0e2a23944e88e3b135e2bcc1d683ab1ad61e4441289cb021a27747248de10b92273c5e789d7035a1e9c5d18c870ae214d408c8339048608ec1fe8e5117fa37ec6ba4d6b9c92014c169810d13ba38ec6f085c9139e26bc57983af13be2f3c4eb85710a6a06b41d281191b2e04bc2d287b90f7a1dc43b98a750f2a1c043628d751c66276c0668995048636341954c879c9238ec6f085c9139e26bc5798bcf13ae14d40d683ad075604344ee88e513a220043df8c8700a604640974c878f2221140d685350ae2200443685d70ff622d453a8d6b09921bc4248874295e717244e78de115e6277c5e78c86974714d437c83011b3e39440268ba31ae52bce73189d511ce2bcc21b85c9139e37847248e3b135e2f3c4eb87190a6a10fc22d8c1b0e2a04641658e6117f939962708a609cc717244e78de1178939866eb8e5f902e2172711c1ad1a3b14d42b885d295e717244e78de11c9238ec4d7810d13ba23944e88e230ff620045438a75105e21b44078d1d179e275c2978dd7059a38f44ea84e1101635ac2d68af29c47388c4ef8e3b135e392408c87151bc20cec11c824313b61b1431a4e599b3e1e9a711ce490b92273c6f08259024a321c6adc54309aa1184234802b00ce02ac0568d810bce15545de4c87821a277438e874f1c7626bc72481190e2a275c6118cc311962324401882f190d31c60d68cc3025e20c63cd88ca8b9304344ee8de110620b3422188e7087a396472f89df0e3a38ec4d78e4902321c5438c85c913b6356c31786330d6608e46384d5b9c760964724812507ca37844d7844310620b34473843d1cb21c642e489db1ab62764320835f021a277472f89df0e3a14c408c871500b217ac73086350d661d7446588c311921e6c4018875105e04bc19d8a5b0346096c611893d1c461842730c239067620043df83ef025d397e12c8e3b0e3217244ed8e5d8d8a0dd45ef86350bfe0b0c12845c99c9214c471d89af02321c5412185c90676275c400853b105e396c4ea4e599c9214c471d89af02321c5402c83a5075e0fb44ef812f0f6e0dd4543885313b6090c21c83391ca71be428f4ae58ebe2b942e94e3f8d0e07e4537483188863784418863f0c82276c4ec8d5b8bee392471d89af021a2774473843d0e2a) (ReplayFast.packedGroup 6 0x1bf43b84ef382d63bcc77d4f1d86b6356a622c73118893c6638e8cc29de7238c4dd8387073a26bc4bb82e91b221a541418ef3161505ae77d88e31376308c0b181c702d63c6c1e7cb0b050e0dba0b5cefb11c626ec61181b71666072c4df83cf038624640b1819b0ace3c3c4de853501be05ac3428df10f72219c2eb84c11e321b8c16382c106de3c6e1c389ae9e33037c3318665136e2e344ad4df194ea22d46f8416b8396238c4dd8c23036e2ccc0b1816b038e3c6478d86e10dba198c26e4f1b858e0b04152836f16953c6647189bb184606dc5998efb09361b841608c4f1e2d0f3e3bb89c7079e1b2473c8c510e62310466f4f17873a25da78aca75176505a61a981689e270e2c4d74efb9df627120b4c169132523ee39b88fa82d305a44bb8efb1e193c4634886189df716242ce8efb1a06337a787c5990b0e337a286c50d0c2d3c361ce89c49df7129c77d41699e1a26bc0b486a5138a32e61c38aa186a6264a0b4cf0d15420ba40b4816d054a0aa40f4889701da364415f8359051a08cc33f8cb89e1b2a84174816902da238c4dd8c011e1a0a94154827f112e03b4062831704f609fc6c8836706b208cc65c8bf30e113c364e388e30d0a1a942538695138a337c38e88af0b0e160c13f89bd137e225c3bb80e901da22ec48c4aa185d205a40b688e31376001c07e80f301fe00c40138993123226f415482a10d421a544e08d91057e0d64146895b161638e455089b69e1709ec1504f098e723c1e0a8837298af19e462b4f058e5a3bfa781c72f0e8e3c0639786a30d26337c77fc5890e913bf63a4874717ba3bee2c48ef98d26337a77bc6930e8d3bd652983af13813bce03782a49de315dc0d385ab0a5a2b92777c20103ee1e12366c6350c5e1bf42ff83cd0d9a0942776c69f0d2234fa775c14d0b2601dc0b94ee9874a0e9c3b8873500f5220e2f6870f048618f431388891106200c4628ee796be2de25f5c3150bfe08445f54e998a223a6474b4c6d8c8231b2727c12f0ff20cea5dbc2430e2601647278bb69c8b080c2f682f70e26090c19c87fb0ffe21d43ca87eb1c8a18425cdc63d0bda080c3ca8a7b117e1844342840b0dca11ac1658b9a99f318f467c4daf8e1e36ba772c6c90db933e62f6871304862ed467c8626976f090c389805910061f8c5bc833b16e609ac180820505a60b345db4a7190a221f42808a710c213b8e35386951a7d3b860a881749dbf0a0c34a86bf0d0528460a88a108a7f2d5c210853f1b31347e0ed85850e89125668f849499db1a7c67641278eee049a05ec0d1017905560058154990b1cd4398873319093ac602380490c693a7e25d84bf0c691f2e68f87ca892b12d424a4af38e2a2bca722c63f1c8936362978d8c824f149c0934e5980763962207c3fb081d373e2988dce9c2b1c3475845a7896a169a52dc71514b50f0e01f83c287ff0ffc70a4ddf8e2a377a6d0c03d1b4136ae3898daa995f12d46574df98e2237e272dc5311d3d368e1ff8da28fa31a9c3e84c35862a30d2719c5291cb5388e3be8e22990f1a9c6434e278a6a38ca6adc6631ab510ee024843a961b074458640bd860602f20aac73902a9212631d884899730ba465c4dbb9c4e36ea6bcc30f1af1154e39285528c9317dc3244bad8d3e2eb2672c77b19c936f61c08dbc9147021c4514cdb8d3a336a6b3c1011acd34a607a8d289a671a946994c698bfa31a2647c985191d32164e98c8485871cdc1614ba386162e8a21fc049087d3b760bb817100e6053442f4ec3947600247614edb83da094a72cc053009a3962659c2f701be32cc19c4ed997623b5e40187c88b930bfc1d385c902553b5657f8a589da72bfc4c84e438bda138421c85290822189c72185009da31f8c1334cbd90fe32f2767c63d0bda090c17b82030c2221cc43e8a8710fe1f8c19c88b10c4a099c134811d056a0f9c1c3809b16c93b3614183769d971a2435e4ec98d361d1a6b0c1190a5e3742579c33915e61ffc28f87eb1ac13b1e5be812a98eb090c63a4ec5882a082c3084ec39476004c008885e9d83204c1f84ebf8bda18ec3074e7d80da001401a802905260a6c1b980b5095a058c0ac49b58b5636c20aac155062e003c0028487136a39f41bb4df990a621fc6fc851e9d7b1044280464b8c96371254dc5eb0dea2a6c30d443d809210f275dc0ff111935de6bb84fc9d7316743a64b9781b22e5a65ec63b19793ade54187089d6b131c2ea4eb3829a05d23c9c7930a41325e31d8c96881f103c20a8a6e9d3f17b431d84111cb63a7c3084eb18b5639b4757c6f10a353ab6498891707262472755c71d0eee1d6a754c6dd0dc6127405884dc9ce31b9473886e29d4f2a243114ea5929e03f47434ea38e6a0f5c3b74ea18a3e20bc3e64e9f905e21ea74ec5211c171acc7054dcf8e2610e408c8dcf0c453a6e0a689209d3316642c380089d2f144c28884a108613a5633d87089d27358428f4e91881629d45c34e8f831e26ac746c383131d063e1c3838b12e9031e063818e9d171c2c1d886b90eb93a2625186e49bb3069c2b98dd88eeb2fc43ba4e8790c603b44a74e85874a2b92741c72f19053a0625184349cff144428780f1080539f615f82889cf710d42324e79879e39de364876e9ceb1c3c69587a70b5e1d7a6eccdd90ba539ce25f84bd0ed939c633986ce9cdf39bc295852f1479)) (q (ReplayFast.packedGroup 6 0x3a7c5198f5d10fa1f8c7ac8bff05960d245ba89ba9eb3024c04584b9097e3d627aec9670126022c45f89a117fe0d4c1794f5792ce1cbc34284810c7219345198beb0cc61c2c50c8749171622fc4248f57134228a44f483471b963c025c5c5ed10e621f443f8f5d13d20d244dd824317153d763f181ff059e2dd44dd838f068e26827adc665097212fc57589e906aa0e3c4d04f35946e3cd479ec9851e7a3d427acc2f30dc53d464c2839713d13cf61ce8f4a85db196c1768bfe9e6b0a5c5ff8a370d4228c414d8f351ea21a147aa89bb1eb227a433289671e7a28a431c89fd11ee12bc3318a19109221f41c98bb713420d5c4934f3d93d20e4c79e830b13413d6634286a11eaa26ec33287130c7228c42f689670486198c50c8f5710e621fc5c54f57917e3d2a7aacf55069227a27aac347072626827a8ca331ea2120423b86b1052e19345ff4f5189021a8432282ef1d3d3cf623f848108ee0e4c1cc89a1154a252279aca3713a63cd44f48f3d1e970d4c4d04f3d870e28da79ac38113a53cc625c84bf0cca1b8a767c59d0b12004a604c5950e912fae25f84bd0eda28ea5a2c54308792d062ec800d000e02540a480788bb304fc2ec86a71d9d2cf60c1812a86d328fc06f892c827f003413f8beb0bb204fc4cd88fa827f1764006827f17d604fc16d8368827f1764006827f17d62d045a280af027e084459e82a702923d4209fcbeb04fe30242ec813f12be1a9c153821518270e4c4ac4b4584fe0da25a0c5d9001a09fc5f5836f029223ee62d8368827f09fc0068b41027e23ec1b74b418bb209fc5f583698d4e0a9209fc5d904fe2fac09f86a7054d04fe00680af05960e942ec8c09000e2d1413f8beb027e07cc10a8f3d0e361cd41b4817302de164c0668f4b1682265c4f789f113620bdc6094b418efa0e4c4d48993134e26b43858b750fb22b045a048fb8292316a2ecc00d000e2d1413f8beb002623ec0a485d91e611f465708b748bb300340038b450d2a004a19dc5d90ed90cce19d86ed06650926124800d000e2d1413f8beb027e003c4d382150fa20a9a767cbeb04fe0a9c0f38f348493092418d8beb04fe00340038b451e7a3ce439b80130d4e0a9c0f38ece9ea7313c2cf4bb381be15c429a8743117a22e43fb884b17653cd613f8beb054a3b3e13f800d05b6084410a81eb0c9a316c319899b0e323cb41af4c0997d609fc0068007168a3cd476782a7054a07cc0f381eb042a084416582db18b63cf40a4899b0e361cbc1618b4306de27144d5897113e60e940578f3f0e1e05cc0b78a550b2603343268a4b176a18c43bd8c090fd93d4625381729e9f1bdc37483349e7f0ebc79f45018a022aa45da4f4d9c72279279fcb7515c2309a79acf3b1dc53b3e0068007168a09fc5f5813f14a21cbc3528f3d042a0a9a123c24719ed30d62cc817697db0e4c4d84beb801a001c5a280771e7e30d2124c24917d52cf60068bed05c62cf2235c7151d9d0d0623584630ca610fa09fc2171e6a0a9a091c191015e0ae404a80ad027e0d040914f3d862a09fc1b8837703223cfc0068007168a316c79e4f41862a3cdc13f800d000e2d147a08c3506de01dc0a48c5b17da3ce27a0c00d1e7e3d040578f4d0322316a7a1cf4307e13d3613f800d000e2d140b988fb0b32004a79ac6991e693d2e4d28f49872627b27a3c9b11e8b0bdc5d84f43835a2ca448b4f419e7e0c5479b827f001a001c5a28f3d9e7a3ce279fc27f001a001c5a2831500ee01bc0098b0b1692180447d873703222d6c1f181f1058e0a7c3414f3d84fe00340038b45062a08445f68c6700ee004c30088fb03e2064404a4f3b8d5e1a6c0094f39854a1a9c4534e2b92d6258c4b8895b12de244c2d584390eee04647154f37842a2a9279ac6ad00253cce34a82a49e63316c1524f2f884603fc2894f2d8a9210f2795c7291e431d1c25387489783015c5e04c6b877231aa786c003001a12225fdc47d17f53c062c2859719bd2d160a88739140a2d1260ac17300de3052674c0df09fd2e4e06e8b9299730344652496187962582581c3c706dd2a862d58ae482d332e41fa8168879f126428b4169879e0d4c4c98b4b079e26bc1a9899302d2324c1c389c4879f238c4dd8cb918463c4c4e38cb911c626ec61181b71542071c1e781cb02d21d3c5818cdf0e722c8438385bd14212c0e65c89bb11c606dc5998c2319d22a841b7828517e20d644ad8353132625dc0e1891902d23c844e08f290e2e198c4db8e39137a2c0c3708f011e192c0e24f849902ea2c0c07f88969e531b8c24e86dc9e43195c34f86dc954332e447189bb184606dc5998ce912ee05a4550874d1e413c4e39a8e78954332e40a888e31376308c0db8b3319d225dc7898cdf0d46271455089769e27315c349830b1e262712674c27b06de05440b08f29054932e66748d91197233a4174816911c626ec585806f02e629940a88f298d4e1a5466f4cb982d233a464989c5197226ba791c71d0eee330a789c39d132533a60b48f1319d22712789cf231e253c9e1ad810a9e4b1a8c66f4f2392ee3c0c790caa113893c6e2b8850295430e745504f139e2625da78bc6930e993bee03982a882d305a45504ef38356014c097416b878e0a1c1b841699de63bec0b581691e420fe478b8f1b11c626ec585806f02de29942ad84a719bd3c861748f169e3f) (q (ReplayFast.packedGroup 6 0x22123eac08b0faa09ec6118c008fab022c03b87d49343022c0b38125063601b41af8b4b0e1a2964487839f12aa268413d8c231b2126860458077121e1f5623d831b05b63ce2376c0770542313c018817682cf049418d806d06be2d2c38681670d970f2c5ed416782ce1dc4365855f18a216e41b7827b0dd60e7c37687d50e2a238a3eac08b18463052376c71512751bae38a89c48d97022c3b78c5916a61bac1cf87d50dda000c47184410e261b2c44247d59276252438986cb12a11bb60458b5318b21bb40048073050630ec16d82a48ddb1c5444b46eb938a34fc38986cb14a9059e0458c590e1a1bac4b98a59121e271c1cf871312aa295c6d9885f00e62684761815106de0dcc13d8705184605cc0b785870b0603340188033148a29346b988510fee2ed452986470c3501b65a5834902ce01b4268cb2513e60e744bd416780f636ec3ea406d81162d2c1a48bd70e1a2dec188873507ae25fc2ec8c4d06e636cc5ad8151029221840368d3309a2059c25084a7093639f461f87ae89a3022c5a5834917ae1764386831116f60f5c626873506e605446998db310c22d6c036814916a21bac37687711e623cd44f989eb01be1a9c79e83210fea1e5c6b984d113d93cf604581f318b61eba79ac08b00da0c4462683931dc616ec268ca6309a205dc01984ac9e633a7c29d85ba9df71ab472f4e9f81fe10a621485169cbf08a4215c42b0c392f5e6ed8953072624fa5bdcbd714b12d2e5bd8e9f1cbe1c545a54e5f8e1a049418d8b7b06be076c3a38f210e923b7c1e58c3b1cbd3b7e3868bda9d3f1c34739c1db15fd397e628871519bd33d60458c2500220024220886096f71cf4386834919ea0e3c1c8837b16f601ec5a18de18e923c843a38c090b02252434d893699eb27d43948f2b0e921d1c67a8c9d0d3619e44bd897f1b4f0e0c03d4cf598a216241eb8c6b927e2e261c2807a96f71cf4386838f06f601ec5a18b7b13221d24790874707ae25fc6288679191d2dee045870d0e7a0dec03d8b4307222d446d383d707aa243c4aa8a4d012a01bc6358a450a6a1d2406f870d12aa1bac376856719ea16246748ec310a22dec3fb8b8898d725542cd8c6a9b4f0dec03d83110e7a2d0c6268c590e7a0e3c1c8837b00f62d0c1b88c6b184a33d46998bf10ede2642699c08b18922d4c004886099eb3cac2ce895498d71cf45a187489863037c5cc4bff8a1e00cc2884b178a1e144458b8da697d729ec3064b9f8e8e1a944bb4b8b8e8e1a944ab4b0f873e2bae4d88aad82d224ea51dc39f073a24fc4bd85870b323274519c5fd0e6e3b7a518ce39144128665cf861093fb121c2c2892693d334cc350898e93771cdc52a898f134317f476f496784be04ba247c5d3091e1752493ca4312a616642c38d3e91ef2bfc4c347d38b3616142cb89488d7b1cbc3a445cb88222e1a106c5ab0b95000600087d3041912fe21c851a897b03f4039817489770f0c19c44b989c216ac6ec44af9bae203c54388531bbd0bb60668093825a2ab45da409183da0942045c4b9097e022c5758a3105da27a4257892706ba0d5c1a78967134226ec049820314661b8416580911e7e28ea257caeb1462022c4fe88f7095e12e425f86db0dc218e4332864d0cc60b2c4b38a33143217b402c871118ea10e429889bb068e2684101826d0fb21f6c3f0885310fe299c43a882d0c4e188c6f088bf0c223b1422a8241047a1e1433584911b46103c44a851b0b621af2176c08b097212fc1a4835906b61b6c4dd809312ce249c33182ed1465024e32684ba8123024c04884bd097e1dcc7398b058e6a0f82575c08b097212fc32b86da946f00ac0334a2d8b5639b45af86ef064213ec30847a180ba1e843c64a29859e2dd24c2c22717a912060a68eb305320dda23fc243066511de10e8efa86a30bfc635408b88fe12040458a31194e1a8479e8eec85db31d450c428b9cbe146a045c2ed05161a1424084770c0a0d444c286b1011628a41a389a1070601ec51683c517fd28b6188872f06e128a632689bb0cc628645198639130a28b45148353059e27a2516c713130a26845c588be945326ec6ce8984811726140ff82590d0a024c04584b9097e1b8c16582f3069226ec25d8bcb146512ee25d8093097e18bc74f85ff04a10d461768259097611fc04984bf0d4a3b8c1a88a330c9a18bc74f85ff1eaa09421a8c68506a1274e1018268910717b421c8b0f10910d461a8825913a6268451b89e90ef2220c50c866306ae2f444938a2d035a2bac51483470ae226ec2d58d9695d712ec04584b90a7a1184582842300cd220e1a88a3713d21de44e989a115d628a421c8beb145a16ac1a389bb075e220a5f5c091011612e425e83570a761784618858f03a52bae31e8849082221ec4168357124e016429b8cf4946f3d2c4e9c4b9097e0e4c4f482e90dc6198c50c835b124e31d41a489ba86a311dc51d8e73190a0d441c389a086a328ec7398735097a12fc3b9809301220d1c1a983e085db259c17682e51e610bb64b3898506a228dc24084770d620bb47a8435185160d444e98aeb06fa27a2575c4b9097e2baa1a8cf3513420d443978f3513420c2c5f583709e6b12e425f838f13d22bae3328aea97ff0e3c4f44beb812602445f5834d0e9e0f8a145c47f0126120479a86a51952329c14582ef0d0a3d6c4b381ff1eae) (ReplayFast.packedGroup 6 0x14fa0f6c31103d934962d48d248a3f13a405c851ea02f0b8c04a4ff78fd61bea7dbc5ab0ef63fda700c0e11c013a2e1bf837b1271385607980e9002932be560885317c6288c21c8e149153101c45441b5836a3eda3aac77b0eba3a2c35a8cae8c4b1bbc3aa862490f317b420888790c2140561c98a4aa01f403c7e4501395fe1a94395872d0e9a16747be50118e5e1d1c3a48f210d2616247be500f8e5e0e3c57f89889fef15c47fb500d9346269c6ffc4111bfd402e350900997b60aa2803ca5f1f471d1c3a48f210d263e8a802d00100f5400e3528fc920031cbc3a34fff8a82252a7fec72f1ff72bfc49b4edb857a3b6a7fcc72f11ed028605081b09fef30341f485d29feb167476141ed83da094a7f9c03d008214823c0c3f1091e1754169878080c7010c0314ff18016053461080949fdf1a8c64f4fed8d3a196430c41ed868a07b41b84feb86fe31ac4ca4fe99fca3f9e4ba839512713f961c78391126d094e1a28371057a094a7f1c2190456223a7f0c5ab0dcd29de2b980e114ed3f7e079888c9fbb1a845234fdb8ba6123c2b4881880bb01741324fd98b563872411c4b310453f5e01e804117f93f560fc878499cb33944bc4ccf882221d453a8203199d3f4e59289ab072e25d27e8c959072625c27c8cf911119333e3088c37197617bc2f88cce986f104443a8a75186e2e0a7e7c1a10ba53f366df8c3f13553bc6521871d1de137663bd8969126a16ac6ec444589c2230c4648a75105e11126ecc4e11bb13f2e2758a109f930dec03d4fc78b0e166464f424d8bfe09327e2c0f1020621827e1c06d0e1a26b202dc4530ec2016a6ecc0e11bb13f062cb8fbb8012004c7dd4d338e621ccc0094b67888234ca216c42d16cd3efe26c8c1a9e7f1cd46d941cd8942167a0ddc1cd03760252036cf3f06b601b41a48fb09f7b296438789c49f731c345264f9f8e1a29626a3c0f31a8d3cfe7cf8f3f1f713eee008889c9f7301b41ae8fb09f6f070404a4fb18e2a24627cfcf3f1f623e7a7dac0090022004c4314b23964628427bdc9890d363df2124c94f13161624124869b1ef53ece3238dc49f633b3c7d88faf1f662b6c7674fb39d9e3cb46b54fb1887a35aa7d7c31b06bd3eb63cb8bc909f93eae394876e9c97166c72540b38db602cc36e424d849a18ca7d4c3a50d663e762d287729e7f01b479f834f12393cfe79f806d069e3e727d3c5270a5a286a031c06301293cfe036834f1e7d3e7e7cf8ede8e171c2c38789c29f4b27d438789b09f4716247614fa18e1a27d20b3c391071e1d24790874712aa059c4c84f9f80da0d3c7cf4f3f87220e3c1bd8911122a246c2ec872f06221d2479087470b121a6c79f4f9f8e1a24ca7cecb29123930fe18d8c3e98d731ac7cdc39106f624f27ccc00b000622127cbca43070e27527cac00b000600344868393111d3e4e4f5839314853e461bd89cc9f1f27ac1bd89d49f1b16242ce8cde9f17165c7be4f8982a23df27c3c3d706220d127c2c4f30fa6249a7c1c17102ea062405281d89f03161476143cf879e17a27bfc38512a53df60088009002600527bdc0110012218a7bcc00904593dde21684270882004400984029eeb0044009800911091aa62cb86a916293a7e2cc8e9e9ee71b1432786da9edb1cd47b64f71802612227b7c0ff0a293db618887089a6f1a4c69b4f6b8d9202527b4ca231ecf294471c8a429ecb076c5634f638e921a6c2c488aa9ec31d1c3a486d10d2632a42aa876c9ebf288c57f898093431c344d04f5d83ce0942318c6c50c61172e29b85ca9eb71c4c4db4f5993da3d5e1a489be9eab159c28b4f518e6634427a5c71513813d067a089630c7625ba7a0c6410c7a28820f5c5070c3a185c0f587050bf23cfe00884410012218279ec4eb162d3cee2758d109e730dd4362833f0c693b3e38a8711138530ae6018c2b12ad2a4610f85f71521022e0458ece9683022c5a045d98116176209fc08b027d23ee04588fa8493022c1244e9981163a6279ac08b1e753cc60458f388247022c0914c9181163d025b7c08b16dd0c6604583189067022c4194c238116308a59fc08b167d0b7e04582de8013022c00440118116004262dc08b19212c460458b1096a7022c5a94a79811629e216dc08b05b5229e04588a691ff022c47f40138116004a057c08b015d0f7604583dc9693022c5a44b2d81162cb2600c08b18012f6e0458c5a9667022c5994a73811629ca590c08b16412d6e0458b5a9617022c585409581160252531c08b14c52d5e2fb86a116ad26863888a5680db01b41a68359134231345ed8f31071e2c4a798c71512ed313618d87290e6a30fe03d837b112227ca5edc06d06b20d3457f8bda987708746434c1594aa0e4c4f8442b8d5a10aa5f6cbed13892f6e375839316252d2e4d8871313e12c4e38a89b0934301b41ac870d13ea1f565bd838f07220dec4c8895500f61cbc3a48f210e8e059e2c4869b1d8501b6386812506362d2c036835f02ce1b2c3ea8387073a01ec4bb873507961c4c3b786c513191f5638686cb138a263c389838314aa01ec39a83cb16251b2e4c8839d14b1059e0368b4b02ce01ec1c386ea82cf01b438681670e6a2f6a0b3c125063601b41af870d0d96059c0368b4b13421dbc375839f0faa24ec38986c512a11f56092831b06be1dbc62c8db30faa000c47187130d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x14061d7877b0c3e3b9c21f884710ca0d5c4d585710a4e138432485cf09fa198c2608c0485170d5c4d540618e4e0d4455d875e80bb0ebc3bd834f024a0c6c1c78393141e242c51a898f06f601ec29384e1207a29544dd80610c9a294410186490886140414587ff10022a1c3fe8795105e21b440788c51fb21d7c373843707fa1c8c39286b3104a1e0431a87a3035e0fbc11c805c85170bdc1d7877b1b5e22c408d811d04760a2a280c0e308321402145d02b0f060b4c0d7882107e20ff414546498a4e10f43f340618bb21a8481a85f700c2192445082c31a7e0c5c549503d8a4e0ebc3bd8d9b184e3b9c3fe880f108e219446281a0999f14cc667503b8e5e1d2479087470b1240be34988aa8d1316ac81746258d12328227cc20305ee090c613863d0bda1fec3ff8a6710ea1fac5da862509f21eb281ccaff131540be3da83af0ef606c4817807b05fe1c9c3af88cb10062de41bd8357206f2b544d4502f8e5e40bc1ab9032a06b10f40f3503397ba1d243a385890d26327a37dc72f01d20c5c0a68db306ee0a0c13d86fb02de05c403b8589002140be1c7902d8e5e1d243a38589203b1a4c6544fff862e053476680109f1f054400447b5869e1ed45f68ff88f6b1ed47fc4ac3857e1bea3f4c24318c10b5604187e905a92ac67c78ab1059a15cc1d781a715862b9443288670de21c8c3928ac11dce29d437384fd082e20d27c7c5ab2039351e112832a80c301846a34449813a175a0d0c75f0dce1bc439187250d721e040d08448836315040d84f8b8b0a3e2a781c1f316e911161218c96836306c422289ed129a0e44700c3571349359632b8b3e888b06c4292834f088a24fc2a48f2d0b5635946ecc357132d35964f289eb12be26c453b80e11c02214421c87f713e22ed40f389ee888b06c429284451bb22afe1ab8958888b06c4292834f0a922afc2228ef1075e3592778c399138935963bd8f031aca3bc450d4d65834e1dec2b98399141e288c2d584e1203a366c572886510e2219c39187251582205c53a86e707e2359427e44458ef6149449d8fff12a625141d78444957f3e3c55f4ff986ae264a7edc1a706fe0fc47d6c07b059e3fe27c7c37f00f61cbc1ab8f6395fe3fa2781c1a70ef626cc4de89b70ae616ac27085d315ca219443888670e461c944298ac1102e29d47ec86e707e213f421c8d65881a359255fcf2d0a92149449d8fff128a0ebc2d58d9b12a2079c1ab8945129e0ebc2d58d9b12a225044a388d10ef62afc49c41b18a8206c2698c225112d330e017843097d71d0427e4a2d8ef6258c2228a2d12e12dde2c48d368fcf0ebc3bd87e7133a11144d547e78b560ebc3bd82f707261f9c5078a351446330c52a81e720322afe3268bea83cf191c0f347e7807a08345bb47b586f60e3c03d89770f531cbc57f40a18ba602842e747518e4620d237dc18b07c503963c487b501c91a262ce8d30889306bc3c88e19198a173c24684fc836306c44f68357134a0e4c525838f05af404c4c4427783e61842124c30b157d06c60ae8525069e04942a48f2d06ae1c5c12489e713c223a44d8895f132e27ac4f282f70b56138478183bf077a3d8c4f881e713de080c3208ccf10aa1f6c43387631fb2046c198826704d2015c0288449036234ac3c887990baa17443c187e70ea21d4c66285f105ae1bec34482770f513d8e1de83bf0b56090c21c863f1fb2216442987cf0fd621945e08629036234ac3a986b51fb53c0e4f584e10b5627944af89b111d227844f38cc313e2079c4f782030c8210446678beb0ff61ddc45889f3047218cc2f586fd0c223eb443d4cc38872309c6be8fd884931dec124895b12d225641d7839312e228b44ad89590dde1bf438d8c9a945b258c3bd896f08723f6455b88c519861c6c377c7491e421d1c2c486931a21092612489a3071e261c7c78f9320021cbc3578f62849328b412483af135e264c1c98f03138909260f3902d049226741c9837b144601ec39787491e421d1c2c4838f1302176434d801100121222124c77b088a09245078a070c821bba124c77b088a16ac0ae82490c821bbc4d5890b146a2faa222c5ab0ae2111478c4beb8c82333c3fd88c3116240a437346ef8dde1bf438d872b058a326c0458ca08ddf104427085ab0e921d1c2b38685088a13f4661884d0dde2faa124c9a720320dec03d872f0e923c843a3838f049140b64c9839306f6271403d872f0e921d1c1c78f8d0d3625da0f3c5f7058a18cc00381e718e528b651683af205928b63bd85ab205a40bc819899d1442287c6138ee704863d0410187fd0fb21fb4432887304ce231451683ef0ba540ce2d58d9b1beb26a460a837b00f61cbc57f8df4a05f16ac8178d9b133a0e4c1c7837b1446260403d90318d564002817c9a9167e3052816c993138626dc1c98439138a3f646ff8b3f138140ae19a833702360f0a814c6b3047218d20e6c07302ee05bc01b855b0399409e0a68db30dfe032a773ca8715823b9a4d7c3af075226ba7f1cfe30655409674b80350a25408e33184689a8f10941148d46a0431d8c8104bc381ee2f0a810c5210872286a80dc6672035407e5ec8628a03b149c5614c6581ee319280dc4d908d140661c98a508ac315842784df593520e3c4c6453f93de2d1c29f4d8b8bda18f46c54c658b3631943a546598bda18f46fa453f8cb2) (ReplayFast.packedGroup 6 0x19341e983d5012a01bc18886a10a0217dc58f8a65054a0d9c38484ef018a34fc25081748fdf0e4c4858a350f1a1dec1bd807b141e14d406f861f0fde294431e8d0b082e106470c89f906421fb456087550ebd1fbe03785350726037c32b86a114ca0a9414186cf0dbe13640588a2302e639ac2b387ee997f01745944ca58fd61ef219ac0df035a14d456c811505ee0cd2648c39112951ed608c87b4981f1d247908c0e85af0b5c4a64c8d90a21fdc5ce4c2585f604c25eec72f1dfa1cbc1888b6706e605445ee8ef7191d303e61285a096cf1cbc3e885d9062231241b9815116cd2d861bd8b2b80f62aa63978a3b87220e3c7fd838f06f640b403d4a2d8b3a16247dd481b97ba1d243a385891035231e2fc861890371a4c7dd47d18b3a1abc3a5477f871e400c48a444794ce3c5219ac3af0fda1fd43f88a870f7e204c19a813107e20aac5b0825f05a9106e378872309290bf6736856f1c320abc7f042fb8df20bec17e8b87003a1dfc40d841b088e3f6237dc535035a1dec55e405d80ba1bec3e848778cba187430c84251a911bee37d805d16f51bee02e86fb0fa30d5c4d646fb869e01743e8854113ea0e441c7837b12aa264437d89de8fa301745228a5f02ce27d23abc7d116f11a2652f8afe8cb340a43ae453f8bda3fda27fc5d9111d10b645c824590ee212c6e084fc80bb0d7402e41df83be0912072c6f9060213fc27e841901c9038e0718419165610b228cc5af1f9d14360718419085a2aa4281442d81c636da16cc4b7096a1b9a0d8c2d91e15017602e8e0100ba27b480a805d201e27b209bc3911299048e5668a4681d705bc0b88077053222bc2cf405d8362017434480eb13e604dc1ab89970a7e048c2888a3b187d048e1a789b106ae265c4f9871d0eee16ac091850d1459048e4f988eb11660e744bd8bd7024630fa09bc689026e3762210c8c9118e20bc3f589d8826f1a244af834f136227c412180eb13e601740d882f70a3204dc1d283b9139214fc289840b084227bc216851109a22f5c6488b11111d14fe07b8bd68a3327cc1a789b113e204dc286c3b913920e944f988eb09a22f0c1cf893e826f1ddc78c8abb184d03ae3448dd903622b54344834f136206c402e8c0f026e0ee44e482f712be27c4121853f019a03ac07c888f0a1a2ed467c87ed150e1d5c28c83388a1b1cbc4f785fb168e195c2868cfe8a7f1a244af834f136227c412181b100ba303c09b82f70a26102c56689ef0843080c31e85ed0c2221cc543887f0eae0ce428c8cbe826f257c4d88ad50b5627c421f8243184e1fec3ff880114ce21d43f5882f13b22794331853f019a04dc5da8467084227ba29fc5130a7e102c32c49d98a5a18fc21c89d8981f1a2402e86ff09d634dc3a347578c7a17b443f8aa70eae1fa2549cad513e128b63818a87158222c464686e68d131a2451683571fa11a265168a93181e0a2c1cc868899030e6449d4c0f83621dec5168a93069e01747fc83af05160e5c6078c65870201ea607c71d06ae25d478c88c3116a324446f80f70246144428985670b32161c7e387430e6e0a0c3428fff080601cc01a82a68247324407b87070dfe13ac2768bc3080e3a7c039800905060ddc0918a6505421a1401a8f550e852a4e5168bd7145a0d3c54983af17d92f0e64887070dfe13ac276840706e23a7c14180089527017451681b1069e2fb41c98c3f164a32441c780f702ba0c6c279890d0b56229c28885130b32161c49382c31ffe100c7978a230a5a366c4dd48a7921a324407b87070dfe13ac27684071d3e01cc004828306e20ddc09188a6945b01740d88a2d152601ec5e1837f0d112f0e03d8bc309d60d5c1be89751a5e3192602c5ab00c12a4e1ab862106ae1cbc8194a2d80ba3f243c0cac90f523f92392c3710e4a0dda37dce4b0e5e166c3a584a3178613ac37d869b08811d4e1c8893a8df72f0c6328c910df613ac20386af0d360022310c9391fd61cbc7b144c58d7620d444d84c50f2102864c7838112f101760d8834f00ba26c44af87810772272405087770ea627cc56a872f13e22bfc6b2874712f627bc3428a8a814301746ec805d13d628b44f985710e3a0d3c4d88781077a0efc47489e7024a0bdc1cf85ab0a4e1384050886510a62b045538fd91d5617ac31089f10c9a33ea516c05d069e26c43c083b913921cbc1ab8997116f2bfc3a4874712f634dc2c4839b127d2096114888e8f0301744f5895f069e06c456a89f1136223a44f089e706ae1c644cb86390cae198c61389ef0f022792329c65317d218cc359843719921b9a3dac20d116d1e0666787fa80bb01743c08391157d1e0602e893503621e0456a896e8f0301741a7895b03621e02069c0d319491e064b483af0c3e1c6433189630a6628b2324c84709f901760d8805d0c921e043da47e78732290a3dac39107320a2a3c0c5ab075e1dec3c08fdb101e3b9c6404781872215cc1d781a70ef62b541ab87191352198c773899d10ca14cc2e9464980ba0d3c324472583220562324c3911ff1017602e86490d130d5c49c464987260dec1c789531ffa01ea02ec68900ba290c1c98357134501762d5805c8a0318142fb89e90c32185c11482170805017634487b5075e1dec0d8834f00ba14041458571181a230c4648a75105e21b41ab89a90c9a149c27086490b9e13f47ec84c1181d)) (q (ReplayFast.packedGroup 6 0xb645c580d90e7a0b343d5880707451fbe0d6877b07e22054436853515791e8e16c87a28e4714d416482d90262140c69183fb0e451e8e3d38799973e1d7c5c54265847e099409483328ebf367c63c475b8e921cbc702472388961c8a248c641186d0916246849104891c8e2648841107e20643cc87231aad19c61678c6c8c4b0b0436744498342017c4d286251272036429a84488c4b017c304c6252065068602e805f122e0684271c3551225068673781a089731cbc03d44498ef612e2215c37f00f506860d0892b0ef6247c1a38d65123224b41e08911034e16ac55843c190360c762a7820f8b3a37b20fdc32b0e0a0c3416241a1874a0ebc1d4891912360c443978e830e8e1d24790855b18ae3eea02fc05d034224744f389e111d227b447589eb01be10ac4f98bd709a230fc1ce83c103e60c7410783a5089227bc10181fb0416257c57b8c8700be1a1415182a9114a01cc158c73902a228141b9405f8ae21c743bb85351ae21d0c6f88609082e22cc45c87b910ce2a9c425805f0f46138c27281ab0f061e3c3d3883d056a0ac433844498bb2195c35086190dfa1c142fc83731b6605444478e5f1939083e29a89f30ae207cc5eb8c3f09a217641ce80df11d227844f3831b0892257c57b8c870ea227bc0fd820b0eb61a1434382a305522294039854d111e02dc107475b8e3a1ddc45d4751990e19942ec88eb0d422f4c30c82a305521ebc3ad87030e0a09ec4528073012a06540cc83651422100c0b680ca889307cc61f84d117ae23ac10189ef0cae1a845d48bd30c3227c420586fd0a0607944238bed150e309a1e0c05d13da247429a89f30eee15c45eb8c3f09a20e1c38e80df11d227844f38bb3088e1a1443388c30ea2257c79183a50f461d6c4f786870d1611243af83c08893037c29a8571088e219c0d5844915550f0656b83c1191a343a3adc665043e186464386fd0e0a17e47838c9c8ea3017448e80df13da14d44f98571088e219c38e8777070e1d443d1891d01be14d422388c30ebe1d6a3d1c7770b5e05ec68e475f856a363a3adc91d01be14d422387b9195a23a44f383c10eab171c5ce475181be14d42b8844711863c8a373c04d004902763578c9c80bf14d428185d702620274691844b0992017c35bc7a3108919be3558e208c8716742c48c9c8857068419ac8b70e5e1cb43958c6b1a6e3ae464e41a196c23e4c5b081a120290bee32b86a10c321bf40f24253873225320f2cb5b05d61eba0d0cb61197e0e4c7ca831b071e2f5c26881a1075e0f9c4e281e5069a3f420f2c3a506f601ec1c983af138a312418881e503e6080c52889e90cae186437e8db506e610ac7c741e587260ebc4e2837b00f614d406f81e5012e32b40298b5b0f721ef437e82c314ce29d422387950d4e01dc190856704da1be431c8b870816185c6dc8f6883cb0e4c1d789c507620ecc1d281ad06f601ec2ec8a35121614d467b883b03ca242c50780df0df233244fc8a5113d2005c02686571b6a04c437e87b91d22185a0f2c25906221dec0d6837b0a6a037c19087ed0fea1fcc42987bf0f2e1e546188e6b0262043c02683450472099c0f2863d10463f620f2c311021e0d1411c8ac10f4e1f943e586430bea187c0f282530b5609e4337871b0eb506865b08bd7197e13441c78f95063601740d08fd105f60c741a689b517d90bf611c804b04e90bee1c98a3512160bec1a689c485f71dec06f8335173906861c78393146a242c50781ad0a6a1dec06f831b03420b347a1880f1022204c5608a750f7639ac0988a23009a198c17d81f3040613845288c3d170d0bee53a8d0f14ce111c190856f0de627e43ae86b7106d068618d80df0ef614d417e81ad06f601ec1c982fb02f216bc5ed86e7138a06840f9820314a227a432b87af0c32122e37e8b5a83431dec06f848b03411b9e08a8ad88917203c4088ac114ce2d7c19041a1872628d44858a0f035a14d43bd80df091618143a883210fda1fd456087bf0f2e21b43af86e71cd606823a8c1ad0a6a1dec06f86f316be2b9446588c3119215bc3cd8a75105e3092245c393146a242c50781ad0a6a1dec06f8a511ece122c19087ed0fea2b043cb886d0ebe1b9c0d0cd0f0342123c3a8448b8a6a1bcc6648b5f15ca210c464856f1a410bee18d80df0ef614d417e837b00f617641c98a351216283c3c682fb03e6080c7778a5113d202dc32b8bd30c322284019802b005e1bf438281cd1146402a17dc31b01be1dec29a82fd072628d450781ad05f60bdc5ce87ed0fea2a1c3df8c7906cf013409842fd85a632b45be8f4285f70e4c51a890b141e06b429a80df0f1a0bf440788111026214c5338a75088e1eec190856f0262332417d42fd8726242c51a878d138a283c0d685350ef6037c18d8f4305960d9c2458a5119920c843f687f5158221b417e86fa89171dec1bd807b0726037c32b86a10916295428085f7163e36cc38d82c3175a126451186df1cd61acc64587b689170e4c4858a350f1a283c29a877b01be122c19087ed0fea2b043df879710da39ac2d581a08917242c50781ad0ef61bcc4fc8017009a36d409882c30f6e122c560875516bd0d9e1c9890b146a1e340d6837b00f6283c29a80df07aa0f4c04a87ef14aa26ec1b38a511ece208c66483210fda214c7ec4cc981be1be44fc804d083204c45d08b8686cf) (ReplayFast.packedGroup 6 0x96e3c484c50f8a32c2051c16d02520d1c130814300f60dfc072803f0ef6375c12d8c04804705b40a1807b06fe098429a81ad068e0d5409480e5019a00fc01185670146203c4098a870f760d4412e813081470df4051414384c205b409480e503e60c2c397832b019a0a445e480238a6a06b401d8143004604c41fd8cd70f710a460b6877b0a6a04a407281f306160cac06682d504c21cbc1a38291055e15cc01f42918ef6375c1488b9e84c305b41a381290176201a011c77b0a6a0b540d68143055e04c46eb87b70f722a1c5608a7505b2008c281416d87ca1d3c02e80bb126209841e08910811705b42c4808b1e6a0a04153426188560f943a7805d06aa244c05d893101ca1cbc57f8d6504c110b62168952825302ec09480e4860f21b43c54261925a07fc48a4129875e0ea43a7807b06aa0d1c4e2895b0e5e35945cf81ff1de902ee13083e50e9e0174279805f122e1e8c130874f07ca13cc02f83af1326017448b873d01ca07cc1a689591fa60e6449c80bb134e0ebc4c983a9132a237c17d40bb875e0ea429a81ad133223742b8871d0ef61d3c10281f901761e2418388bb09c216ac30385d310da1f3205dc5350ae203442728cb90252211c42580bb11722a9c303874288eb1a8432b861d17020aa4017842e825314d42b8812884c303941308535035a15c438e81f30ef60d541a387c307320e5c5728381096a16a403d830b06560334373814302621edc3dc87bb158229d46f888690eba354428185d70cd6182c24684748f8707cc1d789af06160e5c1cc832b12ee24ec07685d91af5098607281f307ca1d3c02e839912220e5c48a838100f617646948bd4828714d43bd82d504c20abc6eb412997321ee453a8df10c16140a072c74f07ca13cc02f801d025203941aa834710320ebc4e240e58e9e0f94279805f003a04a4072874f07ca13cc41f805f003a04a429a83a900f60c2c1d783a506aa0d1c4ad87c310e21e6c1cb839912ee24ec2ec81431de632b408780cd0656409c6984143875e0e5c4bb8399075e24ec47189b9136623840d683a900f60ecc1d8877b0e9e050c41b8ef4907f1d3c1f284f300be007409487a301cb0d54072483b929e262c2ec8e868f471c743d142458e3a1b8c37286b30d0a09143ae48378cae146240cc05f003a04a40728347100f27143bd85ab136a202c3f7cab916bd0eee6a08abb07751f1e5d5870515310b663bd82d3059a0b6228cc5d9130a2a6407e80ed08110d9e06e836681cb017c00e812900ba244c07283af035f0d1c48c40e580ba0074498805f02521dec0728865158216ac60640e580ba017c4988347123239bc1cc89110ae2233448f89250ef614642d584e11f6e174c1cb83811196230c46481af122a01ec4018a75105e176427e8bbb14b634a401080b9130a40ac072892c8aa722bc7a9412980ba154c1d78993069a245c4ac87c7075201ec1d7899306220e944d5857110ca21c443388530fc629d41f3853502511f1e4d587c38b56388a094c5ab09c235d428e8129021e2f323d5c2292015154e02e85528f4714d43bd8571035a2a822a9c9170a6a06b44d585710ef61c74550442d81fa2282122cb2f0e85050e2b8871d0a6a1e9c3e1824510ca219c53a88b519721d0c0a1868b0d0e154c56b42458f2221142b8871d1a4a175c1228ad709921a1c20882d7885a1d0a122c68b048a2f9200ec01d05ae1e8c1ca89888f472bfc397837f13ad1e6662784a918820b0454642d7803a253416b901106fa275a391c11918ed1bee3ec87db150e2e4c3af44499d8e0fc20d0c08b1bda004a00ec1a10892007437d83af072a0d1c01f46fb872a1c8c182c37d00f500fe182872d0e563c9401f42af902a21b40d685350ef60abc37d47238e5e06b429a877b068e0d5439187990dde0b3c16a83f1102620543dd886d025604545e486fa8f331cbc182472386aa0d1c39783050dde2f2439142d985b231e43af86f31ce91c8e0d6877b0a6a0b3c1f888130f761c8c08c8ef28ddf1bbc49a47238a6a20640d6803b01ba1dec16783f1101e20444098a87158229d43ee82d904ca1e9c6a8875e860b3bf449d401d889200741d783a900f61cbc1a38b9e85ab06b465682d303c71eec7604145900a15a42b7857301ba034427b83471a4e331441b87850f8e0c140a281e285570aac16a40a387460d840d6877b07e20d1c051872311961e6c401813104be0d42391cc9319c913d627a86128dcf24d44ab85d901da03f442d401d80be0684224801d0ace124e3a4846f8e5a1cac654874c874724d44ab8aff0d4a1d34396872b0b3a344200ec01d00f61dec0d685350e4e2a82051cb9f0e5a1cac654803f92763e343a6401d835a14d43bd87ef007e0abc1d1801d0146026c5df43a38e5e2bfc46c42af8ef616bc28c8ae510ce29d45dc401d8fde00fc3978361068e06b429a877b06aa0e8c432887110ce2a1c560879b14ea04c46a88503177200743ae82af0f450e8e1aa81ad0a6a1dec3c585d7171614d439e82cd0f221eac3d38845100e0e8c6b2903916e213242378d23091a124c42388510dce2a1c3cc46fb8a6a175c692880f1022204c5608a750f761c8a01fc72f035a14d41a38355173e206401d86fb05a62e2a01dc03d007600fc7274819835a1dec2d78519022a2b9443286f314d11bee1aa872f06c21dec37d88651582))) (q (q (ReplayFast.packedGroup 6 0x1a646f8b5116b6298c26d82eb00de02d41228069004e159c25f43ef862218bc31986b30d7e08e419f875d1e12232c64f87e30d4e133c54b826a849f17dc12786328373237c1d283a900f60c446248f09193e1a9c267859300ee1b942568bdb086605240dc803302e10136326861f0e3a1de400e84f3068e2f4438c843d206a14941cb8381073201ec27b8789075e1e941f789f711e2260427081190bb20b142f58ed9060219645fe83fd1042367c728804d0832362232cc85d156e200c462865906650fbe1c0807b06161044320805909c204646c480cd07de0caa3d2c30b087a2514270811900b219042088d89019a2f541f7c1f31c2617ac538879b0fc604bc1f7826c8f133204356c97711c60c2c2ec82090d5a0ca439c81510b0605c40e48b2084431204092801d044209de2a1843b1ab5088624082210f1209dc00e8657072e0e041cc807b07761e3c63a89450f47260411385191af23c323c7c8e3127614644bb47898cae00743a7834711be0e646df8fd312720bec2ec86a10452223432dc65b07a60f545ed8c470129196e1888c491e1233ac2678b528443120432d822104ef26a44ce8c751325088611082768ebf08945ea46ad927625dc2ec8209044a0ca444b866d852219ae759807704f109de13b8a4f0ccf287c305cc75138109de1cc871d003a13cc7a08397070201ec18583bb0bda182c50b89b713ee23c4121811909c214ac19987fb0ffe20044018b930f5a1fac4178a7106020c0c3f49021082e09da1ddc30b12a20eec4c642218e9e0ebc4d78ef5138626dc7a083970a6e01644bb89b7082217b46408399087217642298209044220a232dc481068e26a44d3899d0c1f18f4305c53700b205e620884e10872114c4148a7510ea05e2240c481003a182c30789168c170d5c303c657072e0e041cc891500f624444c28d831a51120600e860b0c9a181c2408ddd122d183e3078fd28903193400e835717a210f41cc8397122224541c0807b0616176469482c517aa1bf4112889d05221202305c01d0c16245c310c39712ea183e46f83991b7e24e42ec81c504c212fc2c185930522327c446828300e63cc40b7814917b5182e00e8bd10c0e00741cb8381073201ec27b8f4106ae0c2c49789191246245448885ed048610442ec8d29065607cc308887310fe325a303c347069e245a2a9c19d1a9510b64a980ed08590b6618586e70aa20b6401145518dce2f5227bc30b129e262c2ec8ea517aa089416c8862849f176446f8311049e0cfc5318f091892327c2c980770d5a397c25f817301822232272ca6302e512fe2ec817702e201cc0a6888c891b0534148817088571ce46d943fb85863c1c69f42d980160b621ddc13f1f3235bc5ea8225110a0b660a682911d6605c4157c07700de2c8439c82788523160c2c982799ffe1cdc0084209927635e46bd8bd480d7164c0bb402580d60824027802519dd09de3c786b50b6220f2132c65b0d3a29cc30b426181d23f7a129c66715e1088643a82768437138429484be84271a745398b1a82f32fac424416d8c76390a0a2c5ed0c7a338a011c0230436084c110880c8047255c112821510b50076011801d12d61d3c1f284f300be050e1aa89a4806f128c01b401d804600740a181ff148e0e5c6b28a4a8287008c4c481431496404c352894d200210aa0a1c0230e9e0f94279805f134a00740f9825302ba050c1b18bd518c9050e011825313121764632401d8e9e0f942798023003a292c63283e50e9e008c279801d14960e5c3a783e509e6017c01189a5061601744958143003a292c129815d0ef2240c4c485d906c60d1c19589bf044a00540a680eb033604640bc825b0ace05140b6425b829a3e0c75980cb00ee1bfc2778ffe82f30f943a7805d09e639ba0b6c449025605b44e587b6828b13cc01189030e9e0f9400e805d1496094c4c4805f134a05742ec836306160cac1128015029a03ac0cd8e6f07ca1d3c02e8023125603740a184f3003a292c12989890bb2017c4d2830b02ba0d8c1958225002a02dc4c28a47068e26fc38e87791406240412d814507e2203c4088813150e2b0445a87dd181a1d743a1826516ea1a1c34586bb106a225444985510f0a367c2f887b0828b26242ec8015029a02dc4df836114960f9402e892b140624044818a2b05960b341698261116a1d0c343814502f20f8c04482bf03b2154c0b84145920228ac3d381450fca09e2130c7fb02da1d7c08a87a684b70f943a7805d004613cc00e8a4b04a6176402f89a5061605741b1832b044a00540a68347204e0dbc14c816f03430624090416d8ff61ee44b38332828b280c4808a2b0f4e0f0c631875f1b3e17c43d287fe82871d3c1f284f300be008c4d283af02530d1c4df40bb8d0e183a011c0230e9e0f94279805f017626ac09481318c1224e2094c3e502ba1882072cd65134d028e397803b95fe25d2011c02306aa02ec4b880e503e600ec03d837f01460cac38086ee8147008c1aa803b00f60dfc49a80bb12e203b407e885b126a1bbc395872d034100ee1aa8023017625c439786ef072a2e2a011c16d0a6a06b41a3812901ca07cc3bd8261028601ec393837f00460cac17a803f00760eec051880f10262054543880515821eec4368b5d16fe0d445bc8d1b0eba0d9c6928111047609740988d2704b6175c27b866d0289) (ReplayFast.packedGroup 6 0x1d4240cc641199d20562978c7090271c5476c4025882a0092262c4b7098905e631d817890231c444ec4809822e2022030c3b900c110863888420880310046ae480f8c76220a403c5d91db920160368ad88fd31c546c647ab80061eaa3f2cac920751f7631e87e8888b1c5422247cd862e409a1e7c58b079d1f161018bca8f8718fc722416d8e2205b23d8c06d1965086e388821a80830104411478986222d6237dc0652035197e3888c968c971cbc1b946138c8a2d5a240c3591e3911d603688b084c303d4130443b87ca3f3220dc58d1f150c0e27989fc857b1a94771426f8d3a3bb2132c30d1e6d088e5a2843a842712946614091857a0242035c1a301b204aa026ccdf00e601aa00ec3bb13b5000600e804d0002088c1aa8265042612044d49037168a09bc3254265809a00041aa865f04ca0c0c11183e5182909965488fd284470004026801d0e9e13cc30f843f08ea084c34e8265044629cc20d4475803a01341ae84751652184c37d878917a2288a3c4c39308e91bee17b83af0cb32ec46be8e328c27013423a834d07ca2fb223ac61f009a000432f8605003a1d3c279843f06aa0c0c69a821304ca29cc5f7841b844210bc2a1827304a50c0e026801d06aa106c026800106aa26ac1cc893909e6110c7e982e5043e11d2127c58314210006127801d000201341aa83ef134d093e00e800107de0074000804d049e0c0c1ae834d06aa245c4c98119026214dc0d180d91bc62e52181c355133a26a42a18ada849f0074000804d0606093c1aa841b97a22672127c01d009a0d3429b878913260464719885d10aa200c53a8b5d172a01ec06c824e86070134118c35d06aa245a000c0010f1240644d34001803a01341ae85c1000224c4270852b0602037c1a689c5075e0bdc1188bb11b623b641c887fb0bde106a180c355135500061c98303003a01341a687891352264c1d7899f11ba266437d871d0ef2199412c8bd10e32267421e852509c204642088659101616c41cb87b1108e21cc5ca84fd01a203742bc87411aba184c76c830100011ec65438ac106661d7411c86b31c5d1e261aa804c86071e24026835513260ebc00e804d06aa23744cc85ed0df61c74332825917a21c644ce852509c2396c31d83971db205e41808303009e00023c4c34d00991bee026866d86ba0d5424ac393122d08c617b83af046236c220dca75092908c617b80df0a562ec41c887fb14ea106a034c529172901360268d6500d20074026823107de2562118c231024a01a44b6801d009a13cc13b810712c601ec29b84110e4e1bec49a80d90cda0d1c56a895b12de0bfc44f466d80d2007402686fb126a08c4092827712c619b44b646fb8b2a3454604466d882214dc0d180d9164e21443cd812b0232196e1a3895a846301a400e804d12260fbc55f4069803a08c45c8801d0462150c279806904ed12061f7801c8463007402683ef009a35942408125003a01342798231133a041c03d837d0e7a3d7c4c0872b0e5a13e419ec01100123dc2118c01d009a08c44d3833d00f616d63048e8a867b104432085370e5e091449c80d91afe1ee453a88750a062c646b64231824a13cc083807b06fe0df419e859508de3022083c72f0616091457f87490e8e3c842c08693002200240098231020e0caa19ecc6f09f2154c3a4833d0e8d154e395872d129113e62c8883889730e944d7872f06163a0c1b887490e8e3c842ad867919bd120600e804d07de00742408547159a013400e854715aa12e41ab89a8897312e427c884e8a030b3c6ce86850e8d13e600e863f0a02104420c84f90d4a2bfc3a6872b0e5a16441ab8c9e8a030d5c4d344f986ae25d225cc34f1ff1120600e804d078224442408395122912063528aff0e9a16442a744198bda0b3c0ff8a1916e90fbe1bd84b907220e3c6f0433d8d3616044a4413f92ea0d8439790010eb63c8434d813e849f24e4122c5950d7904fe2c08c9e809b00741228277049e0134122893112e213cc5118f67027e271481a828b98ea295209fc4f314463d9c32b801d087a243409f85f70c5e18cc36386bf067a0cfc1c8895306f6298c03d838f164a0fec7758500827f13cc7b386571c720c6c486801d0e9e0f941c78b2517ae3f344f482fb027e08a432d88a0849f007402684e1048a24c451a8a0f121625c427989ab04ee288c29b8059087a0d1c4e283af18ea046452a864d206a294432084111b12034406e824f1c9e04bc11c879b0c6617ac3828a70849f06740d483c31caa0b341278fd50aa5093e1e187a70df609a2122c01d048a198c6ee4245803a01344b8828b0a8e13842e08a230a520d3c4e283af05ee0914528865715d2295431f8c27048610e46cd87fb0ffe36ac5798a750f9e1fac35a810f07220e3c24a895313d203340e28c2f1b290916026801d12e20a2c511834f138a151c64c83af0a5213e46cd404d87260132110c47d19d906e6092827680d310ec26a85430cc61184234813b1c92301c6c0404d803a01344ac8357068e0e5c1c0839900f624d418581b90aa21b9c034855d0b6a008c0a88121019506e649a855100d2008c2c184ef142101a649a89570aa21b9c3368022809b00745e88481044201343268125003a13cc4ce8059073236fc7e9893900d22d1438c406987ca0d7c4ce864d0e3a1de412789a70372190403486fd07dd)) (q (ReplayFast.packedGroup 6 0xaf469f806f09a612b20cac5d9062224340ca8a6907aa0f4c2de809514220af43d74a699e120fec15e8b80852f16ac29c8439199621ac35984c1052d123e18885ab00b2294429c839112a61dec0d686411216283c51a83e5074a0ecc1d884d107ce387c784871710d2231415e85d5091e13042638e191c821b6a4cdc53b01ee096418d812507ca0e444a98b2514d2266c1af4a69863610ea4cdc58f121a266c2ec83d507a629a4531809509da01bc4508a1581fe05da4fcc3930275276635386e4860f1c743bc8d1b145623240d6830693372f0c4cd49cf81de03fc00a42c9859233647f94195846600d47b7413b827626ac0ca83f186aa25c20cac13b144603dc298874f1f3e067402c8195138a0ebc08c83f114961dec4d7820d139d0fc65118c7513fa29520f1c1e3025d065609d8347135504ee09d89a7033a03dc09283f112da065447346e79ca62ec21f8ca1f0e3a03dc02c8381072e0e6403d84f7068e291c4d789c08277067407b838100f604ec1cc8779024a1d3c0ca899d1f8625647e989390a620fc44c983af02321b9c4d285ab1e4624861068ab91bbd1b9e2ec88df0a76163c53484ed1786223407f821d00e612fc0ba80af18a50fc60928195069a25620cac399072e0f941a38355126a1b9c2a8802309da053481289210a7604847c18195162104ee1c0807b033a03dc09d83f093371764534478997fe39fa1f8c71d07e226744c9805918ea26bc4d489fd13490fc63a78edf087a0e641cb871d0ef204941f8856b102e16ac3c4852f136e0ebc08c825f935e0834257825f06651e261858aa502021c7409283e500b21e244d7897713861764112864d16d6225c787825a902f0c2c552810107ca2d342ec8225114600523c4c71d00b22854320877918ea2764470899b137d15ae49d8945129a01644d743f187320e5c29d80d507e231d44fe83ba87e30c2c4798981128a176455289f91cad04ee1c0807b062203dc1cc871d0ef2067421e870d0f1227a40d685ab0a5e0d1c46e8999133e237c4ce8fd3127201644cd89a90c8219345b58fc714e604ec7918ae50d5a232c46185750e8215ac08b881710ea32241f882cd05a6368456b84151ac504ee02c81ad065a0e941f38d091a8a09ac3dd813b10d23ad2539c64d0a5e16ac0d6871d0ef21f643f08ac10f7e21b46c78e6b0baa1acc06684c10c5e0a5c59b499b80b214bc2d581ad0e1a1c743bc863d0872332c35a86b910d6130c26388571c6a2b5c08b86ac90af2f9c2b58856852f1c5c36d86e317b60a5c4cd486b8baa21ac22a47898a760e643a7834711be3f4c49c85d90b1e29a437f84eb0f122d445ad85bf14c629f2534c58f15a2296e2878bff01de100a50ac9b3135e280a4fec53b15a927e62768225080d27a61a389a493b312dc6658a2a939709a411e8da0833b0f940ce806d00023e4a0fdc4cf0d4e350a0cec19d1396268c000870f03f5272e1aa819d8e1a03dc0ce80011346286c4b48347137a28f402c8a430e3a26be1d781190d5922de63a8a1a833b1d3c0ce856183520004387886703f70d344c941a986aa268a0cec74f035206740f980f70002268c50d8a4312d20d1c3bc89bd135e26f41d7896900b2088c292811918ea290432685610f6e04b406681fa833b1d3c0ce81a990ce3f0a0cec0f70002268c51389ff1436290c51f8969044601643bc8641068e26f41d78397130e26bc29288b7044a085408c8c751116290405b864d1c2615842f587b70fb221cc09782690c2206740d48415078526be56a88bb98ea290245bc3af00b2088c292811918ea290432685610f6e1f640968269019a08e431987050655158608c8a870ac240a419948a78732252a310c5d91acd12562fc8f10878317dc3228ba90c2e0934123c035080504fe3598f2882770ec412340f78782125407b874f07ca1dfc56640f7892a0d7409f83c1092a22dc09d83e500da1d3c02e877f07220fbc61f84d112a603dc4538ad08a8b1a8c77c413f8782125445b83930277269c1ae874f07ca22ec02e862113561dfc81b83e50e9e22ec02e834f12b2264c2c6877f0486088c09f899506a21ffc3f58445133a198c2a284d5027611a209fc72f027e29b416786851b3922ee3a78fc28c430d7431048b7892a22ec45b49679aca290a45dc06d00020f943a7805d07260fbc52148b7878221e643c89a28eff151c7e1805c892b0f0448b84950efe24c245ac0ef01fe22721e0c8790781224e2f68ed716f10f061ab892906ae224c49883c112220e541bf89150f52246a458c6a30a9d224e1ab889307ca0e5c1cc891512220404132838112360c2c5ea8225113a228e12d889f8b32161c13c48938a762b3429d835706aa0e5c48a889304ee227c38384ed06560854112889c913f40945ea88958702246a449c3570202220e1cc891090f300043a78fc300021d3c433c3471dbd213e345860c908b05341b2810b0062319a421ca1517691a0634081ef0c0515863878a87158236945d84337819215820c0c009002621820bfcac1150e06040bf8b5f066d205613f87248ea311ec3a8421f85ca087a356c77b10290356356893a804b035401241798a5205e241fc533186d20f631d887890731ca47b048098a5e2022030c70f00c1203e388880e8fbb1c4c3ee48378a4e29da385c70b1c55208e3208bb68ea3021c73e421f843e) (q (ReplayFast.packedGroup 6 0x16ac12f43b38e9e0f947e1805f10f10ea63a783a8860f0c1c4b442c98a7a2e3a025c04b10ea334423340218e9e008452141b981ee06e400b424597a2005a0cac0f7024a005c051c35504ed00fe1068bb10fde377a00bc3b3059200fc051801701ee13e40ca807b069a09141bd89a519a6264a0cac19509e61cbc1a687e50076109c3bd89bf09722532213c5050232123c213894c807724e41ca803a8a0b1d4c4c944f98592043401f44b98232109a164c3b30592005a213c1a301ae2012164c3e50e9e3f0c00082c907de268a1d9c355007d0c7e33c8376860f0004183806d12b10c1e000870f0cb500fe00b8d65007d078e32b8ad519b62dac2838dc71eed00fe051801701ee078c03d803f06f616d2164c74f00be268a01fc307007e0b2450e877b19a62a52164c31f06fe251201fc3070e4e0b240ca803f12d61c340d6877b0b562b942b38c9306fa255a01fc72700b200fc1d943c18e56106a01fc15d0b362b1c78b874d068e1cb4351803f135e3df21d9c727068e0dfc2b542c9860e17041a3858d063e27f41d98d1505910ece1bf83b1927631d44a8431f8a76302437f8e56860f04943a783070a960c7c3bd83a99f72000451e431f8e9e2b544d08001147a334c1a389bc860f1d3c43380011a1a13e457f872b1a7909163bd900f1349078e12281e30f021cbc79087470e921a4c2c28c9e83c70914279872f1b9a06541a383070fca3c843a3874919c21a4c2c2841b00220024688801319521dec244805902320b3c0f14307807e0e545cf42458e9e0c1c7e18001048a268a183c1250e9e0d1c76f800112d226f450d8c7514820c1c2a58ad4860f049408340a381ee005c1d480a300f50b264b5853b0b1a29b458b86a30d263cea122c74f07ca017c1228c9081470ebc1d282c9024a1d3c7e18001060e028c5ee83911ff9028e09280a3060f0e3c1ca8993134624e45b383110e5e166c325874b06e2031c62b82ef06890b261d7834709710b0e1858aa4849b1cdc506413b8426145200bc0f7002e0b2409d8a23149614e43bd834d138a0ebc24783008277005c4b880f7002e0b24525877b0276093403d8cd31b7a2712126c74f1f3e00045218a4b087a288c02c8539035a0c1c52a86470bee18cc11c824d138a0ebc08c8e4e849b17dc3238ae906220b0c58f824d04dd0b0e213850505861c22183c5ab0e9e3e7c51180590a721dec0d6890b141e28d421c863f18ea21ac66589c50982130c26386b30d6a1ae432b8311068e26ac1838caf0f6e1f64735812f1cd20c7c4e54307835a0e9471a854d17ce09bc42e86df0f361f8c1658d088593005c164856114850b263a780219f3e000200bc0f71176005c1a6819500420e4c1aa81438e9e3b7c38e877913260ebc08c80b98b56248473640218726050a00bc8bb027603dc00b8c6500422ba41c98195024a02e43858297035a1d3c76f871d0ef216ac7368ae5119623242bb8397100620bc6ef89930cae1e3a05cc1950e9e3b7c1838779075e0ecc1d8895b136e26cc47089bf138601640d680b880432ba401083471825093639c8ab480430e4c01041958a6214bc50e40218e9e268438e89e9035a14bc1838195068e16ac7368999133a26a446588c900b210e431f84210f3620b435684531782090411e8dfb004236820cac3b1076627a40d6874f13421de418385ab05920d1c4cc899d1352016405c40179176065409d80f718ca0e4c21e801701ce1494092824d07821c2a073c6470bee18bc70982c50c32186c569831501cd0f0600b824d0e3a0a5c2d58e6d119623241cb8399100620bc2b58ddf132625dc185810117550a5e50e89bf18ea2922126c5250e9e3b7c183843d0ef20ebc1d983b112b6264c4db89b311c226fc1858059035a02e44e186470bee18bc7098ba915a6186c073c6730e121ce47bb40b98b5610e431f885710d6332c26184c711c9005e1c98311087a149438e8779024a1d3c1f282970c8e17dc126862f0c661acc0238017073227a40d6899b068e26747e189591fc216ac4658ae50f363f4c2b38e6b0d42033412d83c0802f0c4429284f30e3a1de41cc89e9035a266c1a388dd133e26744ac80590b56363c46588c90f3621b4735812f0baa033405c810f098e33dc3d980e7002e2d5444642978ef226ec1a389e911be26744ac89a9035a016431f82971fa526ee1cc899b868e24e2373c119150e214c37348bb832a1586567813a833b01b402f4195827603dc1c9874f0ac21d3c0ca88bb12d206744ac48bb8e9e40d476f8001143622ec4de49278bb2359c4c2419d90ce00020cac74f068e268c7e18000827703dc09d89f9032a25c40ce8a23149614e43bd834d138a0ebc24747b592a6243427983e5071e13444dd85d9124e296a247c06d0f6906764fc819d032a04344b84195827627e451180f70636067409283e504b201644cd8a4b035a1dec1bd839100f606541af895314a2288c320820304b2243418d848f074a0f541e98a81012a0b2c167898f0bb201bc1818a5b09da13ac45082bd01fe29940ba430389e60c0c49382831e61296e52d8510891f0f944a9890d09e6134462485d91786249c52d8e98832b292c29c877b00da06544e283af0f690656525805914a2080c1c889530ef606b43208259121a0c6c279874f091e0e3c4c782971376249c54082cb032a1bfc275850516b6) (ReplayFast.packedGroup 6 0x1c44038893901b215ec6fe8439133a356c2a186fa80e314ac46f807d02ba164c0e48070895b19345ef40719b02267410d885510b221d43e780710d0a1a7c42489a680e31dbc36289a90872237c03e8e670d82327c49c80710b26136c27b84ad12b2102c31f8d5288cf0e0401b83a500f6119c1f583e907261cd44d2854d0ae21dc42d28d968a9b0e4c4c941e19ca2367c0f087ac88cf119c03d44f985be199437244678e6a00dc1d283e907320e5c1c988df1272264c03e81c91dd21dbc73385a509c214ac08c87150d82327c6ea859308cd13de3b885b700fa0b7c3328c4687a7133c2c983d288e71a7c32b8d9488e318f46c581ff1da221f21e9c7730bca1b24531408194c6164c53e407f8966387203ec7710ede16dc7b5403798ca0e9401b83d3002e28e439a88f908e611c4236808100fe01f41858db3072e353c62c804d10c10f4e1cc8946839b13e43dc4189866e1c220acc3b1128904a62af8adc806f0c2c1d2801707320e5c01b87350e6e1ce44c889551d86176403b804d10be03b40a683d302de0624092856b065a0482026c0fd1a8d00de1cb839906160e9400b837306e200dc4c8895518b20a0c7848db30292217c0e68ec2806f0e6401b8129006e0e641cb893706160e941b9804d01822eac064837105062f543848a830d8a34b2026c30b074a0dcc02681590abe3ba2026c1931dd100de1cc83a5009a00dc177cc591b6613dc1a38d30839b1a9c1d9403786160e941b981491e1200dc2e085bb1dd105063318afa809b0e5c02680bd868e25da026c30b074a0dcc0a4814106e200dc1cb839907d2005c1d583ad009a153446c800d03ba07bc04a80970f4e25f446c8e510a6a0c2c257870909be2eec4238851017a1e6c1b38782809b0c2c1b882c10edd00de1cb839906160e9400b80370e6a1cdc39c8577121e29344c889551d86298c2ec827b06de057c0a6832b044a11e201bc39707320c2c1d2801706e200dc4878a4d1322255462c828304f63c246d9885f1d86298c2b64037874a0e6401b804d02530d1c49d404d825236cc1858f0906e20e5c1cc8125039a3164141827b068e238c531804c839b0c2c1b980c705dd00de18583a506e60e5c1cc8037039a030449b830b1756253c29584f306e60cdc1b88283129a0cb400b8355095e0cac384876f150618b45e787a4839b0e6401b8397126e181c4a64037824a0c2c1d2837306e20f947848db3029207340af81610afa3164141827b0c1a00da303c3e90c0d00de48180151efa07645b78225015600dc3d741cd86160e941b981491b663c241b883990e7a13cc2be8c5904f618344818363002a025403981cc8c1b0e941f4857d1b660e5c1cc860786160e941b8828318b213cc1b983370e2a046429584e1002e12bc3848ee90ede16944058dd510ba03343cd8bab065604bc301822500b218b42048bcf11e515f61cb839909e615f2026c9bf1af6013444b42ef86160dc44bb82ef1f0d07360bb82251852073405687ae8bab03f4115832a8b6b31d4244457d8616158449b45778e6a1cdc39c8a4d1322255476185d90b2601dc4038173018203f442f456d8b2601dc64a456b8e6a0d1c4e342ef85de1dba2b0c7351e1236cc3b7837109e22fc40f7870885df19fc17741e18dd2078419c454d97e21dba282c57b01b213e653a8d74895f0d5425744f7868e082610485d9127512e627b8a46895f24d44b98f3f0047008c2a84467819a037c49c84bf12e910062008610884f1cb4008431f8e6e0c7a106c20d0802184471f860c87ab1cdc76642af8616002c0768eb3055e12321e9c0ed0f990ece0018073044a4022122c39904890a7614e82dd09c90ebe0508d830f8e10b41c0857d1279028605083a9872e2d3a19fcd01060f384430c430391ae24d44ac895d0a32255a12fc3e51262181c7564245872226aa106c56d1ab106e6458874c832b002c001889c8287098425f403f83fe28a2010c1190a5e00fa00bc017004103de77b841b0e9100863a780211dbe000407b8125137a0ebc08c8245075239bc3bd803f8b5600fa010c34d004102e62fd8fc48043008400bce3d002d008607b8021060e06e43a783a907661dec1a38edf000226f42d583af19a63eb4257402b931a176413c88848043005c07b81250e9e0f940108fc303720ecc29e80b9121a292c4d5877b0a5e16ac1bd807b072213445eb802b0c3e0d7c0a187b5074a0cfc38184df0ca500ae1f28021017226ac26881b901ee005c1d9837b00f62f5c2ec8391121a14f421f820d02860f541e9809500de13641758663060611a42308a5b005613b445041438bb231245e18f8514b502e63a780f7002e00840dc83b3059214f47e187790e3a0e4c6df8fd107323f4c46f89a5134e24e429785ab035a17640a180b9074a0f541e9833f1e462b9404a88c30ace1d0443a8a5b0e06137c329843f135218f42f684d90cc638a423040b98bb2237c6248bc31f8e296a010c017004238240108195068e03dc05c820d8e9e3b7c525897114aa27143bd852f04860ebc08c820d066502e63a78edf01ee04943bc871d07020e5c1cc807b04be0ebc08c84270a5e02e2213c8171299097e185812507ca26fc4bb893b035a14bc2d5810105860994112889704b6159c7428b10804303dc092874f00421de438e83471dbe00044b489bd075e04640ca8e6f0752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1aa8017070201ec39a839707320354091860509e601f4331871902b205e405586c51d6235ac583876d08b616ec3718f7308f6121c5ed86b081571df42b8838100f60c2c39a839707321814279843f0432238c49d89770bb201341778209112e0f641ed8b4906523fc426c84f7015639ea10cc1ad0e6a181401b822b051608644a8428b835a0c2c39a84f307ca049408c8d970972169406687711abe0cac1ed8a830e120cdc1bb829b05260a64372816f09b20762115c98d043304646cb847f0b4a1ffc3b687eb0d661f720bcc30b0e6a2d34481894d0bb201341b18861065605346d9837701d62d2414d829301621b920acc30b0e6a235c49a895700461544257814d07b62d241bb8bdb09b20a6c372407d8a5604941c0807b0e6a0e5c1cc84f30a961c6456a86391d9e01f414b8159136e183c4e141598efa15c40d6803702b228842f682431b2e04642d2847f18321db20acc77d0ae206b401b805905aa104406880dd09c2365c08c81791aee202425a8e4f1416131c1e1407d92b615444b1807d12dd03561aa828b07ca0e641cb838100f60d1c09280a3061603540ac824b077608642ec804d055e16d40114219930231d44ab41238606048c10c822b068e3d2a115c22b068e1baa115c399072e0e041a3807b0cae1c543c741238a4a14d4091421986060d5411589711496294432b8347138a0ffc10c83af81b215cc0e64219921a13cc4a983af0a321cd4185898f0ac217541678b4909b213e4066832b043222840a6815506ee09bc5f886da89f304640d6803719ba11242e284b884570c0c1aa84f307320e5c1c0807b0e6a0c2c115896d120e253c4c5804d068e1764431883b138235e40a68db306ee03ac5a4829b052602c437086e50d8a198c52783e998ea287a115c38100f60c2c39a83970732195c1a3878f07d206b42b8877d1b2e04642d2876d0972033419587c704322fc41bb822b126e053440644b99c0e35d21ffc6570e3213cc092854a87d30fa44a642d58ae206b401b82d5171a1edc3dc87bb150e29d44348d730a061e2c20983fe86070d54181828b868e0a2a181c5c106360f941cc8397070201ec25c8b910cae0d1c125830301aa05641dd8c750f4507267448e48810331d44ce406b91be2d240e484db07b20f6c33284f914d619cc3b5808100d6327a374cd4504d609046d046e7812a2d2473b41cd839a3582282c5050f711b7e06c8e3a820f359408346b989b22e1235ac2430e261be437a8b791b5218aa356c5891ef519a65238a1d1c7225aa316c3d70c59196e3498f7c8ca71c54373418b83160f82280cefd0c8e2ce43a383550b121a4c6888009194e00440098ca90a0222142028d6a82b30d540ac89348c9716e43b845778c9a3ce2125c2231ad6199436284ad1d620dd47178a6b0dfa092c5a48b0707c115ae2a187190cd20d7a157c14d05220aba145c971138a049411180a31ad60a2c511415984b2049411180a31ad605621f4c989120614620b3cb791b52330203ec1f31cb501ae2c18a7c806f005c01b806b14b2297c03e83951da501f600b803700d6296452f807d02ce26b203ec955068e296452f8c09074a13cc4e383a713be0c2c7418c0f02a23c843a38c571d8501ae1d2801700d601f452f864b00d6005c1d2807d14be1dc42d2806d01be0fa466e81191f561d24628856a87d30fa40358017074a01f452f85770c973f24316c3110c3115de03580df09c201b42958017074a01f452f87710b4a375408c8fab137e399c2bb46078ace2ce203ec06b006e181c1bd807c8c0f00dc03580df00da0e941f2852b0c0e0fa461f8311138a13843254607806e243403583a507ca2f5c61f84d11e120dc46da82831a7e0af61b9814906e209ec04a8f09057a2f6c2698751170101ae1d2801707d201ac52f84e10a56181c3168e8b1272265406c86530622264c38a864b823231ec6ea462d8c0e005c0358a5f074a18b2303c65306160c24325865306120c2c035801714be0e9403d83a70c0d194e035801714be0e9430c462d9dfe18b47d5464b80f60dfc1d3893a8c0f181c7d5457b86160dc479f83731e1215ec27881490e1216ec0f787748af70c2c2bd46478d46167458a462d9e561d1c3398c9e8c331dbc3a48c510c1b3c843a386730ad915de360857719bd15b6220856c8ad73c842b546078e921d1c3398f8c8afb1acc3628c6114a901ae01b89ab068e00dc03589c48af701346da406b806e0e9c4ee830b00fa0464486852b074a13cc1aa89710ee21dbc2d286b30d8a202c52a885d10b231d43cd87eb144601ac3ee866312a6294428c85608aef1a8c2c88b148adb00440c0456b8e8e19cc66f454d92a6164c525407d8e521cd44ee4037802e0f9439e803700fa2dec4d6407d8e7a00dc03e84678e6a10ea03ec39300f9043e0c9855f0b7501f61c08467006e265403e89a50a560e943b8876f0b4a1b1471189a910ca1c444298763021e0d340f644f789a60bac4ec407d872601f2239c4b500fd0f4e2958fd719b233f20bdc17b167901f62338037074a237c2798e6700e21bf4380873117a2088c1a68c9f133a12b44ac85371352016431f8711087201f410d8bfd0b4a043c1e98773068a24e435982391afe3294314407d88721c4442c900d0f9e1fac23940719cce237c09287710ede01f42d286c50d8214ac4d4843f193e) (ReplayFast.packedGroup 6 0x3341a689b1173a1fb43fa8a8710a61efc17b806d019a23a44f389e10a5e16ac08c8f450a3a0ce4095812d05660efc27481ab0f1a38f43c2804f13c9082648e8665064e265c0368031019a07cc47489e713ea37a4418834d1c7a27b429289b113ca10f417b8b9d02321fb43fa87f3150e21fc3df8a7b1e8a0ce46b0812b074a0acc0bd893f03560dd404180ef13e2226444785ed041208444bd43f19aca0fc2200c74d08021d22216c59b158e1d34200c72d1e690ffe19389970062084444780c1018603bc5eb8c6b0e5e0ddc14d874b0b0a165c45243fb8182030c1ea43f1864e265c0188bd709a203bc10b888e864f00c419380f1111e08540f4897b01e204041f883fb060227ca1fdc3a1127d0fc649f88eb07e2272445787250e5e0e844f943f1871224fa1ddc6931a050d9e23d84870d610c0e2c683018e9a1d243968d3685df03bc15542e381e22f5216cc259031105e639a8db3029a05e216ac9ef12f607fc4af40a1814227cc4bd838b1391056e27684eb02b50af6101826c855f161468841898312008c3948afe80d70e1c03d402380d625c40118c64851721744448e0e83530c442ec8c4914b600fe2cc8cf4804701ac7e881a900d604941f28189004624d4035839912e1008e147815d0202008c01f82aa81730c2c113898501720b0c0788fc5156a205205cc30b01722612090ccbd104d01ae03583e5187e048403583e517ad04860d4806b0312176414582e50242087610e807308ee321c14c8695001104860358189035220c429d812507ca1764145812105570c5c45142998b0e3b82145c0ff01de04861c988a0820f1a64463406b869a01ac1aa843a80d7041c06681a9031204941aa89ab0516237c39a85d900d60f6c5a4812105c601bc14c82a1043a3a6c446429985060d947e38070820f0c0414c88e7074a0624147803706aa0f641ed899311ba267c46f8095012e041c08c81ad0efa14bc224812b0f6e2a1c4298a5d05560cca14cc8e70352062439a835500d60a2e1cc893880d7237c2ec8db305160a6403588a9097e087403981b102ea0dac5b782a08533237c2ec8db31f8e1214141821d00e60dbc15081b10292405a145c5d91b663aea12bcc511dc106a601b83e512d23e4c01b81a88493207420e41898312092449a839512ad093e394830b1b9a1d2430c858507b616ec306876c8493062412442098c7610e475f8ecb0c4507ae38c86a90e521d3c34e82091a3e07aa124c3551fd105663b781590ee108ae389885d10b2200c3f583390dee18aa10cc5990b0e3df20c4c03703121ca410c822b130e25d45648b30845700dc0c4872904321d3c1c78f65134508663a4859b06aa25a2104c72919fd06260c48fd283df1fb45438f44831306240d0c35512ad06261cb83f082f30f64144837682b316943598dce820f268c08689a4806f005c01b8107135a0e3c4c883e50d122dea083c017006e041c4ef838114b2297c1bf8fa312a9041e01b8017020e25541ca899107322d0c76a412381fa03b442f4107802e00dc8038037002e0c2c48784f307ca049452c839713221764026885f01da35e40a682af068e03ac06a86ff0342032a06ac14d1b662b0c1bb406b80d62562055c395071e24e2053c399070224f2052c56f0ad213ec200407d8b66093a038c175014a05c201dc67503120c7a01bc017006e297c053807100760e441c78ffa80e3029c00b803714be01f201dc0a7002e00dc52f803b014e005c01b8a5f0e923cac2798125061618641ec80710146168424385570ab602ac1244071802e00dc52f80a70e8e1d2479584f3024a01c42d0854b0aaa1c64368876c80e30494279803700e2041a055c37703de2bfc14440a7806e005c52f87490e8e1624053838f2039029e01b801714be1d242c48747014e01ec1be901c814f00dc3048037002e297c316850080e3005c01b8a5f00e20e441c78ffb1e56005c52f87490b120e3c3a386a50d26323a038c03700e2005c52f8aff06aa3f9a03ecaff18dd01c601b83550c1101ae2ec8db306e23c2444682831876327a01fc93505b2255a01bc03f08763f4c122873500d624344a9803706220f5c6248db5057a0fea01bc03707ca04944e28071149606b41af89ab01be00dc33287190a4a046440240719356271417b81250ad6092c511865914a901ae01f843b0e6a09147e9839311be24e42ec806b06220f5c4bf8b5b18923c246d98c9f111a134c353875103c901ae01f839307ca049403589a50ae21df41af89a5035a264c7e9843b048a24e42ec88df0e6a13cc09282e50cca1c642a58d970b4a1db43b886c90d8a2d2412b843f00ca136435c866104ea119410e8e8080d70e4c4c98245127210ec39a83e5024a15ac038824b133a01ac4d48c751fa100fe1a380d500fa292c29a81ad06aa25c45078a35024600dc4e2803f00f60bfc37584e102322ec46d887ff100216942d687eb0f7e20bc1b3812b1de6298406883c3086e35ac52a863d112615f438d876c807f2714525897109e604640558663007e03642b984b8807f1bac1858735138a2434279812512a615ec1ec83db1692048426c803f131e17640268bdb09ee10b44508c170ada053462a403f8232292c29a890d006e0b3c27c80cd007e295436288330eda02bc05385bb0abe05ba01fc47f15c200fa055c1251446152c63a8c9880fb)) (q (ReplayFast.packedGroup 6 0x15242a189eb123a030c4cb810b0212067406280c1056a1694194884710a6202c4d8833513e60e1c4e4873507fd0ca64cb89eb13da389c30742b5833a27ac27089ed1abe087c7138ce913e6159c12986470aca327210fc847150e087c13ac9c9070e09ce19a89f2843f1cd43b883a507ae3d1a061c04f13ca14f44f584e10a8627b42a4891d0a4a198c06688eb068e26c45898119043e27bc13989f104ea16ac4fa835512be0ca41218d65018627cc5dd8303108e2144425893f150e1e6c45c80ed067204ac43b86f30b9a30b213ac4e10ec6215453a8bbb167e27ca139c21f13de013c4f2853d13d613842a189ed0a4a198c06685f70652186c7f6845913e612b45dd89f5108e16ac3bb871d19f5087e02789e50a9224741a389b102322c4c29e89eb09c2150c4f68525019a279c4f080bf108e2144543885310fe1e6c4058a61025a16ac2d689f506aa257c0f2843703f735ac4f841e5848611fc3ee8339056a396205fc4e1177635d44f98567060101f66788068809f02fc4f7807d009e2b34285857b0b8a06c44cb407d817e27bc03e813915990736221854b0e3101f603e80bf13de110c086c54b159902fe06680bf021a27ac208806910a221343fb8a7b068e265c0e6834b12be19041018c5c839b0d1c4cb89eb123a38e41a6895e821b087c1a380bf80fa27b422180cd136202fc4cb8357123a10f4589857313d6040449f8d610f6e2b040e680a301e2223c1ab891d136201f44f6825918ea27c43268ad51cba17fc28489f50c5e0c042d586b31d5627ca061c5670ae22ce44f940bf936201f406680bf018627c4086863b0cca01b403e89ed0a5a10e40f281fb0a0a24720f2c0cd108e01a40f289ea83f7046442986531bf23ea4290410d80fa07940ce40c380fa033405f807d06ba110c56a81e50a9502fe4d8844312be08244f8864d017e10f472e40bf863614641af407d819a02fc4f7807d06ae0d742a3899712be0d3c4d88209152501f603e810d13d602fc13989ee80fb110c05180bf021a10cc4f5891d13de265c08581091c72031406180c112be0cd461f81b1052207ec13c873900fa3c245088377033209ec1a683e2821b04341a3821f932e07960518335187e2f5c0d880ef09fd06c619a84d0821b14ec4d8810d0add02fe32b80bf1bd227aa05fc4f3017e0d541ae89970212047e19a84d1043e30fa05fc4f30446110c4af80bf06ae0d1c48e89b103ce15aa05fc95f09e6088c22180bf1362079c4f88c75123a151c56640bf932e13cc32b8443014623ac1a7810b0212003c06080bf18e617dc11686a1067e0c1c2c9829c817f030405f84f30cae110c475833509a230fc350829107f60bec1f8829d19d60cfc26d848a814700c40138033023e27b413a861d13ca028c4f786570c3617142fb8acd13e2151c48e81b112be31d44d8834703c906c61aa81e4814706c4051899684e703341a385728363009c019811f13da18744f28275005a00c447584d1187e2f5c07980ff123a27ac71c895f08ee321c0d8869500120544139461d8a86187213ac2750c1918763318dac84eb00c401982750147047c4f6810313d60d1c1ab80a313ca03342b9c357123a26c429b841109c204646c48059039b0d544af411f819a047c1ab810301fa24744f5893f0ae60d1c0e689b0823f047c30746198b4a3872307c9f30c1b0cd44cb450582721c6213ac9ef168e195c30e411f8e7a047c4f5810301fe2f5c4cb411f8a0a047c39e81e589a2265a08fc73d0066009c0188505132e17144f7811f03ca247413a86650cc63d344af4275923a26c44f7828f0bf62bdc13a82390fd117ee48e89b11be6257a0cec19d13e907960798bd6823f00c4282899709e61cf42e0834d070e27241a789970212047c0ce8b7a823f23ac62683d7023e07922e2c65717a5141607e893f068e0d5c48e89b10607141412642ef8616099402682ef111d08762ec82ef0606087444745b58bf62a7223bc28f15ee11da2d0c8eb193a229439b8695054a0bac5ad41e18ae21c3c38e85ab09c2008408c8d9710160efc1de81ab10ba21543d3880314ea35cc06e81e08afb158448e89c919a626c22bdc04f020603c42858adf111d15be4af891d04ee2b544f2856b98ea27c22b4c1f317a915867d2805c8aa3089444745199f420172281c71f0d0e1d0a280c4d90dc513ee2ec891489f31d24272c5851f8112fe161891089730a0c16d82a4895f308c13d8b0288930ecc03984bd030e05da216c3871d190ffe18883d706e50fc65048edb1f0d047e18d87350ede1b4419386850d8a27c436486c10d661dc44af88eb06e60dc42af8193193a1b9c34f84f713de25ec1448a8b001e26c408f81ec864f0c441af43038bb20bbc07f888e84e7160c272425380da076c394805e849b03646b04235802e291401b8932844313440508997061609342768fe28423088464e4209887233e2027c327132e0fc4018804f045e08cc712821104121d3c4cb806d06060174216810484230c9c1f8804f006208cc1178e73064e265c104cbd70bb230fa0eec6510c61013e1ae8327132e0fc44f7806d019a07cc48e8209009e27b429d89fd069a088c4f889b104e604645ce82530fda279454388530a6210e431d8f450a421d646fc404f87e227bc1938031009e003c1ff8234809f082448e8327132e00c40f9888f03ba) (ReplayFast.packedGroup 6 0x198c38c853d13d6150c4f680eb0362265c49f813f14ea0464270806713e2149402789e713c2028405f80dd01a2052c0e689c9007603544f789ed01d606c44cb806713e223a44f389e113e604344fa8179067e0844583876d01660d9c2dd410d8eee078201dcb6b0d7e1cdc01d845b0db5028633185f71aca2eb44f980a10ae20c2c27e8fe3081605540a68b1f063e3272075c5c101d607640868347132d0436221812509e638e408689ee83b313cc2e080eb1362110c092854b18ea2a4a075c259024a27943318067027e27c453a81d901d627bc65a8faf132d07661a389971c4e09ca075c9e50cc604fc53a84e119aa24fc03389f104b214d409285c109e6013c47588e913ce27844d88b130bf60464093899710ba214c05f879b1006219406e80d1163a3bcc0a5832b009a223c0e689c91466053412d80d501d6159c0cd84fd082e076419c83331b3e0e946958f3f13e9076606880dd0a6a08ec1e18e510b5a210426485d0839b0bfc6a084ba829704644f389e105ea0c2c5d8833913920edc1e1414786ae170427981cc814b19045c9887514ea124465d80d1014904fe03389f104b21c642928855027e051c7d28126828f019c4f88855027e26c412c8d6b086e399209fc4f30b820d1c4cb819d0d8a3a8c13a4127936204645fe880b086e16ac72e89f481ab24fc321830080f313346754067843e265c1a389b10486187c5a58357123a013c03c89ef0bda035458e806715fe27cc09f814703b20cac112888f024e032426f83d51392046417f8721029d049e10f8997009e03540338aff027e051c0ec832b03e61c6434a861f00f227bc4f985ed0c7a0d1c4d88357123a1494384867b01661b6c36e84c105962f2c5ba87410e7e1f643ed87e110a629d443a886d0c22102c0a5851513d610444f2854313da173c09385a51abe27d20ecc69513e6013c58e871906160c3c4e4888f06460e3449f8449076601cc04382a70cfe1b6c0a5c5dd09ba14f45fd4147827e187c10f899700f227bc06a806715fe27cc0278b1d0bda0d1c4d8824316960d5c48e87190c0632740a3870905ea0c2c18789c9111e0c8c1c68721127e052c2c389eb09c204640a7c7c910060ce20a5c073009e2c741ab891d11d612f40bb814b17b638c40448c7503b2150c4f24147963a1c1c2778551065504fe10f899701aa019c57f89f3009e2c7430f807913de0d1c4d8847d0d4e180c09f89c9071a24fc03b814709361b9436d8ceb05960b7419f828d11120a9c3f18f02828f013c58e8449111e05d418780c90e1104fe35384f708fa013c58e83570e3223ac1858bd5044a223c15a870909da33ac26784cd0a95019e10f8997009e035458e861f00f227bc1a389b106ae247438c843f0e021bfc1958225111e04fc03387390e6e1cd464e86a719d6133c2668499093627b44f2851504b627ac5b8893e80cf27cc0f9863d0c3e27241c6893f00ce053c64e8559028d053e17f87310cee19f44fa86dd07720b2c3ab41478dfe1c0464e8733029e032c0ba81711f060a7c2ef8cea80cf0964475847b08fa13dc35380770e76019c1108175028e2f6c04a86c91e5108862b385990936164c25089eb0db627b4232833f13ca20fc440413f8e521a941808d3b0e56126c67540d58c3e087c4cb807913de0d1c4d8897b01aa04fc4e480a107120c0469d859d127d04fe121872f0e721cdc4f98c9d0d1a11c454582cb027d035630f821f132e01e402780d506160cac1108747060234dc34985571d6d088638c821f132e0354185861f00f2096416a897b13de18f41a389b104860d5c48e89f30d1a362c2388a8b10fa0b2c35987e31e521b7413486b106ce016433a831f13ca1c24064853d09e10846475817901aa0c2c15a41798e521cd405040d592f6272405083890e8e0c045bb893e80f30d1c38c804f1aca1f1c4f9897b01420e84185893f1fc61754007814d00f20224043807101aa0f8c6d9836f0e6e0a2206ac0a102aa003c4f9897b074224fc0bc873508fa1b04110833b0b3d01e60aa814d009e23ac03c80d50e6a2c8206ac0d50dfa1cdc108421f84b21c64475831b043e07cc0fe820312f627bc1fd86fd0e0a0cd461f8bd7155e0ad45ad877f06bd087e12c821f066a30fc0d88bd70bb2279438c804f11d6095c2a3853b123a27ac63a8e39136227bc35082fb0452223c246814d0522177c14e86e484af0cd461f81b117ae17644f989e506361c64292804f13da095c2a0877f13d631342708571065220f4382831713de209454e42578bb2279448e854b18ea0aac4d8888f00e60a642d0859909ee05dc0ba814903b1087e18d8719009e23ac29e85490a8627ac0ce891d13da0cd461f8bd7036231344f98327056a389c04382eb00de136410f85bb04ae1dac37143fb83e607f454e897a86970d5c4cb804f11d60cd461f8bd7036217640e2848d111e01cc0bb816f0b26160c0a48c9d114a2f6c799433f8d661b143ee89f0865314641ab8997009e23ac61f8bd703620ad40e08be109ee01bc2cf815102dd0ad65a486e70ee2064c1b9405585ee01b4208853701be23a44f384e100d204646c4884710a20154543879b1e8a0ce4095817b056606ca10ec06d0bda18f475388be818b25ec57b821c818714d406f81191b0e389a051c0ad01121364738404f809e27943318719009e279405185250a7a))) (q (q (ReplayFast.packedGroup 6 0x3dd211bc21113e2088414e8909046e2c2c15582e1049605ae39b816b0d860a1c188831504a9092e10889f11212088411b8b0b05560b841fc866304960ac437286dd099a0b047ba815106dd0ac652a822103f6181410889f112120ac43588f7502a212ba158c01d13521a9c1ce898c855708444f8890904420a7c11b8b0b003a308c47f8d9105560a240078007168238f408542ab842227c41108909053a0a7c11b8b0b184636444c68c0114ae23fc497801d135207ec4b782030cf2400471e8a5514821ddc38e868d176508de484808905e2071c26c8c010cc639c2110c951053e24bc00e89a9042227c41cf8a550e5e1d2479087470d263dd42c2855b148208dc110429f84220d6c4f8424b8e5e092c35e421f8e8e162410f429d84220a661ac89f084eb227c0b841fb949e00744d481fb14aa1a7413a900112a20e144ed41fb842227c400e89a912120e7c1ce838712a226344ed85d903f60a640ecc06f00e601dc585888503b236ca14cc90913e21a8417484b9054a189465b4291984612bc13d8161054907ee4c685d905d230741e58f3f03f606dc3d5888484eb1a7475c82230e8d09ce2cd8ccc84bb17042dd424b8b12167410f874684230f9400e8df483f72634484807300de01dc0158b49056100761a989f104ba0d4c4f8801714ae092c1278a55003a0d4c1cb89f0803b092c185836106a627c44c683570732254400e8211055607ea125c9db049629541a9838113e1092e125898d06a627c41be89da84970d4c4f8801714ae1ca413987490e8e3cac2c2824a84e70d4c4f8825d948200dc1ab892e83571aec44d85a90b5e131441a85750bae06ac3c8425b8b22160411186971ee901061fe8041104208fc72642578eee334a110c2211385092e34d8f7484471cb43958f74844317046828ba10499087e3498f7483f707ec1954211820203d45208037125d07ee1128215110907ae52a839d073e0e1c60a898d12a2276c0e5858f0bb2078444280ef091907860398a1483bf12bc0b941d98e721cdc7ba41cd802e062452b417b8abe2cd202ac02f094a10d200dc11901be0bdc036884710a22a1c42987f70f363d1419c8bfd064204b4095817b056637dc00d80990f3e020c21c87d700a906c632686c50d99067621c816682fb0e744c3414f90ea1eb4762814e82f316ac0bac7ff10021fac4178810829f13a42738da3081e213a0a5c65f15123afa0a3c7311d2a1dba093c8eb11be0e4c486411f823e30e47bf411f93560e3449c40eb823237aa06ac441002600240088403080e143a061c1db1b99019e06680d71c12019c39e80c30e8e1d247c285fd0ce618da061c73d0dfe1cac2a98f851595019e2cd805f958e1d3437f872d0e5614544f180090861015612e81de809f10e4579403f8bda090c0a74025809e01544af805f132e0d5c1a3891d136200ec4f2805900ce030c4f58b13087a049c2988c75023227d44f8864d16d627f44f685ab01d6272401f8569004900fe4fe89ed0c9a0d5c48e82ef17aa24fc70981a50dfa04bc57f87bb13e621a40a5402592be26c402c853118ea27c45b580eb13920c2c4f788eb13ce27844bd8025127e035416189f31c262a143bb86fd0e0617fc12380210a2a0e9401f40258b560464298864100b206946e4812f05a21edc3de8a8710a61e546ef851d04d20efc37a84e9004a0f0a075c11919a62d743bb880113e61efc06a81a5025d030e03389ef00be265c1ab891d00aa257c1a3803b13ca01644d880c313da03ac0a382d50c9a03144f840c380be265c1a3805512be0d5c48e803b13ca26c4061856a818b17b4208864114322dca061c05f132e088c1a3805512be0d5c48e803b13ca019c4f784110a6e190402c89b1009e23a44f389e10c9a092c5b589f510ce138408c857301b2037406880d513e6030c4e4856906160cac70985eb0c2229c4439879b0fc6214c097826904da1d8c0be809f0785030e38e811909c20bfc1dc8b5d102636c43fd85ef0be216c453a8a6f0af213f2033c05f132e0d1c02a895f06ae247401d86570e32019c4f8903506ae247429d89ed087a049c0f180e713ea27cc3bb857c81431b14751405f80aa257c02788eb066a06c413a8bd70142030c38b806713e228cc02f8c9d00ee13dc5ad8735018a05d41b6814911f503162c985990339017e03688eb0e7205445ad83ff00e227d42c3858300bd030e1a7891d0bb2013c47587190cae198c4f789e51c7227ac06186ff09d613b45ad888f00de3a7c2d040c39d32144c23e848704261682050c275066a2f5c0d889f3063601544af804f13620d7c1a585610e9e028438c8acd0c9a198c4f789f113ca0bdc47588e913ce11ac21c840b0822059c4f583a51786144a050c05512be1c5c7968067014101561aa835d0cca0d344cb891d0e3226c402a89e517a214f44f689eb01be171c0d88335173a0b944f981f301860bf43f4405586aa265c0bc805513de047c5eb405586aa265c0bc835d0cca1c641a689b1123a30fc06285c10a7601544f540c593e6110c2a58bd7073a03120bcc3550c1901566ed805482ab035c6b0414b8eee2a8a09fc63f0cbe2f64134412793ca26c44af843d18ea07ea05fc65703d5027634d809c814339744f8403b93620964331871900ce149429e854313e22c4c4f589ed0232049c42e88590f36200c3f5824d1de6) (ReplayFast.packedGroup 6 0x187c14b43b18c3e0ec21e7c4ad0039039e073801c83c7078c00e43b796d600721d9c9fd00390e8656d801c83db187c0f6438d9c2600721c4d0350039079e0f3801c86eb187c7a0434b9f7e00721a2cf7300390d0679c801c867f2fa400e433b8c26007219aca3300390ca622e801c864f398400e43239936007218fc83300390c0672e801c85fb0dd400e42fb963e007217ace0900390bc65b1801c85df2c1c00e42ed9ad60072172cbc500390b16162801c85bb2ea400e42d598d20072168cad500390b1e60d801c85672ba400e42b18d8e0072155c6bf00390a7e2ff801c853b195400e42998c9e0072143c635003909de319801c84b71b1400e424b8c3e2a0a11bc61f0c05087e2fb801c83d7187c21f41958c8a007203cc64d003900ee0068003001608dc0fd88d7007607ac03c821e8077003411b8547032a002c001853b111600dc47584e1008a0464292825b11e600ec25584a700b2092c48384111b12033406c886f039605da0b5c00d0016000c445803711d60d641a988d711be092c0b54079846e00341ad819504b601e4479425b846e00ec24e84a30092010c2a18462846f00ec24e84a30092010c11b88f30cc6119212ac049008e3eca11bc045010a023c046803b0e2a08dc092800d0006002c00a847d065a012402381fb0d461a9c46b890d04420a244848d6b0c9a243c31987770042334c37e8705074a0dc45fb424b88860114196804904b231d40f38908846f0034001800b002a233c0fd88d7046e222c12588f309c214cc104803b0d0a1a8c34f86a7121a241c46d8571082207fc30a84fc849700ec24e84a30092010c2a48462846f07ec46b803b093a128c02280430a820d04479871504120d6c11b805c83b30f2c39a876e80f30d4c46f8059008a023c0468085001a000c0058c750a6204644848ae9120e38e45778093019a035c1e781cb10dd00ee23e8045065a012402188ed11f200e40068003001601e431c81fb11ae082447984cd04221524232853d0a860654250888b002a00dc01d824b121e04340ec890c83f70034001800b06b207ec10fc88f002e243a104c6390092011c31f8641121237144834079843e082403c88f3121e005c475835b121e005c475835911ae088400e4209810a023c046820915de087c487801711d60d6446b800d08fa011402480471c1219343198ad506b623cc37e87030e0a17dc2928353032a016448388df02320954372849b09320bb428a425586a6237c047800d0006002c17483f311b60a241b883831399082610f890f002e23ac1ac88d7001a012402380430412242432686330bee2b54483852506b60d4c0ca88df1c72342c479840b099a1192104c21f121e005c475847d011e187c367807911e6096c46f820901be0d6c467420986b2235c02282430412095465b890684b7087c487801706a623aa03cc47d0cc601e210fc23706b60034001800b03d6005411b824b11e607ec46b804500920cb46b5821f0039095602282f705960ba446d81fd0fbd092e0fd88d7008a01241968d6b003a090c021800d0006002c331835b1c7a13340ca888b0dca119416582e9083e236c48383af08e221bc323890c846f0034001800b111e08dc4798e3d099a08444458549006e065211bc00d0092011419681fb1ad6007446b81eb08f6087c111c045001a002c001888f065a023c046835711be16ec17b84391dd236ac359876d160a1dca110c045001a087e63a819483f70034001800b04b20d6410f41eb83d62b5400e81fb099e0844479820f11ae00340058003043f223c0c4835d119d084602480432045083e006800b0006223c0228c75119e0d5c46f83ef024d07ee0228049001a0d6c240819503f623ca0f5c045001a000c005853b0a8e150c445819511e600dc47581eb003a07ee63a835911ad07ae022832d00920d646b541d98e921cb43a686a3088107362c385990881070e02c8b08808b01141a488e2808b0034001800b111e01141b088e3068e3e420b5ce39120d0116471808f011a0214023800d000601140058bf706223e1c4878345078a005c447401d853e00720b2c7350ede1dc40b28bf106e20dbc18b812882cb003c18a812906e503e607c842880570b747724029858e1b3a00ec92f003a25bc0e68298803b070c52a892f02d6292400e89a9121207ac1cf8387073a3054520895113b626340e581650212164c2c18f7500560a0c25c82db0d320fe41508a4f161600a45868a30821305dc08481de838705ac524801d1352070c1f789f0838705ac52481d9148216340e141d982d629240ec835904ed07664978a21003a26a41ac896f1c72293c0b58a4904b6070a0b2c5d912120762084c10902be03040a48165021629e40188c5307f1057e0af84ae838700744d487490d7a1d3411189db0d5e0e0c4c6416b803a26a40b589db03860e144a841c3838629541078223043e1d220e1c01d135205ac1c389da82d700744d481fb053a25bc10889f1044208dc510816b038636444c6835b125e38e45208ac9073a29520e1c21113e20d6c10889f1078a270c1d28909044205ac6008a57053a25bc11b8a2103f600744d4892f0a7238e45208ac914aa1ddc247416b921208444f88221053a25bc11b8a21003a26a40fd83f703860fd461181b7125e38e45208ac914aa05ac1ce898d095e09ec0a8816111f6)) (q (ReplayFast.packedGroup 6 0x210c21a44098866112451e892b006e27b4174894d080225ac000873d083626941a480df08c626fc23589d700e230741fc83a506c6309c5fd87fb0052299c36e84091fb911ae20d89a5070e0002224c449087d118e20086630cae19a222ec2e90d42087c15982fb0dca117c6f34449873e0002200c40106b227b21f0c73307c109d60a6827480e310cc14883ff0d4e1a547c4404580e201140b84433886610fe20d89a482cb3c4c21f8164856f0adc7ae44418fb621d46c5443f84aa019a1fdc195043e0fea200c40106ba24aa21acf45125510ce000839d1311109e12d876e86c72534021806f0bb2071c0bb81df06c638544e78844852b042c10482950292077a20dc427083510a6270853f0889109e2138a3d006e10a2213c427149a005c214c35313d9109e213835313da0b644b58e3d068e0a5a213c2d106aa14f403c843d06a60d1c4f680170602293220fc0171499100600b82d91499000600089a50802106e1ab892a8803106c4f680171496076c01b84011479106e000835313490eee1dd841a882f096c3b644019496293459c87471e42161432d43e1810a192c01d43c18d4a324c1e08746876b17644e7425384b60a7409bc76f0eda1b740598199011a0ae404783e08083010c1b94015810a1dc2000c015147a292c036804107ca00041298a4d076a04dc4c487d116721ab43a343b5871e01021b5c5490741081e1688f2d05d901064f6835b149600540208a4d125628f44808a2b1cde3d6406f801b0c0e35d2020cd65148e0ed41038a3d1aca27b41ad892b06d6037c523806d1202280c7ac835908120bdc4b587ed150e214c73784e102322ec407187b101262ff41df824300a601021daca3d1aca27b41ad892b01be291c1ac896b1eb210243fa8797125628f44808a2b1cde13841da8d750ace1d6a1b5c9ed08860d6433440159496105c20d86bd00f60dac2008c5b0e9a1d2400a86af084d105e3958ec913122b1c1cd894c86d70e0c4c441a986d606a2204c9ed06a60d647ac89a5176a25aa0c1c85310fe3a4a04dc24305ee01b419c8c2703062dd44e982ad01361e82203c243080b04643d84007800e003c1a98f268213003c13f85d90e49000e001810882bf000c0af429180060a420efc00303bd100e00184b8856b000c15a43ff800612ba0dac0030369091e001824687bb000c37340b9800602e20d4c00303510f3e0018a5a86db000c3c4436b80062f0a193c00320150c9600188a8863f000c59141bb800606ea18cc0031f890b7e00188fa85b7000c18f42558006308a111c00305bd088600188608423000c456420f80062812104c00314f107ee0018402839b000c20441818006120a0b5c003090905060018406824f000c457410b80060b6a082c00308f102be00188fe812b000c057408f80060f72046c003169102160018b2c80cf000c600404980062f6a023c003166501160018b208087000c585403b8006025201cc21f032a186a011c59b158e34e43a6401d8006126c25380730292058c53c86ed0552299413d836d06d61d4404a400d81ae3742005c003080e102400b885f001a002c44b8f6d1f21002e001800b006e222c450800d111a005c42f872908f2120c242832d06322b24021400d8006005c42f8409080e002c4508dd3006e222c2428ba316720dfc3e9400b8006005c01b888b024a101c201800d003a14bc29280150a260e04005401d806e222c00b873d10be008c01c853d003a122201cc003112e101c09280371116005c08c8393111a1cf423c8403090639fc28980cd1ace21bc2d181a30b92002a00ec003112e10242028c75079d00361c983471119002e001800b10be11e42418485190a000c0c0400b801600341928104801b000c203858f0a76296a005c3250215000e0fd800b0006003401c801d1c7a122200ec00d0016000c01c885b008a0cb401d804908860214450801d10be02fc176843104420d6c2a08357111e392c4468043872221ba00ec00d0016000c00b888f003a0d6c44e401d801a002c0018017111e021445080390086216c0228049008e016463a811903c600741a9888d00ce024a042c00b001a000c01c885b041e005401d8045011a012402380850e9e005c3bb85bd111e023c44e8c7519a60c9c03d8353088222341cf886f039a3f2a047c00d0016000c00b835b111d021639e800b001a000c42d8045065a012442f82ed18ea22741ad8357024d010e00680030016083c296801480730124021800d0006002c0b5889d007212242a48b8f028100e6042808f011a2bbc0058003001a05ac44e8357111a01141ad806d041e0174447885b065a012410482ed0072218c1118733071e203457a812680730034001800b041e005402288ed11f200e440c8881088905ae006800b00060214047808d15de00dc447820f002a14d4022885b11f200e4270816b09120d4c4468df305ee037c431801b0b8e19745dd8ce9064222842b381f303fa19bc406420f801a000c005820f0a76150c2a3848902d62272107c1fb001a000c005820f00921204244835b113a216c0228c75076605aa107c003001a002c42d820f09121354108420f841e0b4200ec90704aa0072014c61f00510ff630f86808147187c05140a181420072033c06700390fc630f83f083bb077400e41b1836200721fdc63100390f8e2bb801c852f) (q (ReplayFast.packedGroup 6 0xcec219422b887e02c4219405d80ba11cc51c405d86261c4402e899f096a12dc259834706a60d5c4dc89e7124a04640c480370486289c115824f0a4627441d386b486270c4c030899f08e611dc51c447993ce00dc492447786aa01e41a3843d060111ce030899f002e11b61a989e6862711b44f380610532267c1ab8719124a14f4189446d80c20d4c4cf428b8076011c15886e283571ddc0d541e58e26079201fc713007d070e31f81c282ff1c4414540218e2a00820adc70f02fd02fe05f815a82cb0f2c0b2446b8b0e3f2a08fc361023d07562e081d488c717042d1445d8b82167a0ebc5c103ad11462e085bc8003179c00044498bca000221fc5e3000110ce2f08000883f17a400041cf839e00020e8c1d1000106f60de8000837f06fc000441d8b06000220dc581000110262bf80008803177c00043ef89b600021f5c4d700010ed626a80008767176c00043638b6e00021a1c5b300010d0626780008677162c00042fb8b26000217cc59100010a5e2c78000838b0714000421d8b2a00020e5c5470001059e29d800080ff072c000406780ce3c4c12a406180ba01e402e807f124a059c4f38037144e005c51c806106360d7c1098340840f0ecc0004167869201fc492806112ca059c50b805913720bdc4fd846d11ea12d425984b100da14c408c852110ba21643cd88030f9e04b419c845108aa037c06780db0476190440f841c82cf26e403f892500c2259402e84b5096601b417a8a2701be059c2958e1d000221745c887f7176a28ba0b3c07f124a14d406f82f700c2259403684730232171c42e83210f36200c6fb40c38a86000203fc35b13ce005c51c834f00c20174103406186ba249412c835913ce005c0c48a3880bb01741ad89e70726018202ec061124a01fc00080c313ce01743be8037035a0624513833b096a12cc25885390c7e016443540c380fe0d64000806d124a14bc4b28925069226e412184b5096e12cc08c822b0a4101fe03f834913720d6449281eb12ca31d46ad8a1680ff249403689e7002e28e40c482d903d6356c50b853104390186030807f142e030c29889248187030c51a835b07de279a061c07f142e0184296800080ff01842928b3a80c328d40308a2700fe25940618925006e059a061ca3500c2289c03f835d12c901fe25a84b300da01fc0618a171bfe359451740c380da12d403f88590fd6215453a885d0fee138406189e706b6249406f8ce90ace1af44e882f907060c844c182030e9a1aac51740c3896e00dc4928549171e28bc1a787dd1371018603080c3052e0bec19dce3d142d0bee25a806d043a24941ad834f13ce26e41f58d9a852f28e44b2835d124a06240b3c35913cd030e51a80c300da1d3c02e81670a8214f44928a1705f6087625a84b30962016431f8455104e214c43f834282cf0d244dc835912ca059c5668a2e82cf0bdc25b84b3043a059c34283b92009030e25a84b700da1634061801713ce1af41a489d113721c9c1dc87651196200c61382fa80c328d425b84b3052e000429d858d00c228e458a8685159e28bc10e883112c901862c684b5002e279c35e834913a226e4030824305f70d644b24297946a01b419d886515820a5c17d8b3914710a5e19d88710f36219443f8853146a01b42b3859b128e0d8c51c82970a8214f44928a170f8205540c489b90692279a14bca390e3218e414b85ed017e28ba1b1c4b5096e12cc258806d1d5e2b9a1a1c2970dea146a19dc33b14690bee68d86bd05f50cee25a84b10b9e159c35e89d10706324c4c14313806e289a17dc72713a10b764c38e3d13010a5e25984b70c450866566898a84270bd421e4191898615d42eb415b959a370c32b85970b0a141c5b48ec2821f3c843a4869b1f010176012801700da017411a839112aa2dec00b8f6480e30d041804001821e291c0008071080225ac219841b00f20bd44d282d1143a14942a0892b00b20a5c196811901260d7c06b82e9129a056c12a82b11d51056e038800100f20bd4168843d076e1504495841b134a0a5c08c8a1d080225ac02c810f148e149404980d7129a0864219832d06be0ba41da8d9102ee05c41b182130322056c28a429780e2000417a843d137e3d641f1841e832b13341a2410f800201c421986a1032a0bec087850b1599043e0878433000201c419d84010d420b740ca821f042e0bec1238313087a0e32087c29700e210cc3508001032a0bec08789bf05ba085c123821f067610f413b83b71eee158c1a18aec852f01c421980010d420b7410b819505f6091c276821f0e11043e219800100e20cec196843d0866000435082dd042e087c0ca8401058900060008071059201c4200896b081215044958297069227b400b810f149910265668001880225ac0008449143a106c4d28409137e31d4495835b1e911026224834f12561024087c46b021e275a204ca1d080225ac02c8a47083626941018a4d002e27b4204813e876b10fc038843300020e7c1c3894d076a275a224ce3d00e110d6081875e881310044b582431ead043e1eb873506220dcc08787708217042c15042938526042a038c071083626941ad8f49000101c6000807113ae106c1c389a480e310cc51e892b006e27b41748449129a01c42048433147a24ac01b89ed05d210044b5841b00f20d244d283f908ba26fc06f83a5148e) (ReplayFast.packedGroup 6 0x309a0dfc3b5177903ce07980e910bd06de1dd8744832b076c3a340c18d82357c1b181be808b07a406181e6801f06544f5800f008a261c6b280c08357010c1b841958636123a0a2c41705de0972075c1b707920fe2064c4150785003e1ab800e81830e5c52140a984ce02465ec865e801f00344f58017008a261c1aa89691252024451f80a91436016433887db10ea362c52181db001e1d1a054c00d13d60d544b48a3f1252024431e8045130e0b3c0ff89ff0cc60d1c38c89bd0a4a030c5ba8119035a1f645d28a8710a621fc52e81e4812300344f58017148a01144c380c101520e5c521839501222ce42c4894a818300344f5801708ee2912054c25b0532065409b87330e6222aa022c31b008a291400b80a8808b0c6c054804513aa030456283811485030606086a51485030602289d5001a0e044f5404586360114054c48f13d5011602280c8813f195c557404586160114195862112960d4c4f5873515fe1f9a022c227147e0854112888b008a1cd43b883d7137a02343b686b306a627ac1aa8969061623f44ff84171abe0d5c11b87dd12521c24444848109de286c455866309ed0116185809f07aa0114075873501520d0c64188ab183e0232022c353018206ac0a2804506ae075a0a2c353013e03040a280a903561cd464180950e7a1554620845c8357027c1a989eb0616051439a8377190609fc04681ab114d06fe02486e08357359c6104145819227aa094c1bf03a200ea060ca430182155463f409f813e03ae064835313d5032600b8a448183290c39780c081531dac39a830b06e6027e39a855f061604240c9809f011a1dac1b2848900921b8405482a48183290c3a38f210d3622aa04fc73506161dc41b883730506027c060804d1e7e222a060c77102520304064832b0e12092c213409f924e2614060812881231a8c817400f8d0a1a940a28986801b123c036835b06920d6449489bd12d20bdc007824301d60d644b48349137a003c121848f05ee0d6c494806d0122027c2928119067220043df800d129606ac4c38383073a27543f28a4283571234522848f00da0d244de835912d2003c048809f0b560bdc121835b1252046419c87ff0fd61ff4462871703561acc3fd887505d21b7434286a1117e28fa0d5c7dd1d56259c51f409f801e0d244de835912d20d6c4948b3b116d0246007835912d20d244de835b1252027c048417d876a028e2308469014628da04fc0c3116d0246007835912d20d244de835b1252123c2468a45159a28fc5da80d7129601fc04883a507720fe46c889d50596261c3e2839d0d0a400452140918406309c14287ff1436198c1da8b9a801f003c1b0848f1f2e01e4048898705d22bfc3528c930e561cb4372849b115502460078383091d003e24789d5001e290c3978aff0fca261c1cd894a801f0b4404f89d500f20d244de835b12520d64247831b091a29143bb81ab147e003c10f839f129605f45d688ab02a200841d28f0906de0c541078091084a0ca430b86a117e105f60d58a3f043e123c03c8de702f906ae4ea848f073a0e7c4c3894b05d206ac6c8829107fe054424441ab93aa123c1a489bd013e12345228777073a261c19a835b12520d644b4839f12961c74168852500f201b418d88fd13fe0e9402183f500de13dc00188ab0ace156c0b780cd176a1fb43fa87f1150e2b0443688b908ea2f8c3ae8503047e06aa04fc9d500f2123c1a4835906b624a42468a45013e1c620a7c07f07f1027e03c89bd05ee25a447e89ff0a4a030c0f48a1b03ce016451f81190406190404980d7019e036c4a587e514861c7424a8239047609dc3c185eb01761fec3dc87db176204bc15e809f06a102ee03688750176053a24ac2f700da2b8c4e94285850a309a246c48d091f0d4c4d1448d891e1ca457f898702ca1232247ca431f2e0e7c033894a891b0e0c4ea448b80fe107422444898d4e1a54455422386c61dac11186e2855727ac00b8a451f260e3c62688f683d3030c21e40458bb20c2c6b380450cd6013444540458e720544022400f843e0aac24a8b690d221cdc3418335001e07a4123428b83a206fc14544098e521d247648f0086d70cec2048cde836709042d34099813206ca04dc36b0711017602e809a835701740d5410d80ba043200dc05d0035053e02e814e83cb01740f240a580ba0292242c05d0dd1083602e820c89070174537448180ba208a207c05d081d0f0e02e83c288f301745b2447380ba36820d9c05d036511b602e8c7887c701743e5435180ba34aa041c05d01050c4e02e878c845b01745d3400f800a003c116428595c2070a070c93b01c226f207ec3510672046448d40f580263de2001c0031b2203b603780428117009407a822b01fa03b407a8037113a085400b8933050a24c4394808b0e910a1601b85d9112908ae48a803712f501861f581d100010176030899f00ba289c1a9835708f1017602e8a35045601844cf82850efa11b2142c31307c60a1449243e380c20d5c4cf43138e2238f438a870d087a26e41f18a38850b08ac2978061133e12d42598353068e279c4dc81ad02321e4c3c5422b82ce1c64030899f068e0b441aa89650cc60d5c50b89b918ea24920e9c33b083d055e0b38acc81f71ccc2758409087e0db4288822b0aca003c18680fb0202061c0ab81d300760a144b0424f8682))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec39a876f0ee21acc36886d50d921b0436b85a50fba222444088870fc621d4417886d18b20b743be832f048a24e40da8142865f159c6288c9f09520aa40f982690c22112c22685ce85bb16940de8343083e327c10d833b13450b6e4d687191f56076c3c3416f934e05bc4d58719132608b41d2863906b6265c092823112b20b44121819d05fe01ec3d480af059e07fc054429f802e0a7a0b7c16f053f0d6c4cb4261859e11c2060c695018105be00b89ad0e7a04946df83991fa60f6404683db1272176403781b504c205bc1b2815104620a660248f30851313dc05742378d921b8c15c876e845b2cec4ce422b9332237408c84e1021a0c0c4d689391cf2019c4ca872105fe00fc21383f305b5018631e85ab0a5e0464121833908fe061c42e879b0fc63bcc14c8d9f06a1005603080148383016429b86410822110c4cc88dd087a138408c82771b1208e406e80d106661fec53a887509fa15e41064007800e05da0cfc7491d921f4a011ca3f14a2008c4a7405b89961adc02d41858d8208ac6af415b833e056c0c2419f804a0d4c3044185801a27aa02fc59b194204042cd8d6500bd056e2cd86bd00f60e0c0574115833e0efc08a4129825210fc20f83630381045608a815b0b5e0612115c76f0333066412e40198032007c1344219823208da0f6c35108d902f61eb81ec815f02bc11680bd12ea0864197898f024a08ac46c834912ee068629a83ea817b08b409280af06a608aa057c987015e25d40d08987015e25d41168259051225ec00b899105ba0f5463a80bc85130d84057c22d015e04641fa40af8662255c71e832f015e262c2688e3d087a26041988957065e263c10c822d07ca0d246838c7507aa0acc4c880e70eee334c4bc40af887a260410c822d0a5e0cbc4c7897d04b20164320842507aa01e41db8991002e1ddc1cf897b1a0e24dc24a809319a6008411c80db019e01ec1df828704ee0f0c158829f012e0a240574425845a31d41fac97706920cbc26843eb8036389a1c4c243046d0cbe1978975045a0e244bd8017024a08ac4c383911eca24da1eac079042601c2197c38912f6005c4c883d508ee0d1c116838912f60cbc4ab83d5130231d44bb43d5845a0e24092822b08860b721c4c36107ca341c1ac8389126e08b46b2898b0432255c6f98987079f2b1c2cd846e871308b46b2898b0432035c1ac8957066b2ed43fa87bf02a90a2e00d85ca84330cd410c835912ad086619a83e5045a0a2c4c583491a0e0dc44c080c304310dc612c844318ea0acc0b3838885170cd4145836186a625d2145c22d06c225dc1b8828b1c72261c1e4c1670e310a2e1b0897706e20cd411688d91302030c1da83c905ea0a2c4c3841f01be1384295801b1c6d0f263028259185608b420382dc86e308b403c866318ea26021b0c349066b08b4092897b04560cbc4c3895702ce1c6419a82dd00f231d44bb83471fa50cd64bd8017045a0494115898703b603da116c91506ae25d41e4897b066a0d844c3837114be26441168391126e2ce479587470b12323c3398fab0eda066415e43c986b624521b8c37112290f166ff821b0b4a1db43598e1b0c46170c723422d922a0dc448a81cb066a264441c871883071c54429887f03062f9c313811b04590e8631f843904861c5427084fd108e2134429887f03061f3c5f386270236113c22985f50be6130c028848286e3005c1b84335866a24521b0c91506c20cd619a837186b625ea1b0c36106b625ec00b883913210dbe2c2872d1e790d862a08718866b0d5c7e9433186b20d744bd8915065f005c16c89908653030c1d0430797e60c1a18fc297079d0b7e1c8838f072625144c08a230b36324a16ac5ed0c76331a0b5c16b0302041423180d4857b155412e42af887a0b520dec1cf037a00ea0a0c4ed02810a9600b8a5e83830fac01d40e98e6a03a46d9808d07b20f6c0e08ff0829305240b842a3922e0a561c38930852713a408d851c84f3246c48884fb116905260a48046841f12fc494402d82e200b40b941ef84720cc470b8286830f1be4197851c82c71a4c157412b9252400435e869309c9026609580990259048e0b38a5903b60eec221860502461b6438c412382ce0eec58b841f086613ac6f240f38e7a0e1c1cf86cb13be00744aa40ed9aaa0f0a00ec5d9003a11f4243827910be01cc34a8402804f058c1ff401d803a0a54076815f004e3b0c39c815103be01bc0398041841e0102013c5d900ee05cc0a6814910be00c43768027055209ec24e80b5007503b600e880707fe061c12a816102a209ec16f8ec2803b00741ff81ef094e3b0c2ab855501e60c7c076816e81e707bc2538ec3083a00741ff82a5148a159c2ec80cd024603cc4d689330a6a1a8450089c705ee01b45098a530a1a0d646c88973074a010c1018097088e1fec23641ef83de0b9c02182e9054507be00e83ff0bb207cc14983a500860f1403789c702de03340918031135a217c074893303de2e7200ec151003a3b0a149c29305220fe200ec5d9029a007442f42a58b32161c76142a38bb22e0415482a300e60a0c42f842b1d85043e0ed810f0e8d0a661028caa8347066c1528357126608d40d18955052e0a62152c1ad06ae24ca14cc16704ca07841e784ed10bd08de0368bc683cb059c11a419583ca1a4c0ca41e5994616247fa41d1874a) (ReplayFast.packedGroup 6 0x245c02c80790692264c1688525023213846c480d9127201a439382ff0772204c2f581c10c1226aa034c01f135a005c4cb835b00be245c1a48993023201a202fc097003e26b400b899701020d644ac835b122e016403c834913261c3c1688525014a269c46e89a302ce084c1db85ab0232017c14780d1025a04bc066819b034a24e40ad8fc713561ddc0108cd3074a01ec0a483f881a307fc32087b70f721ef442988750f2a0a4c28e81f50dea139c6b4840f0c21017e00f89ad002e265c04080790692264c1ad891705a204640b385ab012e0d644ac80590e1e1494057805f025e1edc543885315822d746ef807b030e1ea419c89ab03de1acc755405f815e02041688167003e26b400b899706b6245c1a48993012e110c0cd81a51272364402f83a513561ddc01040c58242317a040c01f135a005c4cb80c5003e26b400b89970692264c04b8c750101029600f89ad002e265c1ac801f135a005c4cb80a5018b0d6c48b40b397a602ba052c01f135a005c4cb8349024a256456680a51326025c2218c75087a344c0f180e71356095c4ca40a5959a007c4d68017132e0d244c980970396245c1b8808186b22562034c07b012e14dc279801f135a1c3c1968443002e265c270843d014a01a428e8e330b4a0d640f38959134e01642088d8901b224e404089ab043a1af2040c01f135a005c4cb84f3012e110c21e8359065a079c4ac805909c214dc4d384111b12036449c807f01a20374320870f13322374040884d00f21f3c1db84570982112424582fb193d01a600f89ad002e265c05280970a6e1c3c196899911ba217442a879b14ea01a44d586df127201fc1ac895900b20dc409689a701ba0344320808080d3025c80086bd083608746738939134e036403440a5803e26b44cc88dd0b56043440589ab10ba1e6c1268130812f02944d5822d133a14f44d184e10186007c4d685ab012e245c05989931016215453a8cd5026102ce00f89ad002e0d244cb40a5845a267429e89a3012e245c061801f135a005c4cb899911ba043416d409b86ba0d3c04d4097933a152411640918e262a1c43f86290c4e1acc6968f4e811f1c4421c885310fe364c10d40818822138427e85670af20834439887b10a620b428e84570b4a1304224401f800e2b340a18917065e001c56681430102269c116891712b20164168808f132e0d7c06280af003e265c01b89a30e7a224403d8091048a24e2048c3d70351023e003822d05a22b340a182dc8103001c5668143122e20c40528958803f1cf423340078a4a266446e8717000e265c00f8917046206d42a485411e5a04f409c834f039625643be899d134601c44c9857109c218fc389824308720e841c0840b08221034209807b134e060c39a87d910ca020422585d71c5a069c2d289390ee20e5c1ed808d015e012403786a118650206121863f16e609ac0f982cf00731714057401f800e265c38b8525024a0cbc01b818906be268c05281670a7a0f543be81ad133a18fc21c80590122023c3598039003e04bc6fc87b6807301640d6877d0166025a00fc9970efa06b40c4832f006e268c1ea863f08720164048808f0d66266401c871111ba020400f85a502261b942608455104e20ac43f88690c4618a40c885f30365044e02483df0ee202ce39a8dba803f016421c863f035a05fc435879b0fc6130473586e5003e0b2c136408f8db602cc260808f1f3a21aa040c0590e2210e431f81ad0efa00dc08985f5047a188c44488870fc620b443682690102114c0c881f90491044e38884730226090480f4091933200e402c84390c7e06b43be88dd0d4e1a8434a8c9f134e1ccc2f68097022e024409f8cf3047a090420a84728123016431f81f9040a11cc08982410121045e388812f0f6e214c74e8df88227044c3c28080812f025c263808f18f621aa040c11706260b3424240398e7a3f4a003c34913260d6c48b835912b2001c29e808107a9001e1ad89170692264c08c871506b225641988007134e029438b85251346344c2b884e1060624e403389950e420bfc01c824306721fec53a87ad09fa17ac20586170d42063a01cc2e504b60fec22c845b0dc60adc01c400786b6245c052834913260964199899d0a7a268c270811904560c0c37e871b0e6a1cc43998939132a327c17f84cd007e096c1a282c7067e129c25582e107ee001c128433386b60964221833307aa344a199c35b05bb0b7448b40e585d202ba062c4410ce102964d5872901ca181405280c51346059c71e81b706de1a4c7f740c5935603940528729006e265c57f8349015e264c0ff8331045a0b4402c80c48663096406181e9133a31d40d840a5935602944ce822d0a7a268c01b89970692264c1d78130836b06d41ae8958836b26ac39480e504b218140a181b50a4a15242a08f2d133a268c14f807900e10a7e27084110c8217b421c8711078902964d5872911ba14e4197895900b20a7c4d18037132e2bfc05781ff014a20a462f843703620b5443d8797172e04c2197c35905b2265a14fc29f132e09641ea82dd98ea0b6e1a48992853f26ac394829f05b6161465042db830a327a14fc017135a165c3518b14836b072c0a1c34f028505be3898428828705bc4c989a7045a0b4414f89ad0e3220c44ac835b132e0b6c0a1899505fe0e9c0ce4143848626ac13080af0bda)) (q (ReplayFast.packedGroup 6 0x31471e80a6818b040406240a781b2029c0b641418dfe0a040848140836702e4384873500f61cc41ab816f028e041c0d9835503f20d1c195819101b203ec00888ef0a7a0e040b641b38e6a01ec1ab810702020d541a380d91c7a0dfc0af40c583f2031419541998022002407d416f8e662ad20a3c729158a2ce4795858503ba15b205cc0b90e061bf40838033044e0cac1258487028e19ec0cc876c81731bf418c81b306ae0d5406c83470202041c0b78e3d02be0e6405c41b3958a2ce42c2822282df040449d816f0e3224ec41c8ef082df142459c8ef082db271405cc0b91261057e4a283b11221041e1aa83d481f7002c44e409d89c217b4208808f0c91025e31f815e80670d4c149874f06ae00cc0ed80f70286027401b800e806707041ab809712620a4c019800f068e27141aa80d902ce0b4471e80b998ea288a04bc2930066003c0b380fb020e01ec18582810e6a02e408483190282025a07dc34301f5041e1c081c0818b06440a0403386a60a6c279835706aa0d1c1a98293119a247c489893112320a340b78525018607a438b8fb1124600cc05182ed00a319042088243088a10e4407816d110203146ff868b0a3e29d443a8051041900ce1498107022e02cc1048241013e0924015803317f21bf438282b5036505be1ab816f159a24b20b7c28d06ae24c41a3891906aa244c59d82d11246090c14e807b05fe1c840b7429d97aa03340b6428d86ae0d1c48c835512260d4c14981f30276028c14e8b3b05a20a34491429d83e60d5c1a3891906aa244c06181e90e2e248c180828d888a2a2416a4183851a1dbc15d82c103050a3615f82b9030506ce14681b2853700dc01240a3814627ba14cc705048109f6395827c80fb104403e4293868e0d541ab81c1002e08d44b981670e320a4c5128933138e31d403c429383820d5c71e823483830d4c01240d58dfe143c1b680d50e76128c25281c103650a4625184a70a1d02be20480ae83030604057417382e602ba04ec09d015d05ae0b580ae82c305840574131826202ba013c027015d00b601680ae81bb0374057428f853202ba0adc28f02b5067e0cf80ae803b00740574283851e3a3a0d1c1a3015d03a607480ae81830304057410f821e02ba04fc09f015d000e00180ae82cb0a3c0b24281886a02ba084c109015d09fe1e080ae84eb09d405740f5851e03d213ecec9015d00ae01580ae84f70a4405741df83be02ba138c403015d09b6147836684d716d4057426587fe02ba12bc28f0859094e44f80ae84a31ea40574107820e02ba05cc0b9015d013602680ae849b40c405742498f8e02ba122c7ab015d090654e80ae847b0a3c7e9422f95fe02ba116c327015d08ae2ec80ae845312f40574227975602ba112cefb015d088e79a80ae843b0994057421798b202ba10ace31015d084e6f380ae841f364405742099b0602ba102c2e7015d012602480ae83f32c74057406f80de02ba0fac27d015d07be17580ae83cf0a0c05741e1850202ba0eec69b015d071e14d80ae80e701cc05741c184fe02ba0dcc28f05e506d654680ae83670a9c057407780ee02ba0d6c28f045d06ae15480ae8353299405741a78d2a02ba0d2c6a7015d066e10a80ae83230894057418f845202ba0a7c3a5029d01d607f80751869061e04283f883070a8405740f38e7a03cc5bd418183c204041328d79064905de08c891082e708241fc409d958a1d2420d809c8033090c3ee820311121fdc40187e300322ed202ec00f1345006600c805c8107020c347417182e202bc397891b063a31f20b8c72f0a9e1cac0b5c6af05d21e6464941619d9213e20afc5290872366c7058daa829717b40a54143828606e43a4414382861a4c17c854f0e8d052e424808f10e5052612d829d0292105c6af86fd0e663eec0ee82711e51052614e876904460d0c129849d076a0abc7dd414388360be47dd413d983e02ba09dc227015d04c679f83db1fe1049e59c8ef71459048609d8176822f1a840574111955e02ba085c73d0d7a40041cd86931f09009e2ec8027038e09541ff815f04f605340b0810b048e234c28a86ff0355011602282b281db38f4512404194a6005c4f7402d8e7201fc20e815102e600b4037804081b7085c05740d18e6a2c02067c39b1221005639983430029028e01b892c80c30184528874f1f7a005c4f985390b56033a030c06106922712030ca230a7a1d3c7cf812512e2283c485811905920bd452881eb048607fc31e85ed0cc6028c1a983b500be0184025c49500961fea067c64100b2283c48583530692017c4e281190126034424a80db019e3bcc076410582ce01fc14b843f15fa16fc0c9817081a7037c06981111b0d02962718017126624c42b38117125a04141c081f303fe01ec05280ae822f0b244918acd0cae141c6c280af060a044e167801712661cd448c825909e60f5431f8243087202443ec8267072a07cc1074105923209643be891f119a38f41ea89230c7e090c09f852d029602a432f80570d161a1c16688870b4e21b46cd83ed0ba503765ea843505c614240b5827f024e118c25384a9054d03660c48912814b0c2c5ea84350e6a0c6413f81270211020604084ed012f38f474b4081820a0604231406980d20be42a640699a7e08744a4405f812e02944d3805f0822007c4d68017132e02041ac895906b6) (q (ReplayFast.packedGroup 6 0x235448985350036068441b86ef12e1001e0038353003e38f4006866306b6011c12d86b3007a029c052809f074a02140628031184e2cfc3fd893114ce019a053c353003e0d2405340158cc6030c0948015037d029e1f28b0f15d627141cd822e814b1dc40038e3d001a198c1ad804704b61acc73c803d06a6007c04f8031159a030c59f83f904aa06340ea80b1023e1b9403d8165022d027e31e80c9119a0062033c0df173a07cc0fe809e800f011c12d803d069226dc1218353003e0d6c49180070d6639e43a780a50ffe20043f587bf0fba0554018815f159a019c12a8d1300f602fc51180c50706083a003c03d11e2011c12d86b3069226dc7ad8243014e2b341a9865706b61494003816712460bdc00680a50232037c3ff87b11c06006c3f581f304c62a6c55940a7808e096c01e8349136e090c35980310fba222440180a586b60d4c4918219003d011e3b7808507a2011c053803d153e1dbc04283d1008e029c12c80a50171029e3318500814b07643b783d1008e01ec01e80a50cae359436e8a230716045a052c76f03b201ec1e8804706a6007c1e6803d136e0d6c491803101920e0c0628385001a067c51140578c1624b201ec0a5007a020c018865700ae1a7c79486e50d92134c24c80850076185c78f818d07f1015e01e80830062195c1ac831b01e21b0402b86fd0e6634cc0578009002207ec08b861680af03c4360803d010600c432b83590636015c2b680090022004c38281fb0c2e186c07a811680af1b24221834906b2020c01e803100ae029c32b835b07c2021c08186e5016203546288b15020205ca06ac34906b2015c1ad8d6501a9040e053844306920d64041803d0062015c1ad869d022e0406221839d02d903c6221834906b2020c01e803100ae029c32b835b06361b7434e8691022e02bc3b780d5818a05b2057c6fd0e6634cc004801101ea07ec30d40a786b200f404180311aca029a041c0e502ca369a02bc43d036100f6221843d01aa09640d8864104060f943a780af05ee090c3e1803d033a02a409f811d055a015c23c8383010502be1ad834901aa246471c800d07ca2bac1cd80af01bb2c3c4e240d586b203541a4895a81ab110c21e81b101aa0d6c48940d588860dd42f6843900da046429880d5074a0f2c0428f4500f61ffc40087eb105e0e0c31185210d66169409e8d5f1ea21db206ac44306ea17b40ac8729014f029c4b840d18a62138414540c98406101a018c031014b0d4c00f403186b225b4068835b125a00c4528872905e208bc60183491382090c0528a1f1c7a101400640a59382032417b892d1822070a018c0d506b60d644b68031014a003449680d1188a03747da80f10cc61334372839d034903c61ac896d01a231141ad892d0062029400680dd1f6a0fa407840a5925a38f41a4866705a100c61ac896d06b624b41f280311c7a0f5450f8c75014900c60688c4506b624b400680d501ba00c47da40d586922702018c0f106b600341ac892d01aa1c5c0d2835900561b941a0849f006103c612d80791e510376731890503420d0a06ac96d0486300c20240d1879601ec1a9801f070e29443948383045d032612c8369125a0f5463a8e3d143d03161e5806a817306c41a5843c816f09540378186814f0e7c1c3893500ce01ea018c0e5063602dc39a80670796034460e8427031a085c0d581bb0076097415e81f31c4a08cc12380a70162157c01886e5128618e433188d3001a3e9c2b8809d1246101c4b140b781ca028c0da40a7873e253a051c487014502960128349161d028e39881848117004c0cc40818c02078434140339a32211c6a8400b86a6009400b800b03b608ba005c00b001e00dc019808b06ae24441cc8930809b26c44de8037123100ce1a983570066002c028813b009901460518a3e809b0a6411340338016003c012803306ae00dc0d74033804a00dc019835506ae244a019c357014a00dc1c0807b110602040528037123e23340fc803306161cd45ea804d056a03ec04481ef029a04c41bb80b1038e1b94331807912461c4c2998050814b00dc1ab8931054a08ba040c00b06ae08d2017ccd300f5002e0e08033002e00bc0528a5906aa25cc50981a307ca0d5c4998347138e0204292853d087a28941c0811900b231d403d812f0502039c3db87b90f7a0104543885310ea1e543208a5d014e002c05b82e30e2e07cc1c68dc904d217ac16980c90c21029e00b802f014a029c52c4081805e005c0528a590102029e10e839912a902060198017005e029452c80a7018a02e41b685870ab21c2418c8d990656089c8128423010103161858c64817300bc00b80a5006602e403d8281018a0b0c17180dd10be042439b80d4818b0a04053802f002e0d5c4998033014a04ec0cd800b06da03c412980808173005c01780a507022962053c02f002e029452c870709d6050463240a5802e043c017c0b9061a0c3c1ab80fb005e2b1459c8f2b0b0a0774004402f81720c34187870706ae03ec0c8810306161c0405287190a2600bc0c182150dae29fc02440a581720c34187835701f60c2c1848701020e00cc29e80c5014a0b6405385870b32061400440c58a7a02e4186830f06ae03ec0c8810306120c2c380810707ca234c01783550306029c0c08229031605ec3b840b9817205bc0a3810706ae06cc1aa8141068e) (ReplayFast.packedGroup 6 0x2fb2009c25100f5003e00382ab00b900260038025001e002400a802a801300240098007004a003c21d40138012006403d40098e6a004c1eb80a1069a002200ac39700c5004e0078007004a004c498866d0026003c4988007004a244c0248007004a004c00889230226002a009c00f0022001c01282d907aa03640b68013072e002a009c007004a003c00882d901b201240b6400f800e009400a807b0026003c3948b390e8e3cac2c286930115004e39487e5006e049a007c03b000e019402880250022004c31d801500f609440558355001e0d1c06c841108320132032c0110002344c5664055800e0dec0124015800e009400a800700aa009201dc0110002344c1684011800e0094008803b00ab0dec00f403b802200660038025002b0df400540119bde004426684d9000e009403d8c85011a31143b7877101161b242dc803a802300640038025002a0ea400c80150022198c71e8007004a1cd404683dd188a109c3b787710d66065c0c985b900aa00ac04580670dca1a1434f805100ca0fc40268a8b01b1019e008873500aa001c0128e3d002a00ac3318237003206e4032c355073a007a02ac7350022023421381eb0cc608dc00c8e3d000e0d742a481b9159a11a40e48460803338f400a80071bde002c00f8025072600aa00ac729045e00443318729046e00ec38c8549000e00945b68e3d002a1b9458a81b906aa0b6400f8a2d019d005639482ef000e0094342869d0d46014404585b90ee20f7c0268dcb031203641c782308023198c71e8001000e009459d85490146004400a801900ca1a8c0458067058e07ac2328055016a3c140eb40678002006403280870e521b4c3b682bd0e91019656280199c7a2cec2a48007004a00ac00c8063801601261c9801e8033001c0128019047900ae49880371485006671e8b3b0a92001c00a8051000200941aa800f068e00dc026893112261a341c082cf03fe01ec5e58735068a09b40a240159676152404386631c7a001c01280150dca012400c800f006e359412f4019800e00941c7801e802b001c01281170d3a08f434e8b3b000e00942a48e3d0031004659d8007004a15243318e3d00ca02b416386e30dca1a1400881170d3a00541af8019801e00dc12f4015868e08f2008c6b300ca15240438e3d0002001c0128051002a1d9c12e876b0abe15740088019068e007c1bd807b06223db41fe83788033001c1af804d1516002a00ace3d000e00940328011002a0d7c0268dcb001500561a3801f06f601ec39a8bf48023021c044806300ca0362000c03d000e009400a801f00560964000835f003200441eb8fc880b718fc70640198056096403c82d103d201c2009c923006e286a008c015003e001c0128fc9000e000400a801f0056313412c835f00130c441b980c7017900060158015003e001c012834f03960b4400c8001001231341018c450c7e1dbc3b886c906860d8c0de803b07de107c02d801119be090c1f380a880230bec17c8bd680130004622802b03960b4400c863f159a0d3c00a801f00da270412180090ede1dc435986c90b4a0d0c21c8629037a3ed44438341105e107c10d833b147d002600a801f000e3132000c015003e001c6268015003e001c012838f002a007c0038025039600040048011018100061a1876d0d9206f4000801187de02347e44009802a001c012806707de0d040468013001200447c840678032072c1688acd069e00ac00a801f000e009403381c5037a0f647cd4067874a107c00085a500b63ed44e08d9b067614a451f405b8c7e17b4101805b19be0dac17d89bd01c201f202dc2f7033900660e582d1159a0d3c092802b002a007c003802511e226dc50f863d06f6006403d86b30e6a1db43b78343011a073c1f7838f07220e4c20f80c100d100ae0038025031200ac4b1835d124500ae02d8007004a062400a801f0056019c1ae81cb12d22b3438c8081188a020c3b78771010a1b241a181bd03a63442041c7331a220d0419d88ef026a107a040c08301021cc43998769049e3442040c081010a023c3b680010d9206f2047c3430ed6344419d8291083e025437040858daa0d043b683431a2102063608d5f071e03040d383b301022ffc547885a81071c0c38386ff09d613b404183630ed60214688838f0182069c1f78c4b03ea00ea042c341067603e420f8221037a02540f886e1035a0692041c4eb0dfe1c1c6af824f0ad9019e494891302ce20c202dc007004a062403c82d1039607a4489814905f900ae0038025002a007c0158189008e0e4c38c81cb028624c2023c6570cca25b2015c5ed0c7600ac16a8873011e1cd47e4402b8312082c1c9802b0e5225c41ae8930805718ec20885ed0a5210e404e808f0296125c413876100b6113a00ac0150016001c1cb8024802b00541ab8355000e00944b88931006e003c1ea834702d900561ab8007004a1ca40a1803701ee003a003c353000e1ca41f2801f002a0d2406e4015803e00ac00a803d81862cea00ac0070e6a01ec394803d002900ae00f80070e6a01ec394803d002a001c3948359003e0d6c71e800d0062198c39a807b0e661cc41518df3070e095c08f8a5104de039401580b7036900c646a8913034225c2003c353003e020c0034015870e288a003c03d000e2a7c71e800d06a6007c73c801506b6001c1a4835912b6)))) (q (q (ReplayFast.packedGroup 6 0xd64003896308220014489835300be037c00585390692256c17b800112e60e7438e8777073e3c6c0728d71001e24d4428868500f61fdc13d8321041e07cc1028042800f001c00b8b8e800f38f40034019874a01ec01383f8800f0d641a9805f0692256c002800b001a244c29a80df05ee2354018801b0b8e20dc0038320802f198c1a9805f06b20d244ad82f711aa0014489800b0a4a14f400680df0062006c2e3883706422cfc003400b807a002c32b83c90032005c1a4805b0016195c02280e5022e1b743728001042617e456680290802083a008c3b900f5002e01680190016017c00b802b001a037c1a4806d00b60f4c008896d12b603444b14011800200b400c800b00be005c1a4802b001a01b406f83d300ca138429583e5006a38e410189f7136e00445ce82f70232024c02e87ed0fea038c3d88053073e2a1c3df823f08da0efc04c4035800200b400c800b00be005c1a4802b001a01b406f83d300ca1384295843d1382287c17b8c750232006c02c8e0300f235d409682390ace1e6c13b84930bd6017438e87c88057001400b834900b6081c00c827f00a2002c02f816700da00b4000803b12e625b44ad89630e3a17b417b85310872046475084df00560a5c01a402b8056143a01dc005002e0d2402d8207003209fc028800b00be059c01680010076287c51289b70e3a0bdc08c800f073e00fc03d815f09be08ac18f403b800a005c1a4805b040e006413f805101ca002c02f802d00ae080c1f2839f161e057c0a78284802f0064005805f00b600b40028001004a005c11a804912e6294c0b382071c7a18f410185ed144a01642988439072233cc4aa840b052e145c07f80ef01f60dec115807a803300140008055003200ec0128041002e08d409180ec8077016c03180690cc607ac01d406980c6016c02a835300be300c1a483e5003200b4002805100d225b44ad89631cb6056c1cd893480d300141a4805b00c60064028805506a6017c60183e5005a01a450f89b7073603240ad815e80d30d4c02f8349005a001431f805900ae14c421c8c750bda38e4679800d0816059c1dd836f0a1e151437f81b680cf271c4b98c751449018e00c835300be081c0068329005a037c03c806d0692015421e83b707a601741c1839b00f61af420d806880bb271451180d114a1006602e8063003101964e38a5301a22892031c00500020d4c16881e50049017602a805b00020e7402f834706a600940208017138e25cc121826080b70014000866506b200941e4823480ab001432b8049004a0d241ac804503d600ec6b28353003201460b68970808b0f240224049800a00040ab823480770014000803a805b00040028933002e00941a9805f028624c41ce8005005a24a40008933002e00941a9805f028624c4007839f04f20414488402d800200144998017004a0d4c02f8359028624c4279804901ca003c1cf807b122203ac03f820f005a000c02182fb00de013e7dd81e7051d01260028143126200044998017004a0d4c00c403b818605f201bc4f50f9100d61cf893480572ffc218847b0682093c6f2841e803f23444a0810c80330e7402f4015802a165c68b4015802a1cac6a640158e92058c3a3401184a208bc13e872d02d60cf2004c011002e0f9439e8b7b072e0022008c001002e29640ed819512aa28ec02f83950015003e1c3838b0013002c02f400798060e8a002c35b06ae017c0128001002e1f52000c00900020d5c00f4001800e009400087291475000600c8011087a00ac007800100aa01ec39a8005006e001c01280150a4e288c14f89708057002403c835d00e100160158007004a0e3c004834f000a1cd432b824d009a27141cf893b01d200ec44b8705031e044415a40058e6a002400784f301360044003802505ee00d41c7804d009203a40028391012e2512002c317000a01340048acd027204cc0008007004a0e94774804f0e06032c0a9821104b9013e39a800f09e61c2419b8372809b036c1354049800e195c39a802500020044004800f159a13cc04d8035071e045c09b80a30a4a00ec2f58705039a08942b686b305ee1cd4036804900b610e404b88871dd220bc30c40498e6a1e743b583911e0e251201dc657022e09041238616806b00241ae8657000e00941c7811700761c1418a83170c2e090401a885a808f2cfc4b8403b8e6a09344b8839f126a03a411582b510b6021c0378244806f001c01280150056001c0128aa914a100ae0038fc9004900661ae8008801f0024003802506ae007c7e4800f0012150416887190032011c566834f1382090c1ab801f05ee004450f806d0c72000439a802b16f21ffc3f5843902ea382c314402b801e00242a082d10e3200640238acd069e27041218357003e0bdc50389050022287c31c8001000e00941d28ee907560eb43b785a50d6614b421c804f02fe024408d87e3104e2f041898eef07ce099a00cc009001e0d5c00f8011000e009416f800f00120d5c00f8007004a00ac004854105a2006432f888906ae007c38c8639000e009410180a9006e200c1f38c2680570e3c0048357003e0d74003802500563f4200cc00906ba0d5c00f8007004a00641bd838f00f609447e84019801215041688357003e0d3c0038243003100de0048357003e0d3c003802517da0e3c015cc4d045d0066012837b1656) (ReplayFast.packedGroup 5 0x12a001c00706a6017c1a4800b000a003400a8aad000624440078df3129d003e000801500062554002891100160d240068aad1aca007c4a94003801e002c1a4835300be001c0068015155a00c406f80030eaa07cc0fe820501ca010c13d83f88007003400580310a6a0d4c02f80df001e0d240038015155a00a4036868500060f4c2708df30036171c57c8ce90642102c2b381f303fa1af401c8a508007003400580310a6a0d4c02f80df001e00041a48007002a2ab4014806d0ae20e7400e8003006e1c743bb80591c722ecc0198df101a624140fb82010ff61ee43c18cad03d900de005800d0ae200c429a835300be037c00780010692001c00a8aad005201b400e80030e3a1ddc5d980330e8637c410181f7040222cc45e88b90ff61ee44828115109632b423683bd07c500c6007835300be00340058005000224cc01689310e3a15c43bb839d0062248c33180370d0a069c0d287431f7622cc0a88ac104ca083c1d28f22806f039413d86e5041e13640214031800a0d4c02f802d12620e74001892d00620394005800112661ddc00685710e3a003c1a48007002a2ab40368533082212443fd88c305ae1a1413d8035041e074403c403581ca09ec36e8c0b041d000e072800f06a600140008657022e09ec37286dd041e000c02183c7093613641834031801e0d4c02f8005005a24c41ce80e501d60d6400081f3188609041168657022e02cc5d7807300ee1c6422f842e801f00141a9805f00f600c40078295005b00140b8881a801f01ec0188001001e00b40ca8a58805b0d4c02f807b0692002c0068015005200b4556403180020014005834906a6017c006801500522ab44888955005b0ee44da402987ca0bdc575401586920d4c02f801500520e7c4e24029801600141a9805f001a005400b8303001a002c002835300be005400b85351216006c41b4017873e24c200ac35300be2e241a9805f07360942003c359002a195c023835300be0e7c1ac8001002a195c003835300be24d400b800f073a01ec072811704261b7413d821f0bf200a4107401786a6017c1ce80168057039c159401786b224d400a865706a6017c08b806b01ca009c107804300de0a240d4827103be161c688401586a6017c1ac834912b60014489800112e6002c00b800d002a25c43bb839f073a008466989350033039400c401586b2005c00a800c802f0d4c02f835912da0014489800b000e258c29c834912b60bdc03680df002e25c401587f50fe61fdc3cb8a7b17063af42b386f10dea124c601874d0d0a00da015c35912da005c4b8800512260d4c02f80df0692256c17b832118060e8c1288b88802f)) (q (ReplayFast.packedGroup 4 0x9cc32b834906a6017c000801514b2019c10f82c5073a0132008c21f00560044191401580060d6400282c9087a003c1398657000e0d4c1a4801502da087c01582c500f60a0c02640158232000c1ac82c9087a195c007800706a6017c036834900161c743bb8cd300f600ac1c487fd118a004e1ce81170069003e001800706b20d2400580050002003c164843d0026244449d895502be078c159895301ce1ddc0174013801e0d4c02f834900260e7c6b289c48027003c003835300be002c0098015001e000c1ac82c9087a195c1a9805f0692087c162839b0099004e0018005059210f4279800706a6017c1a4800b000224cc00981e3002d004e49182f700da090c0bc80fd02560e7c0b6400f8006003c71e8012802b04640aa87f90711004e001834906a6017c009839f07362714249827d1e01004e002800706a6017c0058001002a24b45298a1f01ae0e7c297805907361c8c0098a50802b0d4c02f8003000e002c0028015002e05c41cd8160802b035c19a400f800600141a4800706a6017c1ac800b000200a4488893b12aa23444a788c102ee00340af8945087a01e402c8641092a08e411d828704ee1acc2f586fd001e254c117810b1b4d003e2d5806d0e3a02ec4618eaa801b0d4c02f8003000e198c29e82f50bda090c1c481eb0c7a) (q (ReplayFast.packedGroup 3 0x8c101800500160d240b4852f0232003421e8a2302da190402c8079076e024c24a8f85019a08e4143827705621c0c12a8120802f003c002802d12610056007801301ca0004002800b06b20d4c02f800302ba1ddc00a838700f609e4115802701d609d4228889d08d601cc03a804e802b003c009800b0692000c0b4802119a60062009c35300be0e74007800309e60f940ad80050692004400383590016018449840118692003c0ae83e515d6000c1ac8005059210f400782730cae0d241a9805f02ba00a4003806d0016000400a8933124624c42d5871d0eee004412181790842004c07e401580060d64164843d001e) (ReplayFast.packedGroup 1 0x400180090049000e000835300be003c001819501e62962001c00f0006004c1e78015002e001c1a9805f001e057400184f30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h43 h58 h92 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4086,Z878,Z878⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z316 7),Z3786,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1056,(R u101 Z1896 101),(R u101 Z2745 101)⟩,⟨⟨Z485,Z3925,Z485,Z485⟩,(R u57 Z1250 57),(R Z2141 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z720 7),Z4005,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1504 30),Z2358,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z904,Z4109,Z904,Z904⟩,Z1752,Z2606⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),(R u101 Z1936 101),(R u120 Z2792 120)⟩,⟨⟨(R Z544 u107 107),Z3947,(R Z544 u107 107),(R Z544 u107 107)⟩,(R (R Z1312 u28 28) u58 58),(R u43 Z2195 43),(R u57 Z3112 57)⟩,⟨⟨Z768,Z4024,Z768,Z768⟩,(R u30 Z1520 30),Z2377,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z4135,Z924,Z924⟩,(R Z1817 u107 107),Z2663⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2011,(R u120 Z2834 120)⟩,⟨⟨Z599,Z3966,Z599,Z599⟩,(R u92 Z1373 92),(R u124 Z2265 124),(R u30 Z3178 30)⟩,⟨⟨Z795,Z4044,Z795,Z795⟩,Z1574,Z2435,Z3439⟩⟩,⟨⟨⟨Z182,Z3746,Z182,Z182⟩,Z982,Z1865,Z2689⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,(R u120 Z1217 120),(R u57 (R u43 Z2067 43) 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z680,Z3986,Z680,Z680⟩,Z1447,(R u101 Z2320 101),Z3235⟩,⟨⟨(R u1 Z827 1),Z4065,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1600,(R Z2482 u128 128),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4092,Z883,Z883⟩,(R u101 (R u65 Z1704 65) 101),Z2551⟩,⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),Z2760⟩,⟨⟨Z489,Z3930,Z489,Z489⟩,(R u121 Z1265 121),Z2156,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z736 71),Z4010,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1508 30),Z2365,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z4115,Z909,Z909⟩,Z1756,Z2619⟩,⟨⟨(R u71 Z364 71),Z3841,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1128 u94 94),(R u101 Z1940 101),Z2796⟩,⟨⟨Z548,Z3951,Z548,Z548⟩,(R u92 Z1328 92),(R u43 Z2225 43),(R u121 Z3132 121)⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,Z1557,Z2385,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4148,Z947,Z947⟩,Z1825,Z2676⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1177,(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨Z628,Z3970,Z628,Z628⟩,(R u124 (R u92 Z1427 92) 124),(R u124 Z2269 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z799,Z4050,Z799,Z799⟩,Z1582,Z2443,Z3467⟩⟩,⟨⟨⟨Z191,Z3760,Z191,Z191⟩,(R Z994 u28 28),Z1869,(R u124 Z2693 124)⟩,⟨⟨Z467,Z3909,Z467,Z467⟩,(R u120 Z1223 120),(R u57 (R u43 Z2080 43) 57),(R u57 Z2920 57)⟩,⟨⟨Z691,Z3990,Z691,Z691⟩,Z1489,Z2330,Z3253⟩,⟨⟨(R u65 Z843 65),Z4069,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u30 Z1609 30),(R Z2487 u128 128),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,Z4100,Z891,Z891⟩,Z1726,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z331 71),Z3816,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1087 30),(R u37 Z1908 37),(R u120 Z2780 120)⟩,⟨⟨Z496,Z3939,Z496,Z496⟩,(R u121 Z1274 121),(R Z2166 u122 122),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u71 Z745 71),Z4016,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1512 30),Z2369,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z4121,Z913,Z913⟩,Z1761,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨(R Z572 u28 28),Z3958,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1358,(R u43 Z2232 43),(R u121 Z3142 121)⟩,⟨⟨Z779,Z4035,Z779,Z779⟩,Z1562,(R u43 Z2394 43),Z3401⟩⟩,⟨⟨⟨Z157,Z3715,Z157,Z157⟩,⟨Z964,Z4156,Z964,Z964⟩,Z1840,(R u120 Z2680 120)⟩,⟨⟨Z444,Z3897,Z444,Z444⟩,Z1194,Z2052,(R u120 Z2886 120)⟩,⟨⟨Z635,Z3975,Z635,Z635⟩,(R u92 Z1431 92),(R u37 Z2287 37),Z3215⟩,⟨⟨Z804,Z4054,Z804,Z804⟩,Z1589,Z2457,Z3488⟩⟩,⟨⟨⟨Z288,Z3764,Z288,Z288⟩,(R u92 Z1001 92),(R u37 Z1879 37),Z2722⟩,⟨⟨Z476,Z3915,Z476,Z476⟩,(R u120 Z1228 120),(R Z2112 u107 107),(R u57 Z2924 57)⟩,⟨⟨(R Z701 u94 94),Z3997,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1495 u94 94),Z2341,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z859,Z4074,Z859,Z859⟩,(R Z1631 u28 28),(R u57 Z2497 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4104,Z899,Z899⟩,Z1732,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3824,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1108,(R u101 Z1932 101),Z2786⟩,⟨⟨(R u43 Z503 43),Z3943,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1282,(R u43 Z2185 43),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4020,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1516 30),Z2373,Z3338⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z917,Z4130,Z917,Z917⟩,(R u43 Z1773 43),Z2647⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R u92 Z588 92),Z3962,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1365 u28 28),Z2241,(R u121 Z3150 121)⟩,⟨⟨Z788,Z4039,Z788,Z788⟩,Z1566,Z2424,Z3433⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨Z970,Z4167,Z970,Z970⟩,Z1846,(R u120 Z2685 120)⟩,⟨⟨Z453,Z3901,Z453,Z453⟩,Z1209,(R u120 Z2056 120),(R u120 Z2897 120)⟩,⟨⟨(R Z647 u69 69),Z3981,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 (R u92 Z1438 92) 124),(R u101 Z2310 101),Z3231⟩,⟨⟨Z809,Z4059,Z809,Z809⟩,Z1594,Z2462,Z3508⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3780,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1047 u5 5),(R u101 Z1890 101),(R u101 Z2736 101)⟩,⟨⟨Z481,Z3919,Z481,Z481⟩,(R u57 Z1242 57),Z2126,(R u57 Z2928 57)⟩,⟨⟨Z705,Z4001,Z705,Z705⟩,Z1499,Z2346,Z3268⟩,⟨⟨Z868,Z4080,Z868,Z868⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2519 121),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z4089,Z879,Z879⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3787,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,(R u101 Z1898 101),Z2748⟩,⟨⟨Z486,Z3926,Z486,Z486⟩,(R u57 Z1251 57),(R Z2143 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z722 7),Z4006,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1505 30),Z2359,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z4112,Z906,Z906⟩,Z1753,Z2615⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),(R u101 Z1937 101),(R u120 Z2793 120)⟩,⟨⟨(R Z545 u107 107),Z3948,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u92 Z1316 92),(R u43 Z2196 43),(R u57 Z3116 57)⟩,⟨⟨Z770,Z4025,Z770,Z770⟩,(R u30 Z1525 30),Z2379,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z4138,Z926,Z926⟩,Z1818,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1172 71),Z2022,(R u120 Z2836 120)⟩,⟨⟨(R Z620 u5 5),Z3967,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 Z1375 92),(R u124 Z2266 124),(R Z3179 u58 58)⟩,⟨⟨Z796,Z4045,Z796,Z796⟩,Z1577,Z2437,Z3443⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,Z986,Z1866,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z460,Z3906,Z460,Z460⟩,Z1220,(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z682,Z3987,Z682,Z682⟩,Z1473,(R u101 Z2322 101),Z3236⟩,⟨⟨(R u1 Z830 1),Z4066,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1604,(R Z2484 u128 128),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4093,Z884,Z884⟩,Z1712,Z2560⟩,⟨⟨(R u71 Z322 71),Z3795,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1073 u69 69),Z1905,Z2770⟩,⟨⟨Z490,Z3935,Z490,Z490⟩,(R u121 Z1268 121),Z2158,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z739 71),Z4011,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1509 30),Z2366,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z4118,Z910,Z910⟩,Z1757,Z2620⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R u101 Z1941 101),Z2797⟩,⟨⟨(R Z569 u28 28),Z3953,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1339 u94 94) u122 122),(R u43 Z2227 43),(R u121 Z3136 121)⟩,⟨⟨Z776,Z4032,Z776,Z776⟩,Z1558,(R u43 Z2388 43),Z3386⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z950,Z4151,Z950,Z950⟩,Z1831,Z2677⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,Z1182,(R Z2035 u56 56),Z2843⟩,⟨⟨Z629,Z3971,Z629,Z629⟩,(R u92 Z1428 92),(R Z2271 u107 107),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z800,Z4051,Z800,Z800⟩,Z1583,Z2444,Z3469⟩⟩,⟨⟨⟨Z264,Z3761,Z264,Z264⟩,(R Z995 u28 28),Z1870,(R u37 Z2703 37)⟩,⟨⟨Z470,Z3910,Z470,Z470⟩,(R u120 Z1224 120),(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨Z693,Z3992,Z693,Z693⟩,Z1490,Z2332,Z3257⟩,⟨⟨(R u65 Z847 65),Z4070,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u30 Z1610 30),Z2488,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z4101,Z892,Z892⟩,Z1727,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z332 71),Z3820,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1103,(R u37 Z1909 37),(R u120 Z2781 120)⟩,⟨⟨(R u43 Z497 43),Z3940,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1277 121),(R Z2167 u122 122),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z746 71),Z4017,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1513 30),Z2370,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,Z4123,Z914,Z914⟩,Z1762,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R u92 Z582 92),Z3959,(R u92 Z582 92),(R u92 Z582 92)⟩,(R Z1362 u28 28),Z2234,(R u121 Z3143 121)⟩,⟨⟨Z782,Z4036,Z782,Z782⟩,Z1563,Z2411,Z3415⟩⟩,⟨⟨⟨Z158,Z3716,Z158,Z158⟩,⟨Z966,Z4157,Z966,Z966⟩,Z1842,(R u124 Z2681 124)⟩,⟨⟨Z450,Z3898,Z450,Z450⟩,Z1199,(R u120 Z2053 120),(R u120 Z2889 120)⟩,⟨⟨Z637,Z3978,Z637,Z637⟩,(R u124 (R u92 Z1433 92) 124),Z2299,Z3220⟩,⟨⟨Z805,Z4055,Z805,Z805⟩,Z1590,Z2458,Z3495⟩⟩,⟨⟨⟨Z290,Z3775,Z290,Z290⟩,(R u92 Z1010 92),(R u37 Z1880 37),(R u101 Z2729 101)⟩,⟨⟨Z477,Z3916,Z477,Z477⟩,Z1229,Z2117,(R u57 Z2925 57)⟩,⟨⟨(R Z702 u94 94),Z3998,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1496 u94 94),Z2342,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z864,Z4077,Z864,Z864⟩,(R u92 Z1637 92),(R u57 Z2499 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z4105,Z901,Z901⟩,Z1735,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3825,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1109,(R u101 Z1933 101),Z2788⟩,⟨⟨(R u43 Z509 43),Z3944,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1288,(R u43 Z2191 43),Z3105⟩,⟨⟨Z758,Z4021,Z758,Z758⟩,(R u30 Z1517 30),Z2374,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4131,Z919,Z919⟩,Z1788,Z2650⟩,⟨⟨(R u1 Z401 1),Z3878,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),(R Z2829 u56 56)⟩,⟨⟨(R u92 Z589 92),Z3963,(R u92 Z589 92),(R u92 Z589 92)⟩,(R Z1366 u28 28),(R u124 Z2261 124),Z3155⟩,⟨⟨Z790,Z4040,Z790,Z790⟩,Z1569,(R Z2430 u107 107),Z3434⟩⟩,⟨⟨⟨Z162,Z3722,Z162,Z162⟩,Z971,Z1849,(R u120 Z2686 120)⟩,⟨⟨Z454,Z3902,Z454,Z454⟩,Z1210,(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z651 u69 69),Z3982,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u124 (R u92 Z1439 92) 124),(R u101 Z2311 101),Z3232⟩,⟨⟨Z810,Z4060,Z810,Z810⟩,Z1595,Z2463,Z3509⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3782,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1891 101),(R u101 Z2738 101)⟩,⟨⟨Z482,Z3920,Z482,Z482⟩,(R u57 Z1244 57),Z2135,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z713 7),Z4002,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1501 30),Z2348,Z3274⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4090,Z880,Z880⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,(R u101 Z1899 101),Z2753⟩,⟨⟨Z487,Z3927,Z487,Z487⟩,(R u57 Z1253 57),Z2145,(R u121 Z2943 121)⟩,⟨⟨Z728,Z4007,Z728,Z728⟩,(R u30 Z1506 30),Z2361,Z3321⟩⟩,⟨⟨⟨Z61,Z3651,Z61,Z61⟩,⟨Z907,Z4113,Z907,Z907⟩,Z1754,Z2616⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1126 u94 94),(R u101 Z1938 101),(R u120 Z2794 120)⟩,⟨⟨Z546,Z3949,Z546,Z546⟩,(R u92 Z1317 92),Z2223,(R u57 Z3117 57)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1553,Z2382,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4139,Z940,Z940⟩,Z1819,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),Z2026,(R u120 Z2837 120)⟩,⟨⟨(R Z621 u5 5),Z3968,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1393 u123 123),Z2267,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z797,Z4048,Z797,Z797⟩,Z1580,Z2438,Z3446⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,(R Z991 u28 28),Z1867,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z461,Z3907,Z461,Z461⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z683,Z3988,Z683,Z683⟩,Z1487,Z2325,Z3237⟩,⟨⟨Z833,Z4067,Z833,Z833⟩,Z1606,(R Z2485 u128 128),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,Z4094,Z885,Z885⟩,Z1723,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u37 Z1906 37),Z2771⟩,⟨⟨Z492,Z3936,Z492,Z492⟩,(R u121 Z1270 121),Z2161,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u71 Z740 71),Z4012,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1510 30),Z2367,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,Z4119,Z911,Z911⟩,Z1758,Z2621⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),Z1957,Z2798⟩,⟨⟨(R Z570 u28 28),Z3954,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1341,(R u43 Z2228 43),(R u121 Z3137 121)⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,Z1559,(R u43 Z2389 43),Z3388⟩⟩,⟨⟨⟨Z155,Z3712,Z155,Z155⟩,⟨Z958,Z4152,Z958,Z958⟩,Z1833,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z440,Z3895,Z440,Z440⟩,Z1187,(R u120 Z2049 120),Z2850⟩,⟨⟨Z631,Z3973,Z631,Z631⟩,(R u124 (R u92 Z1429 92) 124),Z2276,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z801,Z4052,Z801,Z801⟩,Z1586,Z2445,Z3477⟩⟩,⟨⟨⟨Z285,Z3762,Z285,Z285⟩,(R Z996 u28 28),(R u37 Z1873 37),(R u37 Z2712 37)⟩,⟨⟨Z472,Z3913,Z472,Z472⟩,(R u120 Z1226 120),(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z696,Z3993,Z696,Z696⟩,Z1493,Z2335,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z849 65),Z4072,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1614,(R u57 Z2490 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4102,Z895,Z895⟩,Z1728,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3821,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1105,(R u37 Z1910 37),(R u120 Z2783 120)⟩,⟨⟨Z499,Z3941,Z499,Z499⟩,(R u121 Z1279 121),(R Z2168 u122 122),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u71 Z748 71),Z4018,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1514 30),Z2371,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z4128,Z915,Z915⟩,Z1763,(R Z2645 u123 123)⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨(R u92 Z584 92),Z3960,(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1363 u28 28),Z2236,(R u121 Z3144 121)⟩,⟨⟨Z785,Z4037,Z785,Z785⟩,Z1564,Z2412,Z3417⟩⟩,⟨⟨⟨Z159,Z3718,Z159,Z159⟩,⟨Z967,Z4160,Z967,Z967⟩,Z1843,(R u124 Z2682 124)⟩,⟨⟨Z451,Z3899,Z451,Z451⟩,(R Z1205 u56 56),(R u120 Z2054 120),(R u120 Z2891 120)⟩,⟨⟨Z644,Z3979,Z644,Z644⟩,(R u124 (R u92 Z1435 92) 124),(R u101 Z2304 101),Z3225⟩,⟨⟨Z806,Z4056,Z806,Z806⟩,Z1591,Z2460,Z3501⟩⟩,⟨⟨⟨Z291,Z3776,Z291,Z291⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101)⟩,⟨⟨Z478,Z3917,Z478,Z478⟩,Z1235,Z2122,(R u57 Z2926 57)⟩,⟨⟨(R Z703 u94 94),Z3999,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1497 u94 94),Z2343,(R Z3263 u123 123)⟩,⟨⟨Z865,Z4078,Z865,Z865⟩,(R u92 Z1638 92),(R u57 Z2503 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,Z4107,Z902,Z902⟩,Z1737,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1114,(R u101 Z1934 101),(R u120 Z2790 120)⟩,⟨⟨(R u43 Z512 43),Z3945,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u30 Z1293 30),(R u43 Z2193 43),(R u57 Z3106 57)⟩,⟨⟨Z764,Z4022,Z764,Z764⟩,(R u30 Z1518 30),Z2375,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4133,Z921,Z921⟩,(R Z1813 u107 107),Z2651⟩,⟨⟨Z410,Z3879,Z410,Z410⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),(R Z2830 u56 56)⟩,⟨⟨(R u92 Z591 92),Z3964,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1369 92),(R u124 Z2263 124),Z3158⟩,⟨⟨Z791,Z4041,Z791,Z791⟩,Z1571,(R Z2433 u107 107),Z3436⟩⟩,⟨⟨⟨Z163,Z3724,Z163,Z163⟩,Z973,Z1852,(R u124 Z2687 124)⟩,⟨⟨Z455,Z3903,Z455,Z455⟩,(R u120 Z1212 120),Z2059,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z652,Z3983,Z652,Z652⟩,(R u124 (R u92 Z1440 92) 124),(R u101 Z2313 101),Z3233⟩,⟨⟨Z811,Z4063,Z811,Z811⟩,Z1597,Z2472,Z3510⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1053,(R u101 Z1892 101),(R u101 Z2740 101)⟩,⟨⟨Z483,Z3921,Z483,Z483⟩,(R u57 Z1245 57),(R Z2138 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z714 7),Z4003,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1502 30),Z2353,Z3280⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4091,Z882,Z882⟩,(R u101 (R u65 Z1703 65) 101),Z2548⟩,⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1064,(R u101 Z1901 101),Z2758⟩,⟨⟨Z488,Z3928,Z488,Z488⟩,Z1256,Z2154,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z733 71),Z4008,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1507 30),Z2362,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z4114,Z908,Z908⟩,Z1755,Z2618⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1127 u94 94),(R u101 Z1939 101),(R u120 Z2795 120)⟩,⟨⟨Z547,Z3950,Z547,Z547⟩,Z1322,(R u43 Z2224 43),(R u57 Z3118 57)⟩,⟨⟨Z774,Z4028,Z774,Z774⟩,Z1554,(R u43 Z2383 43),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4147,Z943,Z943⟩,Z1822,(R u124 Z2675 124)⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),Z2029,(R u120 Z2839 120)⟩,⟨⟨Z626,Z3969,Z626,Z626⟩,(R u124 (R u92 Z1424 92) 124),(R u124 Z2268 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z798,Z4049,Z798,Z798⟩,Z1581,Z2439,Z3449⟩⟩,⟨⟨⟨Z188,Z3759,Z188,Z188⟩,(R Z992 u28 28),Z1868,(R u120 Z2692 120)⟩,⟨⟨Z465,Z3908,Z465,Z465⟩,Z1222,(R u57 (R u43 Z2076 43) 57),(R u57 Z2919 57)⟩,⟨⟨Z685,Z3989,Z685,Z685⟩,Z1488,Z2329,Z3251⟩,⟨⟨(R u65 Z840 65),Z4068,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u30 Z1608 30),(R Z2486 u128 128),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z4099,Z887,Z887⟩,Z1724,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3806,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u37 Z1907 37),(R Z2776 u56 56)⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z742 71),Z4015,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1511 30),Z2368,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z912,Z4120,Z912,Z912⟩,Z1760,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),Z1958,Z2799⟩,⟨⟨(R Z571 u28 28),Z3955,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1353,(R u43 Z2230 43),(R u121 Z3138 121)⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1560,Z2392,Z3390⟩⟩,⟨⟨⟨Z156,Z3713,Z156,Z156⟩,⟨Z961,Z4153,Z961,Z961⟩,Z1839,(R u120 Z2679 120)⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,Z1193,(R u120 Z2051 120),Z2858⟩,⟨⟨Z632,Z3974,Z632,Z632⟩,(R u124 (R u92 Z1430 92) 124),(R u37 Z2278 37),Z3211⟩,⟨⟨Z802,Z4053,Z802,Z802⟩,Z1588,Z2456,Z3483⟩⟩,⟨⟨⟨Z287,Z3763,Z287,Z287⟩,(R u92 Z998 92),(R u37 Z1874 37),(R u37 Z2716 37)⟩,⟨⟨Z473,Z3914,Z473,Z473⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨(R Z699 u94 94),Z3994,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1494 u94 94),Z2340,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z856 65),Z4073,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u30 Z1620 30),(R u57 Z2493 57),Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z897,Z4103,Z897,Z897⟩,Z1729,(R Z2588 u122 122)⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,Z1106,(R u37 Z1913 37),Z2784⟩,⟨⟨(R u43 Z500 43),Z3942,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1280 121),(R Z2169 u122 122),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u71 Z749 71),Z4019,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1515 30),Z2372,Z3337⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z916,Z4129,Z916,Z916⟩,Z1765,(R Z2646 u123 123)⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),Z2821⟩,⟨⟨(R u92 Z586 92),Z3961,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1364 u28 28),Z2238,(R u121 Z3149 121)⟩,⟨⟨Z787,Z4038,Z787,Z787⟩,Z1565,Z2418,Z3432⟩⟩,⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨Z969,Z4161,Z969,Z969⟩,Z1844,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z452,Z3900,Z452,Z452⟩,(R Z1206 u56 56),Z2055,(R u120 Z2892 120)⟩,⟨⟨(R Z646 u69 69),Z3980,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u124 (R u92 Z1436 92) 124),(R u101 Z2307 101),Z3226⟩,⟨⟨Z807,Z4058,Z807,Z807⟩,Z1592,Z2461,Z3505⟩⟩,⟨⟨⟨Z293,Z3778,Z293,Z293⟩,Z1030,(R u101 Z1889 101),(R u101 Z2734 101)⟩,⟨⟨Z479,Z3918,Z479,Z479⟩,(R u57 Z1239 57),Z2124,(R u57 Z2927 57)⟩,⟨⟨(R Z704 u94 94),Z4000,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1498 u94 94),Z2345,Z3267⟩,⟨⟨Z866,Z4079,Z866,Z866⟩,(R u92 Z1649 92),(R u121 Z2516 121),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z903,Z4108,Z903,Z903⟩,Z1750,Z2594⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R u101 Z1935 101),(R u120 Z2791 120)⟩,⟨⟨(R Z541 u107 107),Z3946,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u30 Z1305 30),(R u43 Z2194 43),(R u57 Z3110 57)⟩,⟨⟨Z765,Z4023,Z765,Z765⟩,(R u30 Z1519 30),Z2376,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z4134,Z922,Z922⟩,Z1814,Z2657⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z594,Z3965,Z594,Z594⟩,(R u92 Z1372 92),Z2264,(R u30 Z3173 30)⟩,⟨⟨Z794,Z4043,Z794,Z794⟩,Z1572,(R Z2434 u107 107),Z3437⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,Z976,Z1855,(R u124 Z2688 124)⟩,⟨⟨Z456,Z3904,Z456,Z456⟩,(R u120 Z1215 120),Z2064,(R u120 Z2908 120)⟩,⟨⟨Z679,Z3984,Z679,Z679⟩,(R u92 Z1441 92),(R u101 Z2317 101),Z3234⟩,⟨⟨(R u1 Z814 1),Z4064,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1598,Z2479,Z3512⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3784,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1054,(R u101 Z1895 101),(R u101 Z2742 101)⟩,⟨⟨Z484,Z3922,Z484,Z484⟩,(R u57 Z1248 57),(R Z2140 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z716 7),Z4004,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1503 30),Z2356,Z3317⟩,⟨⟨Z877,Z4085,Z877,Z877⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
