import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3244363) (lf 141839281831940) (lf 141839281831940)) (lf 8338730055520019054755) (lf 106115691372719) (lf 128108608413863)) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (lf 57728185999399) (lf 1044949476249731208) (lf 139104127590573)) (node (lf 7822230220957885309074) (lf 7449485359) (lf 52232641470487) (lf 16577781943)) (node (lf 51129505521685) (lf 99517749035156) (lf 9298167940976811344028) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 55530505183301) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 1523770) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957412) (lf 14832738501) (lf 15906709681)) (node (lf 100615582834835) (lf 1450033) (lf 48934106505241) (lf 8389501021)) (node (lf 2214846487) (lf 1107986125593821334) (lf 1843297) (lf 3211559))) (node (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (lf 125906229436549) (lf 125907840311429) (lf 7315742763)) (node (lf 46730922074131) (lf 129204361732267) (lf 15101206673) (lf 1007715)) (node (lf 84628054252196339615170568) (lf 11879653521) (lf 14967070875) (lf 3252619)) (node (lf 14966841503) (lf 105015911276699) (lf 6913024035) (lf 3375413))) (node (node (node (lf 42333143932933) (lf 3285391) (lf 42333143932933) (lf 42333143932933)) (lf 96218610196643) (lf 57730333745221) (lf 59930162339885)) (node (lf 117108257235091) (lf 90671650296583557193433100) (lf 46734814781461) (lf 1728691)) (node (lf 32437539397651) (lf 12550856883) (lf 123709890977949) (lf 3162383)) (node (lf 106113677893777) (lf 35738221977629) (lf 107598678076771388835266596) (lf 3522875)))) (node (node (node (node (lf 10872832132) (lf 3440973) (lf 10872832132) (lf 10872832132)) (lf 55528088969251) (lf 864796144299262110) (lf 135805726941351)) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (lf 57728186064937) (lf 1925339) (lf 1957999)) (node (lf 1237015) (lf 7449600047) (lf 103367511432038939215052822) (lf 1024123)) (node (lf 85837127663781805736230924) (lf 65424633159703) (lf 1826911) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 3539287) (lf 22541129293829) (lf 22541129293829)) (lf 125905424130211) (lf 55531042086981) (lf 128108608659657)) (node (node (lf 5570224147) (lf 1638472) (lf 5570224147) (lf 5570224147)) (lf 1044931881915941000) (lf 14832738445) (lf 130857723101360)) (node (lf 100615985488019) (lf 106114751783085) (lf 53332287234073) (lf 16980590828)) (node (lf 6375596055) (lf 31339772813353) (lf 123710025212065) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3539301) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113556504708) (lf 1026937276964839556) (lf 16846266603)) (node (lf 15944596496389) (lf 129204361715875) (lf 6107603027) (lf 811059)) (node (lf 84122774184073) (lf 3959857203) (lf 68725718605909) (lf 3350935)) (node (lf 53328528777241) (lf 1126004372998078618) (lf 15369789603) (lf 3506485))) (node (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 99135754527523827993837576) (lf 16980484331)) (node (lf 86321931657349) (lf 90673421238059478307602444) (lf 102762974708232082422267924) (lf 8389566517)) (node (lf 102815008792731) (lf 12550824083) (lf 123709890928845) (lf 3293455)) (node (lf 123705863905425) (lf 68723570810909) (lf 1062977070778040516) (lf 3227973)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342675) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078370853) (lf 106115624206496) (lf 9076870068535266394278)) (node (node (lf 10805715085) (lf 1376296) (lf 10805715085) (lf 10805715085)) (lf 89464347826474012186542088) (lf 6241755205) (lf 16040943847)) (node (lf 30238650343447) (lf 16040468655) (lf 1108003719927611542) (lf 1007675)) (node (lf 720662262378037388) (lf 93696104703966975552176150) (lf 6376087639) (lf 3490077))) (node (node (node (lf 40134925950981) (lf 3277151) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 11953940561512800755716) (lf 128108608430249)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 32438613270563) (lf 53331750363153) (lf 1007733)) (node (lf 819742003801809042) (lf 12953460911) (lf 6376087579) (lf 974911)) (node (lf 10805829783) (lf 35737953542185) (lf 123709958095008) (lf 3522857))) (node (node (node (lf 756688309946753156) (lf 3457383) (lf 756688309946753156) (lf 756688309946753156)) (lf 56627600613411) (lf 179227241021511) (lf 16846250155)) (node (lf 46730922074117) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 2023651)) (node (lf 720660063086346376) (lf 3691405347) (lf 53332555767837) (lf 3482023)) (node (lf 87046201075363972919787536) (lf 35738222026805) (lf 1876069) (lf 3424567))) (node (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 114912455614601) (lf 139104127639725)) (node (lf 117108257235077) (lf 130303739125925) (lf 121510330785941) (lf 2023543)) (node (lf 120409073885339) (lf 93091568025198314593337364) (lf 123709890863261) (lf 3211543)) (node (lf 1335331) (lf 34638576148511) (lf 1062977070777794724) (lf 3260743)))) (node (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 106115624206496) (lf 9076870067985174806694)) (node (node (lf 14026940553) (lf 1474612) (lf 14026940553) (lf 14026940553)) (lf 92919941079177) (lf 100344827939109294114897932) (lf 16040960233)) (node (lf 47832447049751) (lf 12819226791) (lf 48934106603593) (lf 16980598971)) (node (lf 990878240020267148) (lf 105015642742935) (lf 123710025195679) (lf 3277089))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 125908377215173) (lf 15638012073)) (node (lf 7748434236364146507923) (lf 10994736874783114616866) (lf 15101206733) (lf 1007735)) (node (lf 1253401) (lf 12953460909) (lf 16846135515) (lf 794689)) (node (lf 12819095707) (lf 94905178124558541550665770) (lf 6913040483) (lf 3440941))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (lf 56628540137507) (lf 15436677319) (lf 59930565189677)) (node (lf 46732801187861) (lf 59926403964965) (lf 14698602707) (lf 2056403)) (node (lf 87971199090824) (lf 12282405043) (lf 68725718491165) (lf 3547567)) (node (lf 123705863954585) (lf 33539064438813) (lf 107598678076773038304280644) (lf 3359035))) (node (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (lf 1035927981531652258) (lf 936859236700815496) (lf 16980484301)) (node (lf 117110136348821) (lf 1062946280693907596) (lf 117112082825364) (lf 7986798679)) (node (lf 981886983952621714) (lf 99517816152213) (lf 139103053717661) (lf 3375385)) (node (lf 11476967587) (lf 4228309023) (lf 108203214782563847118798886) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 106115691372703) (lf 131407143526599)) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (lf 57727112241161) (lf 181426532859980) (lf 130307497500845)) (node (lf 7822230218758660702340) (lf 3154468903) (lf 103367511432038939215151174) (lf 16577650871)) (node (lf 51129505521677) (lf 12148048020) (lf 9298167940976811278492) (lf 3162395))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 55531042054213) (lf 57731139051561)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 15906480325) (lf 15906513073)) (node (lf 100615985504407) (lf 26941189365801) (lf 53332287332425) (lf 68726792364093)) (node (lf 4228128799) (lf 1107989974220062870) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3424613) (lf 92919001325701) (lf 92919001325701)) (lf 6641602578041397330052) (lf 125908377182341) (lf 7449960491)) (node (lf 29139004465171) (lf 102815948431523) (lf 1008921229187940496) (lf 1007699)) (node (lf 84628054252200188107210760) (lf 12953460881) (lf 9224371956933029675162) (lf 3285391)) (node (lf 1318945) (lf 138001260044443) (lf 13060772241828668530722) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 57729259970569) (lf 68726792233005)) (node (lf 99516339626131) (lf 90673421238059478307651620) (lf 102762974726248130400632900) (lf 1126035161941164210)) (node (lf 50031738724379) (lf 12282388643) (lf 139103053766869) (lf 3211535)) (node (lf 123705863938193) (lf 68723839311925) (lf 107598678076773038304034852) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 864796144030826654) (lf 131407143297191)) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (lf 89462576903014139050622984) (lf 15705260236) (lf 7449960551)) (node (lf 17044108140563) (lf 11879702699) (lf 1108007568553951430) (lf 8389615723)) (node (lf 88521223397517) (lf 93694038668630720082395158) (lf 6510338139) (lf 3293467))) (node (node (node (lf 40133315338245) (lf 3359067) (lf 40133315338245) (lf 40133315338245)) (lf 99517413499043) (lf 55530505150469) (lf 128108608659625)) (node (node (lf 82814444134824463330082835) (lf 1736788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1400875) (lf 15906480269) (lf 130857454665904)) (node (lf 118208171532435) (lf 11879702701) (lf 1794139) (lf 16980590812)) (node (lf 6375858207) (lf 31339772813337) (lf 123710025113761) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (lf 8412526040113757855876) (lf 1630279) (lf 15906726059)) (node (lf 29139004497941) (lf 129205167055019) (lf 5704933395) (lf 679987)) (node (lf 88520954929289) (lf 3557187619) (lf 68725718605853) (lf 3391749)) (node (lf 53328528777233) (lf 1126004372998013082) (lf 15772475619) (lf 3522869))) (node (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 99135754527527676485877768) (lf 15906726061)) (node (lf 99516339658901) (lf 97318390292645) (lf 102762974726246480931749908) (lf 7852564565)) (node (lf 120407194837147) (lf 1482805) (lf 139103322218709) (lf 3326223)) (node (lf 123708011454617) (lf 68723570745373) (lf 1062977070778040484) (lf 3162439)))) (node (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (lf 24741763391493) (lf 12953567408) (lf 8781695141208057757862)) (node (node (lf 14026940557) (lf 1409068) (lf 14026940557) (lf 14026940557)) (lf 89464347826477860678582280) (lf 7315497029) (lf 16040943791)) (node (lf 47830836387863) (lf 11745452199) (lf 1108007568553853078) (lf 8255135803)) (node (lf 8117288054694580748428) (lf 93696104730989123407757334) (lf 6376054815) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 117111747322053) (lf 15638241481)) (node (node (lf 14161191059) (lf 1867876) (lf 14161191059) (lf 14161191059)) (lf 58826892337187) (lf 1513262256791060496) (lf 958563)) (node (lf 963857191877664914) (lf 106114751766697) (lf 104576584825608357357961242) (lf 14093861976347205419070)) (node (lf 12819112095) (lf 35737953542169) (lf 1013431976714698912) (lf 3309867))) (node (node (node (lf 900803498022609028) (lf 3506535) (lf 900803498022609028) (lf 900803498022609028)) (lf 30239724216359) (lf 179227241136199) (lf 9224444023324234498218)) (node (lf 46732801155093) (lf 1417261) (lf 14430150867) (lf 2023635)) (node (lf 87971199107220) (lf 3691405331) (lf 68725987057693) (lf 3490053)) (node (lf 106113677910173) (lf 33539064504365) (lf 57731139264581) (lf 3473719))) (node (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 114912455598217) (lf 16980484325)) (node (lf 117110136316053) (lf 130303739076749) (lf 121510330671253) (lf 974951)) (node (lf 120409073901723) (lf 93091568007182266614972436) (lf 139103322218653) (lf 3227927)) (node (lf 2886000675) (lf 4228341815) (lf 1892455) (lf 3342663)))) (node (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 12953452704) (lf 1908841)) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (lf 128104447402149) (lf 14027432133) (lf 16040960209)) (node (lf 10256777031044749778962) (lf 16040452263) (lf 48934106603545) (lf 16846250171)) (node (lf 990879889489035404) (lf 855784546461073558) (lf 123710025162911) (lf 3359011))) (node (node (node (lf 9740205143287027277828) (lf 3260771) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517413499013) (lf 117111478853765) (lf 1049465172316979368)) (node (lf 1220629) (lf 10994736881380318601250) (lf 15101206729) (lf 974947)) (node (lf 84626873552489231146975240) (lf 11879686289) (lf 14832853147) (lf 3187075)) (node (lf 14966579355) (lf 94905178124558541550665754) (lf 7181475939) (lf 3457325))) (node (node (node (lf 24740152582149) (lf 3228009) (lf 24740152582149) (lf 24740152582149)) (lf 56628540203047) (lf 15436792007) (lf 68726792478765)) (node (lf 46732801122309) (lf 59926403964941) (lf 14430134419) (lf 2056371)) (node (lf 1269787) (lf 12550840499) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 123708011454623) (lf 68723570860077) (lf 107598678076773038304280612) (lf 3391803))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 1384489) (lf 8560226109437932765320) (lf 16980484269)) (node (lf 117110136283269) (lf 1062946280693858444) (lf 990909030104334484) (lf 7986798647)) (node (lf 1286173) (lf 12148162724) (lf 139103053652125) (lf 3408153)) (node (lf 12013838499) (lf 106115691405495) (lf 108203214755541699262988326) (lf 3539273))))) (node (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 105015911309487) (lf 131407143526567)) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (lf 57728185999397) (lf 1794253) (lf 139104127393965)) (node (lf 7822230220957683957892) (lf 7449468971) (lf 103367511432038939215151126) (lf 135805122822326)) (node (lf 85835946946058649289785356) (lf 1499191) (lf 9298154428528259072156) (lf 3195163))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 46734143692805) (lf 1621353597059760200)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 1044928033423917192) (lf 13758931085) (lf 130857723298000)) (node (lf 118208171548823) (lf 26941055115281) (lf 53332287332377) (lf 114852565098911132447113276)) (node (lf 2080595991) (lf 9076653868811560468630) (lf 6510338081) (lf 3326247))) (node (node (node (lf 110511187370117) (lf 3457381) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113757855906) (lf 954875284611965060) (lf 16040960235)) (node (lf 46731190509587) (lf 129205167038635) (lf 1728595) (lf 1007667)) (node (lf 84628054252200188107194376) (lf 1466419) (lf 1810525) (lf 3293443)) (node (lf 18144022470681) (lf 855786745484361882) (lf 15504023779) (lf 3424565))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 99135164195684672269221896) (lf 13429720636300764741676)) (node (lf 117108525670547) (lf 90673421238059478307651596) (lf 102762089264516544363790356) (lf 8389566565)) (node (lf 10404368998033204142098) (lf 12282388627) (lf 121510733455517) (lf 3244303)) (node (lf 123708011454621) (lf 33538661785629) (lf 128108474179749) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (lf 55528357404707) (lf 860289795624386718) (lf 135805189808295)) (node (node (lf 3288604689) (lf 1245208) (lf 3288604689) (lf 3288604689)) (lf 89464347826477860678582308) (lf 1679437) (lf 7449927727)) (node (lf 30238247673875) (lf 11879702695) (lf 999917328870719638) (lf 8389615707)) (node (lf 121506572230805) (lf 93696104730989123407855654) (lf 6510338135) (lf 3326235))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565667) (lf 55531042021381) (lf 15638257865)) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (lf 32438747504683) (lf 1712209) (lf 129757943038128)) (node (lf 118209782145171) (lf 106114751783081) (lf 6376104027) (lf 139105000063196)) (node (lf 86441664369572614550798358) (lf 35737953558553) (lf 123709890896033) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3408231) (lf 110512261177481) (lf 110512261177481)) (lf 1368103) (lf 56630687899719) (lf 16846282987)) (node (lf 46731190542357) (lf 1053937981860438178) (lf 6107619411) (lf 111830139851395718072385586)) (node (lf 88520954912905) (lf 3557187603) (lf 53332555767885) (lf 3449251)) (node (lf 53328528744465) (lf 1126002723126591642) (lf 15504007331) (lf 3359031))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 100617059360931) (lf 99135754527527676485861384) (lf 139104127639781)) (node (lf 117108525703317) (lf 97318390292621) (lf 102762974726248130400518164) (lf 7852564533)) (node (lf 102814874558611) (lf 93089501971846011145191444) (lf 123709890928797) (lf 3358995)) (node (lf 123708011454609) (lf 1564735) (lf 1044961022799544484) (lf 3211591)))) (node (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 12953567392) (lf 9076843046387410583718)) (node (node (lf 10805715081) (lf 100067638165556) (lf 10805715081) (lf 10805715081)) (lf 89464347826477860678565896) (lf 6241755149) (lf 16040911023)) (node (lf 47832447000599) (lf 12819226795) (lf 9076798001593970114710) (lf 16980599019)) (node (lf 990879889489084564) (lf 93696104730988573316399126) (lf 12913153249393756520478) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (lf 99517145063557) (lf 125907840344261) (lf 15638241449)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 58827831877675) (lf 123709085556937) (lf 958547)) (node (lf 963870386419859607) (lf 11879686313) (lf 14967087323) (lf 1024097)) (node (lf 14966595743) (lf 31339638497305) (lf 123709957996704) (lf 3326251))) (node (node (node (lf 900812294115631236) (lf 3539303) (lf 900812294115631236) (lf 900812294115631236)) (lf 56628003282983) (lf 127008023060679) (lf 1941613)) (node (lf 29139004465157) (lf 26941055131685) (lf 14698586323) (lf 2023603)) (node (lf 84122707067016) (lf 3959840803) (lf 68725718556749) (lf 3514795)) (node (lf 123705863954589) (lf 33539064504349) (lf 59930162520101) (lf 3506487))) (node (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (lf 819750800968704162) (lf 128106595131529) (lf 15906676941)) (node (lf 99516339626117) (lf 792728653582860428) (lf 120960574963908) (lf 974935)) (node (lf 120409073868947) (lf 93091568025196665124454420) (lf 139103053717709) (lf 3277079)) (node (lf 87650737709102135901454371) (lf 4228341791) (lf 57731273482311) (lf 3408201)))) (node (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 1613893) (lf 57731273498697)) (node (node (lf 14027071633) (lf 1490998) (lf 14027071633) (lf 14027071633)) (lf 128104447402121) (lf 14832771277) (lf 16040960177)) (node (lf 10256777044239291965458) (lf 16040583343) (lf 53332287348809) (lf 16846119099)) (node (lf 1302559) (lf 1107989974220161190) (lf 123160269373598) (lf 3391779))) (node (node (node (lf 9740205152083120300036) (lf 3342691) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125906229502117) (lf 125907571875973) (lf 1925227)) (node (lf 15944596496403) (lf 96218878664867) (lf 123709085524113) (lf 974931)) (node (lf 84628054144109948558278664) (lf 106114751733905) (lf 14967070931) (lf 3195139)) (node (lf 12819095703) (lf 94905178115550791936065562) (lf 6778806307) (lf 3522861))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 10846928735012546469922) (lf 1646665) (lf 68726792429645)) (node (lf 86321931657363) (lf 59927477723173) (lf 14698569875) (lf 1859795)) (node (lf 17044376608787) (lf 12148170915) (lf 123709890978005) (lf 3227913)) (node (lf 106113677893785) (lf 68723570860061) (lf 107598382910851810972958756) (lf 3440955))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 57727112241189) (lf 1044945627757707400) (lf 15906480301)) (node (lf 6641530511650192507012) (lf 3288719399) (lf 120960574849172) (lf 7986667575)) (node (lf 18143888236565) (lf 12148162708) (lf 9298167940976811344076) (lf 3424537)) (node (lf 11476983971) (lf 106115691405487) (lf 108203214782563847118569510) (lf 3162443))))) (node (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 29139809902627) (lf 105015911309471) (lf 127008828350631)) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (lf 57727112224777) (lf 1925325) (lf 9298226494919463764140)) (node (lf 7822230220957885309060) (lf 4228243495) (lf 103367511405016791359471638) (lf 2056315)) (node (lf 85837127663781805736280084) (lf 34638307581975) (lf 9298167940976408625308) (lf 3244315))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (lf 99517145063587) (lf 55530236715013) (lf 15638257893)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 1044931881915957384) (lf 15906611405) (lf 130857723297968)) (node (lf 118209782161559) (lf 11215908654132681342992) (lf 48933972287513) (lf 139105000063196)) (node (lf 4228112407) (lf 35737953558581) (lf 123710025212113) (lf 3375401))) (node (node (node (lf 110512261111941) (lf 3506533) (lf 110512261111941) (lf 110512261111941)) (lf 8412490009117514285188) (lf 1026932878649892996) (lf 15906726115)) (node (lf 46732801122323) (lf 102816082649251) (lf 5839167571) (lf 811091)) (node (lf 88520954929301) (lf 3691421747) (lf 53332555817045) (lf 3326211)) (node (lf 18143888220177) (lf 1126004372998078634) (lf 15772459235) (lf 3473717))) (node (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (lf 100617059377319) (lf 99135754491495030974873608) (lf 15906726117)) (node (lf 117110136283283) (lf 90673421238057828838834188) (lf 102762974726248130400632852) (lf 8389566549)) (node (lf 87421711769747) (lf 12550824099) (lf 139103053766813) (lf 3260687)) (node (lf 106113677861009) (lf 68723570810925) (lf 130307497435301) (lf 3195205)))) (node (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 1581121) (lf 9076870068535266394310)) (node (node (lf 5436088337) (lf 1277980) (lf 5436088337) (lf 5436088337)) (lf 89464347790445215167578120) (lf 5436448837) (lf 1648378493627318318)) (node (lf 47830433718291) (lf 12819243183) (lf 1108007568553951382) (lf 8389615675)) (node (lf 121506572230797) (lf 93696104730989123407855638) (lf 6510338079) (lf 3375389))) (node (node (node (lf 40133852209157) (lf 3244383) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436579) (lf 11953868503918762827780) (lf 15638257833)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (lf 58827026571307) (lf 53331750395977) (lf 974965)) (node (lf 118209782210711) (lf 11879702697) (lf 6241869851) (lf 16980476124)) (node (lf 10805829787) (lf 31339772715033) (lf 123709958095056) (lf 3506473))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 30239321546787) (lf 179226167279687) (lf 16040943787)) (node (lf 29138736029701) (lf 1053944579064430763) (lf 5839151123) (lf 2056439)) (node (lf 720660063086346376) (lf 3959873587) (lf 68725987057749) (lf 3457285)) (node (lf 87046201075363972919820304) (lf 9224227823600260169882) (lf 15772442787) (lf 3408183))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (lf 127005338427555) (lf 114912455614661) (lf 130307900350637)) (node (lf 99516071190661) (lf 130304007577771) (lf 121510330785989) (lf 7852433461)) (node (lf 120407060603027) (lf 93091568025198314593337380) (lf 139103322218701) (lf 3522835)) (node (lf 8264866511433774596240) (lf 34638576148527) (lf 1062975421309026468) (lf 3227975)))) (node (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 106115624206496) (lf 9076870068535266164902)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (lf 97318121824421) (lf 7315496973) (lf 131407344877742)) (node (lf 47832446984211) (lf 16040452267) (lf 53332287348821) (lf 16980599003)) (node (lf 990879889489084556) (lf 105015642841255) (lf 123710025195735) (lf 3178785))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (lf 125906229469349) (lf 112713432342661) (lf 128108474212521)) (node (node (lf 14161207443) (lf 2064508) (lf 14161207443) (lf 14161207443)) (lf 32438747488291) (lf 14027432137) (lf 958515)) (node (lf 963870386419851410) (lf 106114751766673) (lf 14832853203) (lf 1024065)) (node (lf 10671579287) (lf 35737953443865) (lf 123709823778976) (lf 3375405))) (node (node (node (lf 900812294652502148) (lf 3178857) (lf 900812294652502148) (lf 900812294652502148)) (lf 56628540153895) (lf 14362935495) (lf 68726792478821)) (node (lf 46731190509573) (lf 59926672416811) (lf 14295916691) (lf 2056419)) (node (lf 87971199107208) (lf 3959840787) (lf 68725718556701) (lf 3522821)) (node (lf 106113677910169) (lf 68723570860085) (lf 59930162274341) (lf 3522871))) (node (node (node (lf 148437157003280) (lf 3375485) (lf 148437157003280) (lf 148437157003280)) (lf 1035923583082487970) (lf 1044949476249747652) (lf 15906676909)) (node (lf 117108525670533) (lf 1062946280693907620) (lf 120960574963860) (lf 974903)) (node (lf 981871590655615122) (lf 93091568025198314593222676) (lf 121510330736797) (lf 3326231)) (node (lf 11208532131) (lf 4228309039) (lf 108203214782563847118798918) (lf 3457353)))) (node (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 15906513101) (lf 15906709713)) (node (lf 87421443301523) (lf 8781505959783715651750) (lf 53332287348761) (lf 2072701)) (node (lf 2214846491) (lf 1107989974220161174) (lf 122610177982622) (lf 3457315))) (node (node (node (lf 84122371432581) (lf 3375461) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 125908377247941) (lf 7449976939)) (node (lf 29138736029715) (lf 102816082665643) (lf 14027399313) (lf 974899)) (node (lf 84628054252200188107210772) (lf 12953460905) (lf 16846151899) (lf 3227907)) (node (lf 14966579351) (lf 94905178124557991190806554) (lf 7181492323) (lf 3309873))) (node (node (node (lf 24740957888517) (lf 3211631) (lf 24740957888517) (lf 24740957888517)) (lf 10847144912193109418018) (lf 40136939708425) (lf 68726792429613)) (node (lf 99516071190675) (lf 59926403915789) (lf 1744981) (lf 1859763)) (node (lf 32437673631771) (lf 12148170899) (lf 139103322218715) (lf 3178765)) (node (lf 123705863938201) (lf 35738221977645) (lf 107598678058756990325784612) (lf 3473723))) (node (node (node (lf 11678236816) (lf 3473789) (lf 11678236816) (lf 11678236816)) (lf 57727649128487) (lf 1044949476249747592) (lf 139104127590605)) (node (lf 7822122132367603810436) (lf 4228259887) (lf 1761367) (lf 16577781975)) (node (lf 15944730714125) (lf 99517749035156) (lf 8265136760400524181660) (lf 3490073)) (node (lf 12013854883) (lf 106115691405471) (lf 108203214782563297027211302) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294e35f86bd147d29462e285c70d2d293e38186e2949b193c1664a4b868201341534a4986920f5c1ba47e990de1fa2523c1150281291602782a6948704340a0475d90de1d724e6c6d90e561ca429b89cc94830ccc209414d812a00540a68052947f0dc447984e6900f201c2414a3d86e223dc09d48f586b60e023e1c6e90a4a034c2a7814511ea1f0a51dc5b90c3e276450285da9473051447b8370946f0d241e8837093db1bbc4f64a35868e0e42519c6d309e925361d0839f06322532518c6e1070128be1bf8a2d8dc213e2515c6e50d8a1b2439288450bb528a6373854f09cd289e36184e6944b0d1c4e74a23822204344664a218432280e1a3837291b70f5c46d48158846280a3e1c7c3102a0dcc4a3c6cb09cd1eb64a387ac933f1b9c392899f09cd098e1318916943f045437e838e93e311342fd487f866e0ca403f484590fe21123c0c52913e11df6438877c8eb31d643c047638ec601da50ec8f70289286e24d86ac943303cc1be4a1787da10620bcc1bb02f11d463a887ac942b09ac1ce48d38db61b3c00380ad11a60e8418c839e9427127c24e872e8f5721c43d54a11846e0dea507c4a50bdd283631385ea941703344f84a09825a0e82400c8010905281e47a8814940b21043d44a038b721762500c6d90d9e168e0938510836f168c09f40b5816a06da4ffc0d913fb15444fb49fb8bbe1b1c27449f78a4627da4fcc423127527de21184e493eb049c1cf49f1839227c24f9c52713e300e40a249ef83ba066a4f6c0d309d127ae19f86ac8297052c14f49e98c721ab2416c2630739200e416874389061d0c40149e784a60fbc1c641b7836e05e23bfc8370efd1f1621e85ec8e9b1f143e3874d0ea221f442289e58e4a1b042ed49e387a60d2447749b18b8a18ac4d849e1937608e415285eb0bda128c00c844493bf049c1d049dd8b8a1bfc22a86290c29276e37d82570719276630f82570519275e1e383c50e3a06dc0bb49d584ae188414849d393021ca42508982937f158c4df49d18dde034c1bb481f910a207a125c36107f60f22122c245000a092a4e7c6e907ce0dba4e6c4a70c96122a4e5c0af139314ec0bb49c784720a924e2c1b51387026c03f49c1887e13d24dfc4d509f526f62e284390c5217b24ddc239088617b24dcc6690d4926de34885cb0c1d26d62cb84d90a1526ce091807e936308a42f54883910622143e049af91aa21da4d6c32f00fd26ae33385c70bd126a607884f88ffb0d0c198807e8e771cec3fe8482934f21d439e49818e5e1cac33486791301269638883b89347232c1b749a191320864459499f90fa205e4388816933b1bdc1f9838e933703cc1c044078f2201fc0b4840707911e4615f879093330cfc1544997887217a24cac4550a29264e2e485ea93231ffc2414791880a0f1a3aac7550f21263e16183cc931b134c27b495787fa255a4c5c1af07920f344b6c1b312d92626481837c85770b8417486410575261e21c84fc930b12d42db49838e2a260638b848a92ff0a9c0fb82a892fb0fec1cf497b84ce01fa4bcc8f309d125de39b88b692eb1ce44574973865e0a9a4b8c8f306e925be44c86ef115525b618a807e92d717142f4496984560e024b3c22b06f5259625184a10e4d1fc63ba88610fe1258e22a86ff0a21258636885ea92bf0e7c36783c890ff219443f495d883606cc209495b86e6256646585de92af0ffc03f4955908a219440c494b84ce252c20089538daa0e8a4a8c26306c60e6a4a7c30f129b06cc03f494b88020e6a4a4c32d04ce0a9a4a3c7510f8d1e4e3ac8792928b21fc3ddc8650f75250e196807e908321ec420494185520a9c0fb8248927f089c1bd48a387d60f64451493d89aa13da23ec47f08fa126c224492b8dba172449584f89277131c274493987d2155c392493788aa185249ac7710f0b21d43c2493386be037c1be4931866608c414f492f86b60f32496c35b06f524ae0708008908721c44214929867e1a9a493c33f0d55249639784a10bd1248e250872e92430d7c1be491f8dbe17b248ec8d50f4d246e0dd81768f9b1f344428778923301dc241876310ea1ffa48bc39d074206f409949158ada13da489c56b09ed24462698510921f0d7c073837c909f21c442747d78eb21f5a486c8851105242e07d838292130d641cf49078e321b8a482c5c50c561842481c35f06ba0022480c1b7016a04c247fc8890fa321c43e84823911221c441148fd84ae17e23e5c7590f9523ee269850a91f3050447bc7c311eb21ec3bd48f390361f22433c0e109ae13da3adc8670d9900f603b803d0ec221cc3ad48f181f20e023b5c7f30e9301dc3a4876a91df08441b748ed87ce23ae10f836e91d307f413c48e783b607b403f48e58caa1c92471c677047a17aa470c21906dd237e1a4872506e2237645e887c90371d5440d48db86920dc246cc2fb05f207e4168487990f621e246bc6fb0b72085412b85db0bf220fc425c8851095235644287cc91a7002413b80ad074123460018007048d233e0c4818700be05840af88cd800201dc39e88750ec51d06000873f8e821cfa465c7c71193219442248c7868e0dc2462c87b1029230e05d838091830004241873f10de200245fc4890b0922f63a687c4917721ec3e141d583c6075403f44ed8c5e09ac15344e589ca1ad427648b9887213d21d3c3a71131) (q (ReplayFast.packedGroup 6 0x13a2514c52514510fc61f883ef0ea52c7e26e835f0dc514ce0b18532963b21f440b84e49637132c2744b198b762b3a58bc6930d512c560d08140962716ec2ec49e7869e279a580c34f02222c02588c8010b7a1d02587c62d13f71c042e682710c21217611e837a8f7f2104462842d043627ea1dfc3f3077d0c9e3df83268ccb1994241885c8f0b1e140b248038992138a2adc8030ab52c360d283ba95eb16f457a4b0b8b8a18a42f54b09806a05124cac6ff13292bb620d8aed08292c1e1c68a97071d2c162e485ee960700b410d829496030fc41c747278ce61c9a57fc32505292bf601981c702892bee190841695f30d245554af787f20fdc3b14af58412176a579c35906f91246273849109d1162e340872c8a5b132429684e68a6713242a3858b0a651dc626384cb0ee2047253dca7b039d2bc611d838295df1c4419d4ad788462b5c1ba4aed88061ff2575c6f311692ba62dd85da95cf13242a384e68b0f10d42c34ae5886a18a42f44ae38dea22b2570c5df1092211c3e5881b06e61b2c4f64adf82c20ef239dc2e905c6019415a873b0ebd2b7620d8415080621fa56dc10907492b664e888f713e52b5e3e4881b13d916762ce85108fdf1bcc3f7834b089e0dcc2fb8ad58f3e1f1a568c5b90c3e176a505c0cd0aa22b445054ad39092177a568c77b118a27da336c67f0cda122a567c2150bb52b361ac82950526080c126837f074202ec084814095970e741d081bd026702b4099459d825e16742854ac98a4a03342a884e6958f001c00280fe958b10f42f44ac386b20dea560c4230bbd2afe2a3854d100d2af625884af0b1d2aee37d82570c3e2aea0dbc115098e14943e087c9103e1dfc40d81b6957716e42fd41b78fc606dc2734ab98c46108c4fd4ab790d60dca55ac6550e5d163e2c5858f1231073601981cd02892ace15885c103e92ac6265810d0ec12abe192805d05d12ab607a80e300112aae37780d306e12aa61af80e306f92a3e3118a8e954f190c000c001154b1ecc15c4aa391aa276a550c72b0e5e1c5438b868509152a7e1f986f7069e0ebc4ce8a9707191d1606b805f084a00c41098744952f094c54b4a9d822a264254dc03913212a6615688cc952f093c5114a91884a1392526c7d50ff2141a4c8c1410ef223544ce4885849e0814148476b8ed6114a43dc5ed0bd6128c222487585622692439c215052921c637b838c90df0b0c42f848a90db0d1c413837110d722ec3e748698e3a150a432c50d0a1e1bfc22c48618b8e1b8a42dc36906ce0022428c04b097e028241dc1710e3a092a1a5c34b069a1d02408c71d10220f2241cc329066e20de4ab807f02d20f12419c367079920ae37084fa904f0d1c1c74617868e0e32309c6130da2185a408c1750011203e17c88098cd6122a3f1c6fd14991d1e3f187468f6b1f8c3da47a58fc61e923c6c7e30f191dde3f18776890720cc2414077906601da000c83300011e2e419878a8edf21843b745c390de170a268c86f09a12016437885a8f4721bc3d1477390de1dca3f7c86f0fdd1fae43a89908e7b21d439e47e790ea1f9a3abc8730ead1e0e43987828fcb21cc3f540ab8fca02aa008c7e500211ec63f287b08f7b1f943de479590e21e523b2c87b0ec91d1643d87448fb721ec3ed474b906e1d2a3fcc837104d1fde41b87f88ed321943b4474f90ca1d3a3cfc86510a11e7643287f68a67221429941f5910a07d20d6c88503591d8644287608d9b21ac366479b90da1b323cac8690d99170e41c85c28edf20ec2e14533905614ca268c80f09a11db640884d08933202424c4483900a120a0fac79b03e91da63cf81f48ecb1e740fa41ad8f2a06b2055c76f01551d863b680aa80ef1da403b47578ec201da3a9c76500ed00463ab80108e9f1d3c008474b8ea600423a2c74b002100063a280008e8f1d1c00048cf87b2233a4fdc6eb13f5101e1b0840694a71abc5294a0b8a46282a3a6c6e50e99235e30f88d6949b146c548495f86c2257a476c6e511d929263748a48949718e452548db8dd2236a3c8c3610f2126761a7899c92cf0d744b348e9862623a24e5c317149906360c689ca952b16e42fc4a938dfe11543074a91898e045428243cb879601da4d3c11b0ee300044d38770913f045444f473d8e7a0002547c42308d12a3612b82908fc31f943f0494f87761f043ecc8850fb1026e04d894e8eb71b242ed433b910a1d6a195c33b065601fa41ec0010b861d1c3f1883c90bf1c6c1e3473f82ca000439f87868fff120c34787ff10ea217a545c703025e0e7a4a3c94706e12a2625384a905f12a1e0278158950b0d8438d82c5078d2a0e24e84a70d512a0633b85f094ff0d0c26086a894fb07fc37145918b26164448c44e189c2138a53dc0770ec221cc3cb49058dfe24123b3c677046617c2289c07b00f21032286c50d0da6144a1e5c8610ecd0f161e586db078929e61a389da94ef14e429d83c894eb070c20b458582f61612539c7ad0519138636384e10bbd29c626384e694df00642f64a6d898e267a4bdc39f073a048c4bd4a6b84ce0e72534c6ab0d5a129c533c64509152996010810494c714dc29a850a94c3128424e847694bf100c200807e94bb28ac3a6836e94b70d1c4774a59867a250a52bc12702ad22fe24388be94ab131c28345878c6617a22c0c587090a16024e3c047138d) (ReplayFast.packedGroup 6 0x30f20bac71d02e9205630e881497f31bdc5fc45a38e06168a506c5c514192b962e28ae48b0f19d42c3498b80f2262a504c703141130963818c24986f30dc4484bbd8c5a2ef25e0c67317812f5638d8bd48ec71b3c3688315063a194a016c033005a1d8a55bc3470dde034c55b839098a7287c3cdc7d70f35314629a859e989f1eb41b74b9b8b721bac263844d0a32108c2fd8b9b09d1313628c844d098e1bac2dc861d0846177c41f8847103e1fdc40d850708d213a4084802701760552625c7b105192f265e481369893025402a4c478ce21ca2622c1150a3e2dda621c8450e4930f612b8c3c988300dc01888cc987f1bb421382230bbd30f63108b3e8d6b1134290813f0ef21dec40f88bb0a0e1ad41b84bff9156134c4564b438b7218742ed481187fa0f340fc82cc86ef14a428e8523111a22b45a188aa86db0db435b837682eb05d41b48007000612244088bff07992dae135870116d530ee07b800898730fec1b0839c981330341508225001124de1358631181224da4e3c637138d302636f86d104d618c46044b6b8c562daa61bc3b511312a2e52f8a8b00fd2f865f08053054910161b08267080a0e7261ac4f509ee008c05680088f3b1e742714c338af61cba618c6e10a1530be44c83ab113930b606689fc98571734132861084c7001c1314c2990f21c92613c81f0a05309626d812d0a2927c630e85b913e1247e00a8019123e0dfa258c4b108d9308e21084271181308621186eb0bbd307e1d081bd073930760e0851498371ab45fd86aa9833141c366c7f90d99305e2638557019a267a60ac7f9108d2cc6392887d102e210c5984c1387ce087c1ba406780ce064240ac6eb102928c626b8a311823089c11a8008981f13e427b84a1088d30361508017054d098e1b18262905b0d8c4164c0b84d60e82604c39d054e013452f4c0784720aa2602c4a30d5924fe1ae893e980713dc600c0e700112ffe18a82cc97fb0fec2094bf786ca297c5fb807e97f7191434b4bf9869e0fcc1ca4bf782520e7a5fac04f05512fce381858d11592fc6067802f02892fbe2e586910c312fb61b1827107412fae02a815697d3054c00a815697cf180422c4be5803211225f1c557164d2e66293862317312f861508097054928261b28a0897bf08e4114800892a70d6c1e4439b92a60e6a5eec4d30ad62d3a4a7c3490e1e253c4e7467f8cfe122a5edc1af13852f6633c8bd78cd2122a5eac71d09152f4e18a83190401283e2558a0e97a30f641dd4a3f8dde28fa21dc43b145d2f3e27486c70bb12c462dd8b1087470cf41968a5f00fe048c1d14bcd8a8a1cba5a3c701168d2f2e0918156979305640d88154978f1e8c3a9430186020bf42fc4bc581860dc25e1c20f0e812f06313896a977f08642f142d185f60bd433582d0976f07845db4bbd8d22172c5494bbb867e0a825dcc6910b96184208fc11f029d2ede0e9807e976b06540c884a900e52ece2e289dd16662a4a5d8c4a508892ebe0ee841a975b11545a146c18d821c925d5c3350d4d23e628d8115068e034c47c8aaa9753094c12788cc922b15b448a81e509ea16dc07b849b088d2d4619c86770bd217ac356823f0936111259fc6fb022a14842268b3f0a0e1b2c363839116a217ea59fc6fb105220943eb879f07221b242fd4763967e1d8a5d3c53514d12e961c88ba38d96141a104c657041223025d0c0c101a21cf25cfcb3f07212e7636984f897371e7c40c475b8eb60dba5ccc42315c12e5e4bc83768f3b1e742364b81875e2e02429c8530a11175e3cd833b0f96204c43b837509d6175c39245118a22142c0df80ad02612c8e25084488ebf2c8c2f440658eae1d7c0324b95898e140a5c9c4d309e92e4607884f9003205525c7c6c70bc12b660698ad8971b1ab435283110d2d2e2e065878095a308645684b23804a1112470c44d0bed041e1a388e082030404001810692872e2c5918a5f03a6250c2094b8b83c20cf420d4b898e2a1ca23e6c3910f9a05025c3c551170b131c2738503170723144104b8181a606dc5104b7f81a621b25bec5d912ab25542714ae181a62b825bdc33b0f812de61ae822f06f52dde0e4813e96eb19cc3948b7393a61b5c2f448538ff2214a5b8c71516df19a43944b6d845a08fc0044b6586fe28bc1af835d16c92dae2e2861496d31b8427b4b678e2a1b8a5b2c44300112d8e479837096c31af426384cb0bf61cf43f6844e96bf1bac211862313ee25542f14b5b86262d6a5aec6ed04460dca596ca1f165a1f8a5adc1fd059926b61a089ac96b308c44964b57804203fa4bec36112f92b8637583b504322b8436486c712f20dca570c6eb04322b825aac1b102612d4e12b89db0bfa2d463cf87d2969f13d45a6c4f70046111a5a5c6d50dbe183c30c8631169307fc13a4b4794be0e741cf827313652c6632c8b18968b133426788c096871c0c093891096830d8c1b28008967f0d441a9873c954708544ec8a3b0f4e1adc5514b3d887217b436e84f8967723bc10887c70ea2275259cc339082d2cde19c841a966b197c5674b33863609d2503ca0702812cc62ec86c709c52cbe1dd80a707720eec32081650f1a201a596c7f90fa92cae09684db12c524ee28d893a96530d641bf479d8f3a2062593c51b14e12c960af81c5030d2c8e52f84149643205c42185e30bb2080c36383830176))) (q (ReplayFast.packedGroup 6 0xed435f86af05de22bc1e18893081308441b981a1116e1bdc44e86f5115a1bcc45a86bd0de21f2440d84091166127c29389ed083a2f0224fc8b3115a22d44548c9b08aa18a413889b516560024336843d12d5102613d81390de22e6420488a887872a842b7855f09161c5462342ef9156010445282ef11420f0c203c33911250f0e2928321034222dc06986f3116a0ed435e86af04220f4c4f18a530f921f1c2a2854d0aa2151c3bf881b0f7607344f6841d07862f0445943c3885a2ad439d42ef915614940d088b701a61bdc44e8041114a0ed435e86bf0d5e0fec1b082ef150a217c449821106e61f2440d8bcd18e90bbe37b889d008222941fd88ab034222dc1b08719078e034c37988b5076a1bd41b586bd0d7e1bc435783c3111e2b2440e87cb0eb20dcc3c08219134222a464d8b5b05d60bbc58543c387f60d8438c83c7049605a443f8b5b1871068602088a503420f5c1f483e71142223c44983390dee227445883fb150a20ec245806f05e607942b8819b032e02bc0048021002a0bd417d83c3093e028420341a181a61bdc44e86f5115a1bcc45a8041114a0ed413d81390d7a1ae435f86f115561f043e487c70fb21dfc40d8751145222bc3988409115200e45cc852713e605044598a5313da070c0d081090a92155c20e888f0b16181c1dd88a107f60d8459c8417074a2d6c1868343106d181e0538165126a04722c5c6270cce1a445dc85f10d4e093410184b586420a2a23cc6270b6216dc2cd85970972122c33386910ffa1a9a204c4550c5a2ef425d89b51952122c23f84370942261404a805080831cdc0204315886e12d423b4041808222da122cbdd09461cba020cca30e72103c13d86f50dee1bcc1b586f1115e22d4456889d008222ac5ff891309ea07541228365025a28244328911073e09cc303859b120e1022122c02300120d8c2e682710dc60e7460f87150e2e1c64204848b18ba0c5418784a3087e129417c824483ab244c0118b2b08aa10cc00489b509160d8c2e68b6680831bdc44e86f5115a1bcc45a8739115e328c64083e107a20f7c2c5888f1142224c45987190f2220cc5cc81d51152101c5958455097a01a4004819b0082008c23c4c818dea22b437988b50e7222bc1da827b02721af435f86f115561f2440d8ca7083a27b429388a908aa26d45de8bd90c5a12ec245847f0d5a10dc6404ca78dea22b437988b50e7222bc65388b3173222a422a8ca98c5a12ec23b4ca78de632965e088b48b170f441ef88a111261c642c54ca392ea22dc2a283b50ade157c2b585730dea1bcc45a88ad1156122c44780d307c22ef45298c998a4e22a2627c6bf0d5e313c14a459d916a22b444e8bff115622a422a8c9911f6167429f85350dc613d4650c4f7193f008c5a04c9d8cee28323c4c78902c9326e45a88ad1152277445948f791ee0dca2bcc8ab111e15e445b4c998b9a1b7422a896311f6167429a8b80992f108c4f64a1186b228423f9c7470fe5325605f80cf0e8d324e08a8b7e99231134281481190220f221a5c34b06d92f1e5e3825e991f08bc1208c8d89ae00220fac5bd03e9322e0a088f70e2507f60fe827493eb08441b6475d8e0627d201dc03b0eba1d4a47ac23d11e9322612b838a90e30d3c4384b5795862d5c5794c8784320ea41484a79875229e2642c70311f5320e31a82371775296e1d48a5a97ab1f6c3e7498f8432268c568486f834e04fa1c9c81b0f5d0e2e1c986bf07150bce179886f106522c639a88ae907309c41ce480f87522272179c00505860bcc41c898f101d229e47b813e90670bcc1618005131e316417c8839065620cc0b4871917aa0f14453809b032e15c439c88b09903025c0284c7f8e321ca263ec0d3111921be39b88a485e700144c7806f05e621ba5e9c2f905ea195410185da90670d9c16183c7079a06e41798005131e0cac40746838cde1a0a205c347143d0bce1618005131e0d9c03780690916255c2e788330e3606e4203840b17a60c741798652901f0be433e880e8d071a0c2454c7b8e52129c3954c79832a0664048807290e30fcc4384c7786b60df21a5c0d50695263e0b8871d10b6263a63ac0d309cd1efe06887be98e71cf43d0825e98e30ff41e24c6f888620aa636cc6d03721052636c7fd083531ae32f8423166131a619f841a98c30f9c32f821f18c120ce38d883298cf197c632c7090e49318e33385ea97af159c2bd8bd71712122a5ebc4a717ad318638786e9149223743924c5f8e3a05c41e4485f8c96217a5ebc56717ad1dd61e587750239317660f839d04020c542044c5b842e081c3a048738c4621ca56ac61f0b721bec12b871315aa17ea62cc67d1011315e162866b0d22194a62ac55101b2131c28b8a3e989b1c6c32583ce986b05c44344b3b87522cea5bfc3ab16fd2b463768ad0820f0ea408347138dda1c4a558c0c11561244e26989128baf1b9c2eb46b58df21ad25b0c6c716c12c1e1d78b0696631b9c5984b218dd62c8259dc3471675304e37c8c4c926f1c0449b4bcf8dd62f3a5bfc6ef16fd2d4e37d8b52956f0eac55b4b818dba30d256cc6eb170127861da8ad88b3b1c0c2ce486f86ce21ba4e3c9c713c12ece3748c1291f30eac47c41078dda041a59ac629176528863728b348e270ea451045338e2614ca559c35515652ac61a98ab091a7000c4694c3d875e) (q (ReplayFast.packedGroup 6 0x23de5868b2e91cf0dfc11a8c0e83ab24fc1be81d506f50c462e683109163005c012847a8aeb001c2ba4861824e2e44004483b804617b2035c06b03351e0622189a88083010457543a384d60e8a0eac02100110106020888d03aa1bc437b86f5113a22b4093883b03ce297c3c0483b8de20754020888d0dea1bdc44e883b1159217e1a186ac9077049c3c0815714be025c20d483987d2223a419cb411072002211fc443047e17ba009c013029d1e061cf839b168209cc5f4876983ce075c03f46bf89f21aee00c8c0e8d73049c4be46af8c5e2eaa2a3cc591125127e33a8667091511e62bd888e81bb03a406e800887a31a941d8c09f0d4d0c46138861485df2184340403f807e056214fc04b00fd07560ea86f71139075602086f103aa223437986f5116a22b4135812707420e6c5a0804317d2055404d8021053d075645288910f0225dc020888d0dea22b437988b507620e141b586bf0de21abc1778311116626841b787c711920754455847907a222a223cc6bb0d5e1da21e8c455177a26d46548a0112ca122a0eac71f0dea22b437986f108f2188c0ea43118dea22b437988b50de217442e2849f07a211743398bc10c4e283401284450ade12e435685b70b5e1a9418889c487a315ac35c854717250bbe1e882ee8f0325d445247698c462b0239dc0e5187515ee2b3857b09151ce645686f911691cc61358c0d16811cb646585e08d7b1a042f644798ad6134c23c46b98ad6134c3718ca117251a0621f848a8ce3172437146518b0e122a318c343097e29a22cec72b18f6158c245457584e2245a1f0c1a702850f7e0fb82748787149c64b43b384a21da218ac109122106863288200812b29dc24540418dee227437988b50082224413586f5115a04e435e86bf0de2025445b83c3062a22a450481a111660f7c1f080d30a4e325c40e87cb15562ecc1d98893114a0ccc3178c0887c31bc437b889d0de622d4020889104d604e437a88ad07860c5450481a106d622ac5ff83e1114a2454317833f181a03f460743e1812a25da1efc3e307ae229461c88a08787025445888b6848b006422340958dee227437988b50082224413586f5115a04e435e86bf0de21abc04a80d3048a0c544548527141206844598c97103a1f2c1ef88a5187222841f08375043e0f0a1f0c3d307850f7e35e80950de2010444886f3116a1bd445686f7113a091418a88a90a4e04e41358a09034222cc64b881d0f96034c35f86af07662aac51b82ef85de22820d0c62b03410bbe38c83df07c2224c44785730e5a19c4342848b0b2e0bba18ac26b0c622cac22a89b50c2a172c2e6848b062a0022122c09501a61bdc44e86f3116a0104448826b0dea22b409c86bd0d7e1abc4578525141218bc12288a10e72229419f893718120a8445481a11126080c45983d315ad09162ba88ae812b1c7c37b889d0de622d4020889104d61bd445686f111562ffc0ea845d012a15ac27a8579141200241b185cd0dc61c5438b848b087e09122bac6f7113a1bcc45a8041112209ac3788c390ae9025645786f10de61bdc37a871f1156075422e889d116a0104448826b02721ce4452862f067e13b46068053012a106a2bcc4f5004613da2bac739114910262b18575091506862e28bdf138e2f8204cc099013e0a9a020c59d0a8a15e420488b306d6268437a81a109be2ffc37b889d115a1bcc45a8041114a0ed435f86f10d5e1a0430388a900721ae445785690ada1574245888f0d220fa41b78c4f0e9a1f1c19086550cbe1d443548a7f11260a442d3824d0a1e04bc52f807f05820c7a35cc7350af1181e5de862d0c0d1a0630d862311522ef4303c45511f6298429a848a8b3b102445986f103421bcc45a86f5115a1bdc44e84df17fe181c454862306d626842ce4607977a2cac22a88fb09ee13d401184331682002424585cd0b1714fc3714579881222cc1b589a10dea068426f8bff076a1bdc37986bf0de21abc45b81d50c0e15e42b580cb0b1622ba303c6230b3b0ed423c458b91ee1e0223cc6bb0d7e1abc27a847909ed075645b84df17fe227445688b5115216742b581d509e912d62e5871b18ad11e605d841d12b510260d083b50de61ae437886af116a171420488a10b160f5c23c85450c4e181c3e388bd0ea221f439287350caa22bc4cb8a0d0ad215744548203091600e45dc8691049a12d435346078d7e1abc4f1836f1126080c64e4479881222842c583d70dea068426f8bff0dee227445686f3116a010445283b502720dac35f86f10d5e22e445480390c0e22bc5c984f7088602ec23c81c303ca07b451e80fd02120d944738a5f04e60e92303c7350b17102445086f50342137c1da86f70de61afc37886af116e162c2b58579115e032c1ea83710f921dfc3c0859c8b171bcc45a81a117821c9c2a3c43f1305102637988b50b8a1bd40d084df17fe1bdc44e86f106c21b8c38d871d091610fc4e084a70c4e17a2177c4d9186906861da86bd0d7e1abc45580d3034222dc20488af0a4a0bbc449821106e61f2440d8c750a8a2602177c2ef1156068445b86f3116a0dac2a382031342171434085ef16160bec00f8a0f0889151e45581a1116e1024457852501a60ed435e86bf0d5e0dcc3e4881b18ea15145504409834222dc20483c38786224a204c0d3076a1afc357840885df22ac0d088b701a6) (ReplayFast.packedGroup 6 0x306e04b807b097e306a56ac7130f8e23243a8862304321bb42dc8ad513aa117c2ef49598dda25641ba496986ba25a2678c0af079132ce38d8cb299df12fc3554ced8e361b8a675c58d0a1129ce10883470752095c53989ce99d30d2410f83d306dd31160668c4499cf1214244868699cb188c5104bed8c6a2fb25e4cbc902a9338e51489bc99c321142ee4cdf846e18d415441a98352209a1cec35907390f8610c82948347068c1f04cb78cea1ab235ac1150d6930ee1b48c3a914f229c4634b6f8d0232da2cecb6f0b39337632f821f1685332e66588c69787088c5e14cdb8ef6050a29fc53f0b3d336629e859e97c703343738be293d312fc4f44bab8312125c392454d8a9a2eaa44dc3470692226a66bc58916592e8e37e8ba296f71c3c5bd47ad8f5a0a2a66ac5e1085a1cfa669c349147d299e63d8a670e51334626484e6840b08141288ab290df068c4374ccf98ea2e0c5604ccd81a62aac28d8ccb822a229a625c61f0f42085462588488d071a0c449491b8a82246a538c0f514e1324e07a8c92875b0eb444e48758b121f8a1aac35510e933263398728998f09841004cbf8e3632fa104c8031622177c10485d898631294618475f8ebe17aa5bdc34916f6236a401c549100533161c6838f04b6096451149758d92178239bc73712e9181e30388b499870d6c4878c5b06f517c64c98a290be2002227ac4f5086710cc2454cc1810e062259ec017002a2cf20eac35903a932fe32583cc997b032c50eca1d06d932ee1ad88f0980303ec6004cb98cc6196c403480b846a03ec1bf41d5921e07523abc757101612ca65bc6750bd132d638e86e299671c743404ba3822a235440f8ba29963032c4364ca9995213da657c31309f92e8e5d18a1e995b15e46014ca98af203940044c638b8e318a429c0e110a5219e6548867001132ae136839a9953110c07884fc994f17143138a0d0bd20c44651c0250011328636c871b0e3a1a0427a4037806200da64ec10710d629e201fc0f1007d1e6e2dc879b13b5128e25184f4992f03bc649c24106fd253605c86d31299324632e85d89817069405387748e031c046054c53870220ee41d887a96cf05d4514429791222d9c446422185360a5a064c0c90441255630e89548e7b010439e4a958df62a524bbc51712ed256e28b895a8aeb1c042ba46b98e061ae22ebc0410bad2e4637e8c52852f09ac14b4221884e08824aac6eb12a9181e37f860692f31bac5c840838dd625e2006c08300191cf628b873c8a3b1be428e4915837a2452419c701106521862698860931f1bb44c7494f87b6253a436c04110d9031e1a680c684371bac10d4a958c3e2a524bbc6ef12ed256e37a895a87471c041d1457586c615d2627c6fd19252e6e37c8b9a956f010455b4b7f80822dfa560c6f9189d209e02088268c2f010430b4a898e062a22188c70106210c4e2528ac083fb0c4c0fe4c8f8d8e13aa640c7011169277e38189de93db19ec63f47978a321bac46388f313d91e0e0b287830f2d2aae1a38aaa98eb14644f64b8982e2064a566c5910a091eae3bd81408efb1df43d58acc852700e414945f98d8e17e214bc267052e2b4a4b2c96508912b4e35586ad0cd21a5a110c05f044200bc0088ad28e6f1cdc45b89810ade157c2458bd917110496092815698bb01240ac4c5b847608ac0044c59920e0df262bc6211121313e263851919212e6e30e8b9a987702bc1e74c119822224261ac5b90c3e2b3a50ac7011429264e11789929863007c2224aad955a223a541c8931506223a270c6eb09c12fb633b86ac9513136c096850e95070bcc5564a2785560b8a032ca8909522a0c18b88d8801b003403246b18d62289a270c62309c12f7618b8696860f0c1c2fc4bc58e321caa5e0c24d004e0a8a5dfc4cb067506662508198926b1c9c49a8bc0975710a427247df8f761f7a586c34d16192b5e36c871d0e362b5a5cbc0ef04820e0a5b1c439137a323c27c40c78dde031c5b185e2806f00dc5d440df86be037c1bf476d8e8e1db2473c37f046e239a5a6cb4d17252e560aa810917f12e464218817171e138a5b3cb1b113125e606d842d12f22d9a5c3c0db085a2d9c47984e4961b031c5864b6781b62d7258dc93f120e1ace1c1837d06be30422f1c6ef018e2c6a2eec5dd0d66178a599c6ed177d05de1e3817707992cbe2b1868096571ba445b45f1887a17c20bbc1b902ed2bc60778af0961b132c51f4a9584ae2a52529c25710e1086e10d8a529353115437f86290b8a29fc4d44b0b8daa30c2575c0d9118d2b5e34084fa9583007c22347f38fe6114255ac621115126160b8898494ff185430781f7166529c611d838094a710b42ef4a3784a61ffa4dac9b5115528a6120822f0011283e607802509f128063fa846893f3087c1b649f78a2e22aa4f8c61d115127b637589f890a703c4004451d93e21474226885286970d2c1a68bc48f4316e430f8a208e7b1bbc06c8b8684bb1cf43d0825c938f1cd445b49c589be25ba4aac5b9084625542ef49b58dd622ca4a3c6ef117623144a349a98ce618cc2f549858ace06524bbc55101b229c21a5cc5b0695256e2c68b9486970d2c1b74935894224d249bc70117d913862118841118a13844fb4935978219cc22280251419245603c81b3029e244e00b8054920f037c077800891f71bbc10c8423172d)))) (q (q (ReplayFast.packedGroup 6 0x34f24f2c62115191bf637289e48d6f1bf435b4b6f890a2dba5bdc04116f52e2e1da8b8a99d31bd46754ccd87563332522c6391489257e0d9895e95571ba468348af8dda33a2205c3ab08151d9e1d58aaa8b4318d43b341ef8b4207ba2c1c5a10b0515fe2d0857e8afb16842be44c38b42130a2c0c5a10b0116d62da88ae8b6716cc45745b18b6222ba2d7c5af115d16de2db88ae83d307a445741ed83da22ba0ecc1d9115d076e0ed88ae8b2f165c45745618ac222ba2afc55f115d15762ae88ae83d707ac45745ad8b5a22ba260c4c1115d16ae2d588ae897b12f445744bb897622ba2d4c5a9115d169e2d388ae8b37166c45745998b3222ba25cc4b9115d15a62b488ae8ae315c4457456f8ade22ba2b6c56d115d077e0ef88ae83c7078c45745738ae622ba2b5c56b115d07960f288ae9a9f01f403c883693731a444dc4d4d867e105a6a5c6ff08aa1852475c3e511d5291619f8a44925718cc49589969a930d141a486e30e3a2282685cd0b0cc9351e23784f8925710e449549f98f822354438414b8ed2099c0a5894a89db27e4276495f836206bc4af4d458c722fd20c2c059030930e66408c389a8721e446283eb0aae1ac25ddc22704ca18bc5dd4d418c6e1f12548c34f152131760f38c5c861b0c341ef4cdd8dd2337269fc26b067e292c52f8a1485970b2c03f4d3d81b2155c51f4d3b8b92002269cc5c50dc524e637489389a6f048c5f54d35875e294a671c90b114131ae2ab8c6a96c7338c0738b6296232c44699c1d70ff92d5e5618af3004234cc468824716ae051c49b4d338c4e2dd264bc67314192f6e1ac8c9684971c645fe83fb049610541968bda95330d5454c4d318da61b843b481e7080225ea697c1450282071c51143638b9a32041b186e29a5b0d241ea836e9a57115c30a4d2992ae0f22588caed082610043b449f9942a012452f49d987ca27e22f1c3d506e9036e2f180db1621270e01080fc85ff105418681b1138500ee12b83a9068e01041c88a79034e276464382ff011600ea663cd0919f6075c43f42c786ce0b1c66342f3800e0b0c17981768947129c25143a599020e92693c4d30dfe1b8a692c30d04e92a661ec8a9897d32d040938be893eb0f944fa4d2384ca184a5bbc0cb16ed3486013813a9a3f032c68ec3e9118d34462c487329837155c37380d907d21b141ba87c9117a206c43e86b18d621c92362c6c50d96267a2f9c5f31a2127a62f989e897bb17cc5ee48b58be6306a252c4a51169285650a88b499c7338c45a4905920a22d24dbc9b711692b4e2f98ad2994f329c45a4c2b985622d2380c70111692dae5b588b496c72d8c45a4935926a22d253fca7f116926a64d488b4975b2eb445a4937926e22d21d1c3a3116915d62ba88b48e631cc445a46af8d5e22d239cc5f30e7120ce41988b486230c4445a44b5896a22d24cac99511692fbe5f788b4971b17cc5c64a93952622d24b5c96b11692cd659a88b4977b2ef445a4bb9977222d2506ca0d11692d2e5a588b4968f2d1c45a4ae595ca22d2587cb0f116927ee4fd88b491a717cc46949b1936222d24dec9bd116927764ee88b492c7258c45a426f84de22d2139c273116909a613488b48c17182c45a46018c0222d2132c265116909c613888b488ab115445a46958d2a22d2348c6911169180e30188b48b9b173445a426b84d622d2306c60d11691bfe37f88b48c5f18bc45a462b8c5622d231dc5f30c7518a631488b48c5b18b445a48e98be623a213bc5f304ed09e62f982788c33186445a46138c2622d2308c6111169185630a88b48c1f183c45a46098c1222d2302c6051169172e2e588b48b8b171445a445b8be6116a34bc5f30d2d11662f9845889db13b445a46278c4e22d2382c5f30e09322e1d78c8a9a37199c3524d19867e18d43564cd18a92334268bc3d515d506060c08142951b00e45464b5d819e2d7268ac6e9113105e605781789a2733ec20a833d12ad344618e8696928f0fa42ab894691cb155c4724a57809e049c52b894b0ed1343e044846a9a1b0fec1b083c69a172f0c4004d098836105419b89569a0f0d241eb836e949323cc524490b9a0a07845db89571215341620a841b17f70d0c4ab49e9897e01ec31c86ab17f627a2603c043180d340e1a483bc956323544f387530e8205845584d018222071409f483b87060dec36f883a997f1f3c50f418d86b631dc49683ff031a32fc4084cff838e0622485c33108250c2e11a890a85d70bac18582cc99fb106c20a840314b132f60e48cbc93cb210443c89e4894b18b434886a682f315040bc4449803e12942244aef80820d245774a158c5e1cc450a4c438dca310c3d0459d9302167438a840899f7106c20981e712ad2a6638883bb134a057c0b08a9899f306f45f5cbe917d533de6728c438cbe310a67ac9a511412b561d48ad488eb11d427c4cf3899e13345a28c231921309e376821f07ca25641ba8421084e1f045a28c2699630e441c681a7023531161af80e711cd2d560a380ad16a9246e48d83c4985330a43e74c41985e045465844f58dba173c27a45fd84aa17f2548c70f067523ae37688ea93ab18cc5ba40d181a22a4235bc4c7022a31143bc877b11aa23141c886b715910a4e31082928b8311343108257068e01041b787c10f8e2354425875113b60e442fd89d507f20fdc08b85c11881) (q (ReplayFast.packedGroup 6 0x295460a81238b72187461040498092048c3b4894903ce297c67e81471a6207740f581210296080c1d1827b115a30444478899029225ec4168b41194608e427c822511650526226845d17e61cf44558635141d012667e812108ba052c10183a3002e01240a48a5f168222b4004897b04521b4c4598c0f044b304c45541238e8a05641d187390296008405d8cfd02462964090810908ba1164101838504f622b41bb8c110012113444c81f1044a08a44bf858d19d2224c459861b199e208441285b90a3a1bb445588410f3e03b42ed8c3f0bee223c31f868d184e0d3412e4cfd92961da40ab814b0532012452f839a97372e6c4544c5d809e055a0a5ccfd065a052a5e5c419179629624d9c76918ba26cc0a9485390a622aa276cb41168d0e8e1d184ec83d307a40ec807e9b2307a425e85b49b1f235453c4d738dfe35ca6c6c4bb0b6d362e24284b90b6607042cf4d898976361e45c85b29b0b0c9453d4d8382e60f126c0c5c50c26183c1ef89609aff12ec3524d7d899e045c282432d865a1da26bdc1950036065a678c0b119e1350611c8d408bd717142f54d5d83d610623a2c33f1aba104a09fc13f0e8a0502502c3af042a1e8450289e4987309ac61c4d7989721112482c62b03da22e40ed84bb00fe1a541348613120a115a54bc24f1a5e2a5c05e8143038a2ea24e4c0d7085a323c10d474d8e9a041a1e3c3c7079a0ffc4e44d7790b634a26bac7cf160d35ce2e28610946b010451a4bfd849a2ee25edc4bb03be16da545c3ed14f129ae3818a5f14d62a2a4b9c63909761202298c26912e50a9611b80050086301c5ed82a5065e09e2014c02905290efe1f98711069e00043a083bf134a1e1c29883d502c92e5e5bc8933172e00224afcaed17fa257c3fe4d6f92ae0f1a094c40302520e6a6b4c5eb0d4e0c6c528411f80aa047a4f4c1db0b3616d21a0c34113d1262e0408cc485d70d6c209841514b2262c0d7871b078a24b449f82ea9abb297c0f68cfc9ab71f6467b4d5382c2058c4604d3d88ae183a4b6c23104d618bc19a82a081230bec17b809112d9298e37f845514c50cae19586a89a6f076c0f6807e9a37165c2d747278b461c9a664c5a31991333612b803913ca0a4c442821306460c945114ccb82120e1c688850e98fb079420b48cb9196337248ec257069e0ebc4f2891d0719237e38788de986707942b085b297d318e46a94be7809a0a8a5c5c9ad0d552b9637483e9199527be684841303da255a49ac5a312690a7e14f89dd824e277422a850d04e635724efc5c50872227c2c389ab0915269e03c8d368ebb049c0f5815717d2012c52f875c8d7703cc0a9443581e6283c0ac86bb145d0a7e31684bb177a1bfc22a8d6313ba2cd423f843504de122c14f8a6303b235a2491c4bb117123e625d862d08aa22e46b185b708fe29845f248b983da076c69e46bd98c61af244fc4d50aba22e2285c4d30dfe1154285862d1ab5226e1ac8c810dc51fa63488d1a885f07b41a1841687df10bc3f48800836f0104377834906e21f0446a8b01036e287c66688f907de1d160448a7a8cff131c28c84e68b4701ac2c8c737114901ae4c185910cfe248c44f82030e321b5c6aa889b00d630cc45088ab111a223c1ea81c913c2161c454451798fa22aa035c89b00d6164433f874512de227c10187150e32145c40788a1113a294c3e788bb1406278c69680bb1126223c037857b13dd145e44d89231aaa01ac379859104f6227c33f86cf0db6168c0848127115622b426385170b1a141441088c512ee35c244dc7451131168e1d0839f080209da035c7451132248c4c18ae51aaa226c2c8867f0e8a25bc44f82030e321b6436d86d7114222ac45483490a4601ac619888f07aa15441ba87c90efe206c5c5897709ca2234456841d13be168c5f385e880d71c5436d80bb01a60364446888f168e07742bd806a9137260c3a2889912462b942c8867f0e8a25bc44f82030e321c1c407889b1aaa2284455889d115235c41f9852307aa34b406c855118aa1f043e4886d161a23543ec877f103621c41dd8b8b09ca093c0af8425134d09de0fb82769adb166c2d94b73897216da003c003000e090a2c8c591130524965b5826b1412115a2c8c8910c6a248c36b89248923131c248859091a707b452f47459ade35b45b9889f047a08bc11b8923040628a4448889312662234469889d075e1d144f286268e8b24cc44683af0e3222841f9834f0dee260c38386d90db61e9c46a87d9071e04243a280b902b62f446b8cc33111d1d163d7877f0f4e1f643d4852701762ab457e874519ed234e57988d30c4d35be5b98633115135b633f88aa96e72dcc491c7170cd9227e4c186d70e2e19b449185ee911721c41c8889f111535ae0bd80fc8cff1c5420487170e2a19fc3974b1196222bb26b4c5990b65162e29e858a9acf076c03f4d65897a07b42da4d6388aa11da6b0c4bb08ed357e11b80de9abb166c03f829f097a11fa6adc4bb0b2e11545de843308ed356625d80f303d6054c2db81bf0aba1ff45344b4d89a62d326abc6290b8a265a6aac56f0e5d354e25d86ac9aa316bc2db81b503da34f603f87fd0d2a1aaa683c1eb0b6d082637282088b830ea42e04cf38dca33ca67bc3d91531331637d8cc498830dac620479b8df61e6a675c6e519ed332e1d58cca914f0eac4534a8d87d2) (ReplayFast.packedGroup 6 0x54c07980eb120e22ac44789930dce23924b6c87711021f643de8959828e0ba2492c5c5093e265c49249439286254639a894a929b264c499896b194617aa4a5c61b12932dd445b494384ae250c39b88a50c36127c4a4848b097222e44b584a10b6d25262e284870fd212ec3af49438c36095c12689df093e24964b5868112472ee434886ff08ae184a116c22d1125243e1f28c5491ff28a41c1486391c6224a41ac5cd001120b61f68412904b0d241ea8c54846708cc44947a5811e343a0f4c1e90b691e761a783f313491d7654088928e8b2b74449473d8e220fcc52988ff0e651ce637b83f915ee2ea45cf47318c46149c21188c510821efc39842a78072188c29384230f3a11b43fa88c510821efc1534731854e138a380c321052914162908504873725bc44c888f1156228445683d507351a3e377839a8c7f12ec3168d62861f105420d8513037a0c3c03f45e381962762184c4cb09922302183c309060d02de05b889c8baf0f643888bd106aa354a296c4bb1af10ec61d884c282ab054c624815486ef17341388c81161e0dda294c36b186e223228ec36b09a330bc446449d8132227223ec21f0bb9119657388c0807b00f41fb8cc482ef1c6437084d909b627340bb432d865a344a202c4d709a604da1e8c6c719e50e862b58399924636321a0c5c50c4e17b217fc90110c90a9e36384cb1922082214dc353177d0a662d18d3884c710541318412813f07ac3ae84150836100c52f809f1b2231442db426785fe104a131c1db0ff9092e26085b2846b07942b68d8c844309c42e6862d1a9507562e58cec836b0c8450b41af81520454268414780be0174080c34f15310326448890f127e30446008382813322442c887450192224404c80b70202116c456824d14222b0c4598299053608d40ea8af3115602ec23e8b9a820303241ac88910132099c2c88263016e29ac39a88b715860a6c0a3841a819322441cc80b704c6164404c80c90201051e04e8ad2820322ac2ce810081930324080c147116d03264e284df1132099c44689430202088444981af019204a20d7c0d3049622841108893054e250c44784df04ce03245698419013a01fc0d881b5068222cc3398d6917be0d940d7434187aa0d242dc821f02920e6c3e088ad15de1c0c262850e854f0d2430d86390c6a22a445985b908461242064c24b1142250c44783d507da297c04083411152032445986350e4e19cc56983d1093a29443af4221948219ec56e8a5f012202741104129880a359c20c4099912202dc1318591025222641d088ab0732145c209888d054e0fec450834914be026452588b3128622a42dc861d0846223c24883d51126256456e867b04060242153c89907f622841a48a5f116e0f5c28e88a90a4e0a9c45985b90c3a108c4ac820308ca0a8228eca4b14bd1196232854f0e8912461e9821f12b111961eb870f1152186c45985b918c2108c2eb8b3112b2132426586570cba342a1d0c3a1074510160f684188747167445b40998c6a19cc04c86ac8193032c1a485b90dda087c30e83750192356c3e043a19122051c2c842a78e6a18d426082398d561ab432285f2828f1cd43a24129912204a40ea88aa825322442c88ac3182228244568129046e22cc05b8399111a051c554888f019a2bcc056894b00fe1d145f98ccf149622a20a3c399111a22442c88ac318222824456851b046e22cc10180b70de60d641ce83a10212051c11c88a884d716242da41a18b9e068437142639122092619f8590827b1f243e3881b11922f3a05bcc81112209ac1cc862f027a25b419a889900821cdc4528c391a7e302439882a1142a22844548a09124a0e841f688ad1596115c45980b70c261c4434487450b1a1ccc50788871156145c4628c74827b22443178c8104d604f41ac8701183e26b41508c11033f02b4579413d91262244317826b0732223444c8041027a1cdc4528c391a7e0cfc45088a9054e0a846068a150692009c02983ed0102067c1e9820309a628243a28bdf001214a4459831113f61bb4225868904920dd405d8a0e84931c443e087c90fb224343fb89a50e660ab415a858f157a1084232419f9902098c22b8b6b049104f644c80410c5e3204135888d115625bc28b8737114a30e469f833f114222a439882a70542303450a83d30692149c1d080270406014c1f6810906ea02043e087c90e221f64486877f10360eec1dc813d033e0ab415a8749106a218c3478733092214b42d28594873725dc06c897087330894448437788ae186213bc39b073e09dc64041af80f206bc4a6434d8f4a201a12ec16302be2462112c737009222920a5c4c1014103760f58158809308940a58049115209741a680dc8473297c1cc8a4a844b09ec0a58225182222645ef88b30dda0e8c2dc80491152295c4568203111e08e445083771156131c06c814915de1f021bbc14b009222a426f825d10a60d360fb8a4484bb012445489b304ce291211cc225029608e4651800904ba00844d98b9d080909760a5822507f6223c13d8c11009222a40278a6504ba252c3b4814e84bb01244548a57115a22ac263827b02960894608889907461ce4084825d13ee16344bb8b830a09097602781eb179508e61b083fb029608940fc89d712a1089602488a90242252c3b48c5c82930d242f140498092049c67e4147889a))) (q (ReplayFast.packedGroup 6 0x287c28d8a4c8c0f070420645a591420d3c19c800515e222342d288ad08aa184c1c0869500360b422d2ca1f0faa1dfc005800514e20e0444780bb180234bc28d88aa8733224c39b88a5198e22341cc873513da22da1ccc4b5067212ec45c86ad0cf619f445b848b0172223c1cc88ab0aba36321ccc8b30dca137c47c8557019a16944564083802222cc31188a90c36095c041839904fd163e25d8d068b031b7c2e68c5887331cdc452873507310efe384834f07e60f6c4ce8bd5077509fe4c088b68107020c44c80111166188c454827f04fa0a0412b83bf111e16045eb88b68b0316041f9858f1141160645985450b1e22841ed8581128a147a2c7c737121622922c0c8b30cbe1c2439b88a5069e0f6c28f82e910ee016446a87d9133a0eec0ad873503ca08d447c8191115a03ac08a888c878f1a4424543bf8a8a0044459827f04fa0efc45083f307b20f1c45b865f12da147a1e3c3bf11421c441f980111166188c45486f70c36095c126859d11560f1c39486d70d9e260c6a586150c223554456844b0d1216344ad855f90461cca1e3c011116616744da83bf11420f6438883f3069e151431188a90dee09fc13e828104ae094c32a8bd90a56157c29b8535078e0ad42c08aaf05d2018c0a387ff0b1e1f6c44387328b0322ac388834f0dee1edc3dc88d5133a04244ca88ad098e27dc19d85d312f10f1e4d287df05c50efe041889905a61cdc452835b077e0fac45b871918fe2f640c68a76877f020c44c835b0e6e22940bd854505a60044459827f04fa0efc41488210f7a21e428f88b70e3231fc32a8bd905c605d415583c68a3f1b9463343bf810622641ad8737114a151416980111166188c454828304fe09f4140861b04ae094c12683bf115628642ce8607111a22dc45686e50e12197c39288810eb21ef455782e905c6017c1558a970a3e15742b4863109161c6c6b743bf91320d6c39b88a502f6137c1df88ad0b0212ec45c8d048b4b045428d8a07164d160626f8737114a16342c0895b0fc6112c4468c7f0c261a7467d43bf9a96115447c86d70b9a184c2c089cb14ce05d41e3408385a60044459862311521cdc45282810c36095c1268347077e22dc04188ad1a9611545de86d70dbe173430986891396170c45588f9130215142bd888f11d60f9406c87c10f921f6448687550b4a22841e6853b14cd169637b83f30e22051c39985a50311170e2e686dd12c6181c5c0408384ae186c14080111166188c45483bf116e020c24bc59d1155020e39b88a5002222cc12b861b0502188c45483bf116e0d1c141824f09be131c24b85c3010614b4487888f03ba163433288290f9622bc38988a101761c644c2878b97b21ca2332c6f712b635f43f945c393ee14b625d81eb137216dc280c55f0ade122a24bc4df111a145c08a851b19150efe45986ed068e1cdc45287090cbe23b41f38735117a12ec43e88b90e4a15142db40b98e3a07942b08171032e35ec0348d768023252c4a182570e6e229413f827d0502093c129824d04f6254400888a101720aee449833913dd02e6450871d0e121cdc452861b057602e424a88ab0dce0efc2a285610a76223c1f5872511021f2c3de8a2505c62264155892e877f22ac24b83bf125a22621dfc347139e0efc45e81e510fa24e4447449781720b4c24b8b671132090c1df81f9117234dc34d86a307fa0c7a1dfc347139e0f9c3e388bd0f7621f4174893900b20efa24bc0031452008400e8899068e273c45e887d1272223c0f28b88892b171444f855d09aa125422185ed004213ea24ac55d0e3a216c69384570c261a5434d81739a6e16da05cc2d30e3a171405c88991a2a0d1c4e783e70f8e22f43dd887d05c61c94155854512d617ac012885b092612ec260852d12ae349c1e7845702e6184c34a807e892722e435685b30b321ff21dfc88f02e2065a15dc2d311421c2429585d10dee186c32a8cb90cb6198c3da8801100a170c312845d0172226468a8347139e0f9c3e087c706761eec15d871d090a171439b88a512d617ac3af802510b6349c456890b168a017c44740b996ce17aa008c95112961c244a1852b04ae1714141827f04fa0a0430d824f069e0fcc1df8877110223543ec87cb0f7a267455581091132238c44983db0776056c053897b05d2195465c896b0bd61d1c20e8a2900220d7c26e80bb01710efe1f9834f0e6e22944a8894b0e12250c29582570b8a174437b828304fe09f4140861b049e094c4d688d50fb224344ce84951126238c33b83391132345435383d715561a244d283bb0f8e1ccc05381a50a021c94320866505720efc24984970f661d3c3c580d502c9140648687090e6e2294449867706721a9c34487330b121a5469b85450b61125646a899d0fb20fcc1a787090a56174439b88a50dee0f6c47289a50776226468a82b5034a2aac3e387bb0a02198c17484950e49140648688010ffe1d0c2e1873310622bbc2808594935b0fcc1a7895112961c244a1852b090a095c2e285d10e6e229413f827d0502186c3db87c115562264471889307b623944ce87cf0fb626941dd82b502b625ec17486550cc6264c2f588011452201426e862508ba1d7c2ae8cac92f70fcc39b88a5028e25ec4bfc1e5111d25ee1f98059028e223c2b0819691cb042447288ad0dfe13642cb850e91cb042408a888d03d6) (q (ReplayFast.packedGroup 6 0x2a16514837e95031154198869d1526184c2e68274928728bc4a18aec89d31b1c2e984e8934b087c4d249d981b22762538c7cb02911ece24187b294d707ac533c333083529962db8c510b69295e2cf85b481db03b44474a51911e3234654400f801e321a526c5ad0d55290e2b6888e948319a46c64a2f92a2260a50cc8a1043234b24d9cd3710450cde4d9826285872c141618367196635bc19b82f68ce30d743384a1789a6258a50ac3ed025102ce2e285a315862bcc44d80b31451068e1ac8b46818300e41d780c10345260e2e787290e6e1c54452806513051efe10a865f07d61bf2104c841118a1efc060820894170fec4114a078142297a4f7c4b9196d27b63fe8c7c93cb15745a649d787e632724e6c34711391dc6558877093970d0c0f085138a26105a479c0d30aae0fa427288f30ecd27163a48cb89373095453d40db81b62bba396c41b0122104a1e1c65f08461b9c069821f12ea0f0c36586c70e5a2eca4bac21f0cbe207440c87cb119225d45d941b781a60eac0db49b392ae07b468249ad863210623cdcb830fc51d9610a87110c3e16e43758257075e294c1f9834f0f9e1f4c3cd87bf0f3e2d8415887648d83197421485550d821782470c8e117f633ea4d2c65f183526565e2818d18fd2646001805502ad262e03c8cf891c310546998cfa8c431884470498581962b9211cc239025125ee31a8c6292db13cc0118b2289cf132c06284e688770ebc505423b81f608ec21d48eb847608ac646438191d625b41c049798dca177a4b6c23b1919200e21180390a4e1b9c3d487af118a210439887bf0efe200c57a8b130aaa03044604969875e2a724a0c7151281259e1158ca29127234406f406580ca224a05cc0b911250b4e1698b6686570cac449496593de224a11fc23f112525464f6889281230244449494b998e224a4a2caf111250bce1798892800f0b4c003494385a62d5a0c6c2d3031925066238892896b12d444946af8d5e224a498cd09112524be1698ce691a30b4c468490f85a62ed247ac2d318f123b65f6889291d725a444945a18b42224a472ccc31125238e47a889291b32f4c449481185a620420bac2d302e9221e520889291072d44449487f85a62d6a42ecb6d1125208e59c889290132d64449480590ba224a3ffc87f11251fce55088928fbf2a1444947918f22224a3e1c93111251a1e169894080d301a444942c18582224a15ec2bd11250bb6176889286530ca4449407585a601d2162c2c5112519be33788928cfb0b4c34342f185e2224a036c06d11250b0e161889286670ccc449424785a6091a121c2d3048501ce1698072859b0b4c16642cf85a60b3a33dc8d911250be617c889280df01bc44942f785ee224a17dc2fb112519ae33588928bab19f444945cf8cf6224a115c22b112508ee11d8892866b0cd444942318462224a19bc3371125084e462884109ce1b1c567403380662bfa0d1c257007227946668293110a084c644832506461d040d1875281830304521432d87da262c4ab420f963a1c9205ec6ef0e1e155c272881d102e1f2c43e820f029102ae1ab8161017a133c05588290a0d088e06583ab0dd221b2107c20f0baa24e2107c81710fa204c10782230dde0104387834912720cec32b865d06110b26424881d01b22ae2130c5cf04c20b2410042bf857e224a0d5c32d19f506a60d581a885eb0bd4449428d87b61c3c1a7825713b61f3c3e987db10f21d441dc872505b20b5c146415782ae02b40ac47b783d61a1659b8892886f12ec31986ac867322243994327886e259203bc077064d0196342833900ca2a82366c6cd0a051ed652f84128f33165c2d84669897618b445c456f93021404334856f13061ca2248c349092108f611e88928cef090431487c48b871ddc65c45a592ce224a296c6771125129636786d50da2349c45643cb897e012c24041e9897607a20e8c3cb0f3207421cdc3ff1b050e660f584d308690b465d087ec850312ec45c827d8b1e14d42da412b994a1c9c597893481070fcc399401f91061cca008c28304fa0a0430d8257049a1cdc45280111166188c454808311260ce400f8899068e04ac44682d1116e1cd425d81eb0b1e2e9c2da42d186722a8433d852d0b3a129435386ad0af61a5425b84bf0ed2122c03f84170a6e14d41ff81bd132a0e6a095c8990e6e229419c813902560b4445b8aa10cf6104c25286ad036615ec25d809d03dd0b4639b88a5067220b409581c305a222b41a38a1f0f9e22ec555873513de2282168cd4b0b8622ac3e188f882571cdc59b88a4803f00444598737114a020c44983390c4622a414182810c36095c12683850732228400f8933111a0b4445686ff1a96115426d85c30c2622ac47c86890d2a14942d28417081a04ac60e45a58e220fcc39b88a50dee070c5db888f019a26440a281090ef214544868d1085a3228438883f3069e1cdc45286f7143e1f4444482d10c261a2439985890b1a12ec45c85b485a31cdc45283390dee112c33288ab0b3a039c26b88b71a8e13dc39a86ad0ad21574404401f84ae186c1408283002222cc31188a901060e6445083f3069e224c39b88a506721bdc1278253049a316c2d286df0daa0d744818d4b0c2a184457888ad08961a5444682d10cca006c00f8a2f1155169662d88a107e61cdc45285a512ce0022332c4c7022a) (ReplayFast.packedGroup 6 0x15a4245861500fa12f65a48bb886f30e8c39b88a503d602b45d6803f16822d1c03c84bd14c902c60fd873b01620de44e14495875219b21cbc737114a02b430d86d5092a1bfc640889d072e22cc30a83a38e6a0e8a336c9f9020d185633484bb046a0e846c68a650b6a223c45b85450aba15a40dd81c10e121b94534848b0642101c348865f042a0fac3528725189a21dc44088a10fb21ef41f98958872f320421c89bd1aae080c32a861516c6227c3368683072e22da30ac4390e6a329445b44958da202b430d861f1166265c339849f116e08fe39a889e825719bc11f40ad876204ac39b861b04f6229455a80ad092a1cd44b584430bd6171444a86a70c2a101c22b82430dfe07dc308489592d61a543488d370d02157424984c100fe194e2cc85b0892b0ec430d8ab5015a25ac22185eb0e6e229413d822f145232346008495087e157427b46158d4e184c3078c81061910fe4b585eb0b8a1a0449286910d4e10fc30787fd061a115c2cd8a88892b0ec439a812a887f1b3c64081fd0ca507fe1ed88a08297171422b88ad0c1e1b3c640814a815b0ec424f84d50a5a195455a8737114a04ac30d80ad0daa1b3c64084a5113a00440ff82030bce0e5c1178c010c290e5e44e8709113234541f3880f144a22f443e87250a8a28ca0ffc89d093e14b432a870904f610fc0a588991a2a0f9c1088a250f8222f446a887d146a21c430b8725022a22841f687350a8a223424a81eb03fa16c42a083ce829717142f68443113a127c454827b0e6a232c02b888d0a4200e40a588a1118625a20a5c5c50bda110c29686751976125403a81fd073635bc3fe81ed029502b61d8849f09aa14b455a85c50e6e2294095861b03fe115c1cb86e30b1614e444a85ed088602b439a80fd9b0e1a6c65685b10c2209bc69b40ad893e135439a898d10ca16c405681eb03ca03f244ac5e717250e5e1d88ab50b8a04ac30d827b0db60e5c2f681fb112a2c7c514489589aa090c010861589f61cd42ae4397868a0ec409584431682240c42d889d1132345444a88a100220fcc40783e714b621ac1c641ff893e171413d860f0c2a1a7434d81ff14fe23ac1cb841291d7135447541ff8b8a183c34d86950c2a127c26a85ed088607fc5a088ea83ff135413d827503fe23ae371858b0a721cd46c3443f913a203c1d78899133622321d8c8a90c4622ca095c61b156a22dc2b78ca50ce604ac21f869107621fa2465c0f316c9230633a89ef097225ac3fe88b9094235b214fc4bb0cd2115414f847f0b6e01445318630915f12ec3f485c50b0e0a0424545678ace223a413c96711d613e23d9c361196915962b2888e8f2f2c6446046198dbe20d41be802106f500fe078803f02b22d1c00c8a2c8b97166c03f454387ce296a17fc59705fe150a233c56913810f8e15f8d3708290f0e05d80cb1486263215cc3b907760ae40b187b283bf0fa41eb8ce3111d036e10c83ed0b2215bc45b85cb0d221c240ef895711422aac0d287c10556036c46a86530c2e1b3c5fe41df89820d0c35441a587ae2ae455540db8c5a22a430d86910b9608641a3863d00820aac32986cf0e3622841eb8aab0f821f243e388d50fb21fdc3a88617104e279c1dd824d049e06940538619006e112c14a83210d5212b4233842714de0002063c0d9115502f610f88cb144902e626f80bd0f8202e405d851701b2223c0ef8561018e16cc260859101b6228438e806702e234a206dc8af0f6d031e2b08541032902e640987c11152108c2b788b711b631d445088ad018e22341e187370a4e229427280b90aae223a063c4d90b2e15bc45b88db11421b944328127113a0d1c4638bb307c620e405c88a4817b22a4211856f116e2354063888d01b615142b085370a6a223c06c87970b22252c45080bd0a3222b44328109024e267444e479781b21b9432f821f13b225d43e384eb11922e3a06dc0c7111a207c06d88a10b2207ac3cb890b111d1e5e2b788b707d203642d885890b2e22b42638ac10a321e5c47d80b681b716441a4856f116e0f5c063888d0dca036c4578371080e036455ecbaf111d036e063888d03d60dac2e880db134222443c3c33f1579036e45e887d0f8e23243e4881b0ade22dc1eb84230a561b9436085b10b2e22b42638c750a32036a063c7d911aa108c29580410ade22dc1e1873701a62e6429388a5013222741a388f3111e079405c88230ac222841f683d70e1e236c58083bb0c2e0ee406387c702b605940f981970f0e1d0402c8bc3005e1d3a56ec13d0f921f1c40d88c909d21782569c6950d4d2b3e35686a90c761a5244bc0cd0196225a54ec3b5153906c615882b5118104d60d88b55131a04d23a5cc2b1a460b6637f84568057108c38882d90cc2175c12e80d700561d2a565cd370b5a2c5a55ec1eb08352ae63e087d90f392ac619f8be8953b026461746c58b7619642ed425d87722f44156825c86d3034c28d84c70d8a28fa033c36906ce019c0044a6f806e2bfc5d440678e6e2a7407488a5082a019c4ab44418dbe005c53743c18dbe17a4220875e80cf0f04033489580821bdc44a4aa18d2a1b5436f82690c5e184254ec1dd0b2103e607c888e91e323c4447415592ae0f12090c12102a90c9e23b847f064e2f9254cc7fd1ab9271638787dd10fa0ee41dd8725055a058c0af89c4952f02ec07589fd111d))))) (q (q (q (ReplayFast.packedGroup 6 0x206c0e684e9067603d4447855116ee07241ea8b87028a061c59287710506302c15b81f481eb15ec4c040958e320d841fd8bc518f60252035c27b001a22cc39b88a5015a145c294861f0762186c44e80110e261f0446a88710c2e22841f68c7f1502104a012ccf7111d003639b88a50c3600345ba88b7113a1cd41d0400d80d61cdc4528ab5015a186c1c28011001a203c1d78899111a24cc07a400d96ea22dc00681a707d622ac2ab87090dce17140128655093e1c9443b888111aa1f2c4388a5b114222641ad82d318a5009600681990ffa0c845ba88b7034e22ac2ab817b0dce1714454827b141a25ac3af8203083a0094250849b03ca22344a681d71132090c00381670e6a07e445083110b66362c48d41e58072149c066828b072613920ccc5c512d6286c3af400d870a223c0cc800d034f17144414199901e226455480f5945220ea006c88f16ea22dc38485c5001a22640cc88a107e60d3c43883db0f9e1f6c1dd815b0e6a07940d380f501c628a443d41a7832a15c42b0849f0ebd06662e2835b18a6324c51482d301c605b424f896b0ebe2ec40cc400d91562dd445b86e707ce296c0b387c10f8e22f445088d50ea21eec43e8a350c2e069c1f683f7001a153c19b400d84220f9c44787090e4a1cd43318c7d13da0c846a7828b0556003417043118b8a23043af4285869e0fcc38486f700221f5c3f087bd10e20e540a38bd1075e0a141448163014e057c17485c302350a1e438886b1a2d08e64968933145108d62b085710915059e438886b13c501ae39b88a502ce186c0358397115d01ae22e81670ba2189442b87e508a22164035889d0dee004405688ab0e6e229430d888d075e08d4456851b022a29546648829104222dc3ac87d7118a1cd41c8838b17c60d441fc83f7174204fa11ac27b166a26a400288b70e6a0a7a035c2870c36059c11c8c810e6e22942e2845d0ba202b431288590fce01ac3078311194e1a6c00488b10f8901ae2e28587115a08d403585370a7a0e8c33988b70e6a19a425d85b2874725ac23784930e4e271a11ac49f091617ac4b5869106ee328a035cc810b8a1ecc450806b0ade0a0445b82350db6136a11ac8ab111a146c2638c810b8a11742e8827b0dc6226c5a08235113230dc005852d0a2e0f5c66982110aaa10c425e406b9902171403586e3046a19cc4e342878c36059c6408737114a17141b283a3050e17142c3849f091625ac23787e880d701ac4e344db8b8a161c25d87e90916162c29c8d86897b22ac373888d0a2e292449d43a386ca059c6408737114a186c2e28587136e122c143c4dd0b161b8c0358539116e1cd46c442399902171422a8a93062208e40048b4109b63094371858b0c9a194211cc5c51526115421e896b0bda1a6c45840d3868e00441da80d3022a146c55b82870f99059e39b88a5015a186c11c8cc9116e12f439a88ab0a060e8c25d888f02ce19d4296849f0be6158461985990a82336429f8d7b11ea19c455641678be210dc13b800301c61ff42038167121d0e8e4558503097633240bd83a3171a22fc2db43a38976127c2f983a314c917ce2cb85b48a0712ec66488b70e121b9c0e181eb03b634dc0f2888d0ffa223c06684370d56155c32a852d0cce2f742f9831b07d60e74392889d10ee22041d788d50f26294c0c388a102b60f1225ec737114a08e466488b70e1202b445586e70c361b4436a86cf10c60e5c25d83a1113a1c144f487fd086e1aac32a8667093e2f742f985970b6a16bc61981eb0a8a14ec447888d079e0fac1d788a108131c944d78a52874712ec24f85990b690e8657688d304c509de25f885e8473186c4a483a10daa1cdc452861b04f608e439a84bb03d6163c2da8535093e29a44b087fd066227a40e081bf04ee1c121d0c899015a1cdc452861b12921c7c11c87350de612ec0f5858f0b6a162429a849f0c6229a45c686a50ffa0cc445f86890c9e27a40e081bf106e116c450847f008a0e8444e880f0e790e865a0839e84732264056896f11561cdc45286f30c3609ec44685290a2e08e422d88ad098e146c39a83a111420d241eb8af916f62a3451f87c10bea223c2a2881f0a0607942c485b08743146c13d84bb07421ff41a1840703b608441f389d10f92206c5f18b271276223c2a2841d02d211ec6bd8050874312ec21b86ab0caa14b43338697042217cc03e8c1b047f27b44474239913209ec2948709047e228439a84bb13d20de43fe83fd04710de625d89e913da1ff444786ad0aae0fa432a852d0e4a23744fa423f84f614a4446870907ae2be445e887d0e6a12ec4f487fd0d5a195424f87250b2e15142d742358dbe2b145a040ad8c3602b411a861f116610e44d58379047e22dc2048726847f10e4240827b116a2cf4028892b047e127a1bcc2350c3e22cc30d837901590e5e66489c686f310e44d584b7091612ec4e385630e4d08d639b88a5015a0e8c1bc84bb04690de62ae8a40846b0de444680ad07460e5c39b88a50c3609ec25e850b0cd208d41d089df1b1a29a453285b5111e22dc4598545080e100c0df83eb0e121b9432f872511021f2c48485e3913230dc2f144bd815a0e8c1cb8737114a186c44e827b0a1619a44ef8d8d14d222cc2b483310c2a12f42454379815a0e8c1cb8737114a186c13d81eb06f2227425d89df0b1e0a04459850b14ca) (q (ReplayFast.packedGroup 6 0x5c4447418f831e223a0b5c16b111d05a60b4888e8317062c447416f82de223a0b6c16d111d030629380c084bb0f6412e43db87b627122b6c3af100500ee10c803a82030f6408043898712332a153c6eb054d14fe372873084271bac109414787b2051a29ec6eb16f906de39b81b68a631bb43ad450b87d631aa281c6eb139113de37386b089e71bdc44544e9870a3102070c00301c10a1e377828689c71b9c360410f8de61cf2055c10f01550b2610c82c889c30f5c46f44dd8df6247226dc6e71a8512f628d8c168963148c27044959462239a1d5c3ab1a3d07e62a881f888f7142c47c446f8dde345a228c6e91a390b0e37c8620845b08b416144498366262a223c6ed1431088e1f48222887f1bec47e42a58c6a0a92218c62913b9104606c8946875b135c62243a38dde2baa0cec3b5033905de118817680cb121c03242f386ce0bca1cfc5c50ced0e5e31387e8872718bc2984091813602421c0c6e719a1034629380d086af0cd44764351991a300a095c5c702550c461b58a9c861f0eb445241218da6169c5a740e181c20482182c305154d0c362ac8baa825f1c0c097859b0a1d099e0c3818900be354a0a5c359073a099c1cf40fd9122107417080fd000a110c1d88cad116615bc45b85450ada1574447848b0d221a9c32a8547042a0fac2ee88450a3d03f617088910ade22dc48184470b8a0c3460084f3132608bc24f8d510d36052c37f859701f90c36170844712060dfc51485e7087e0bc62ae893c85c312e460242d385520dfc00c890285a316e45a185db0bc222a430d841d1ac10ade6088382851328ac37e8d748507087c1f38a2504fb237428f42358caa197c39488b683f303340e4818883eb12ec0f5827c816307ec26f88530161075e2438b6e824b013c5fa8a5903ae0492045c08b0961079e44f84390c6626ac2458b6f0dba119a0cec0cb13e9066e44c889d185e231a0ccc34f028e33fc67b417786660bd208fc75312321d0415a835715bd03d63fe8343023d031627b8b69070102be62f888e815b169448389451311019e0cd888e804b203c448401396f23162006c737114a009444680670026223c13d800d1166187c05689b511560ec430d80af0aae238445083dd018a115439a866909761a142c782810b6a085432f851f14ca29a4440819d037e0c843c987bd02a60b8c55780bb055a0ac40e888ce818b1cdc452800d11660094446806711322384450861f076202b430d80c5113a0d645a384bf03ce012c1a18851089211ea062c0110026223c05688ab04f600341d88737114a26d4459861f004a223403380af0aae0f741f980c50d0a085432f851f10ee220446a87d90f7a21c40a3828905d10316009827b015a00341d88737114a26d4459861f004a223403380af0e6a19a2057c899111e22ac30d88b7034e15bc4c0889d11c2160437b88a10e220d3c05789f7018a112c0b380f50e521b6c3678a7f06f5059e19880d3082503d63b4841b0d3a184c5a5830d06f5034e34a83190c2503162c684c70aa2256c5c286cd1042031406b88c502cd02be456845514c629842bf40678026223c012888d001a22cc30f80ad136a22ac39b88a50762010406c8b11113a203c00883470e260a1c3e087c9117a228446a881b10fa0e441c6810907da019c39a8977116e22b40bb896280cf19a42b7858f104622dc41c85450a3d004e0338025111a1cdc45281dd001a22cc58889cb113a00443428c6d11420774035889901d60c3c0c88013121d01ae1e9849480cf00944468737114a077400688b30c3e02b41d8861b00ce066425d88f917b60a0453282350c6205a438d8d28804b1cdc452806b01ea009439a833680d709ec30d8737015a00341d888b30c3e01ac01280d3113a0ebc00880af1149073644c835b116e2f1463f8a7717b102be447889d11320d6c09c88ab066e1adc45686ff08aa07d40e6895707fa12fc13a8d4b0dae0dec1be88b10012091c05783cd05e209da0e6c337039a01ec03e833103de10420fac5cd158e29fc1c141cd86b609d46a586d706f60df40108cf10011034e45281cd07410096035827b001a22cc30f80ad0e6e22940698025113a073639a81a7913222dc07a8942804b02b4455800d1166034c0f28525114200441d7834f07e621c43e787d50fb623143bf81a7039a00920f2c5510a9e03d44474025914213942168735116e03d40128982834f033444781998e6a03d607a88b682cf1b1c2de85bb0ba61d1c55f84e281a72284388800d1166187c05689b511561cdc45283b108ba19a447c8ae3115a131c576889d00220d3c1f983af0cca2e4406984510b7a0b42069c51b098e04e44458b910f9e2314274406b827209ec00688b30c3e02b44da88ab0e6e22941d880410a52145c10c806b0cd215bc47c88b7115a131c069851b113a059c4508b7b0ba612f20b3c3fb10460f9c32f89a506da223c3e38c7d13da1eec1908a271a9d01ae13d80ad0272145c39a88b702ce254429480f5111e27d43e4881b015a22ac4bb806a82cf09ec00688b3015a22ac09c85170a4a08642948041136a2284388834906e61f043e4881b09d20cec263806b80d622b207acb7101e901ae05688ab0a4a003445982190272145c13d85290082187c4da8737114a0ec427f8bbd0e6a22dc0358385012a2284388834906e61f043e4877f0eaa) (ReplayFast.packedGroup 6 0x14d40df86bb0b090f4e2e2889a826f1644448856f116e0f4c253854503d60dcc1c283a91132238405688a102961c3c1ba84050a6a127c2c286bb1166224c0df8c43026e11ec1cc437583d6098c20d833106ea1ff2202c38503d6129c2b7842f093e161407985b50d76056435184bb0d7e10642248404885f15bc45b88e111421c3c056814b070a07ac44886550a8a15740fa892f11561b9c392887711aa16d434f869b0d46130420c8beb13221124084807f026e0c645fc82571ae50f4e44683b791220e6e1db83af114a0e8444e4393897618b4240414d8c72320c33e86b3029a1f0a0dcc26307420cdc15388ab094e19542a2856f12fe106c342833f06621ff40dc837507260b2405d88b7115a052c3848a6c87270e0c0c8801d00e50dd60e081e901d624541c143278caa0b3645b88a107ba072a164c8ad0a362232146c8b711420a3444842a780f601e4206842e83ff35bc1e68079098207b429d8a56839722dc456888d0e1212f20a9c6ab02a614d429b81cb097616b4260841912ae0c642068275037a17342878d3c839701944e3415382a609d418c80650d56105c4e385ac82a71aac032835d03ee054c0c6c5ad0835059e45988a911220a9c44641538af623c42be414b83fe22da09ec35d04ee13c41bf40ef91420f4c44c409d86622b4a04ac48900fa0b341cd406580ca1c5c39485cf02ce019438b809d0e5614dc077841b082606cc09e8095031a052c34a8603113610320a5c59d013a059c077813d012a22ac20d84130366019438b872b0ace151422a844b13aa26d4316856f0d5618a4238814b02f6297c18c89330c322f2430880bb064d04f620d8413036618b409e86ab08e20e4c0a5413d8d2a182c525807e812b15bc04e859d00ca1c5c0b3872b0ace03bc22a8489027a2c444468095059104f604e816708aa27542ce856f027a33ec0e540ef80ca1c5c39585370a76159c2e7809d02ce1154244859d13aa18b42b7833f06860cc43fe869d01de054c1ba8c8103950dd60a983750c221b7c6948c1f02790dd613b887f04ea3434164888c82a703fc36f86d506b20d7413a861081ff0dec1be88d1004203fa077c7fd06620cfc03287170e5614dc2b38545013a059c22a844b13aa16744da856f162223843b48415037a054c05d813d115603bc4998009106a0d7437183278de222b42c689f7170904f609e8891101e22620b3c0650e2e167404e89d50c5a1ca40b38327029712fc351814a859330dc09e42778b9a29f20a5c95d00fd04f645588ad1142209444c40658f16027431686db0d9e1c1c38c8715091612dc33c8d7100ca09dc4e982670d4a04f423b406b91662244450889d00d6226209ec6890b3a02742b7844b08aa182c1648a5f029604f2164c8ab115a228444e86f50b1a256c1f9855e8397226445988ab112222344568ad9113904f604e89d50b3a18b42b78b1114be22341d281c9186e225c0848481004e04ec3bd88bb0bc622ca04ec59d0139031e19f8abc813b072c45480c7027a121449a89b50ade22cc44880b7067e0b2413384c3013a106a164c347067e15bc45585230846173c0d382c9157a145a164c5cf043e195456e827f868e280c1ba83d30621069e10f80d913fa0f944b8413d818e072c38b889911220264517872b0e520cfc254841b029a104c0d98393031a1032063c8a903961c5c49a856f0e3e09ec1d880c71156148c13f813d01ae033444c88b3034e22345178423113a238411a8215164222843ee87b907b20fcc557810084ff1c7c2b3827e827b15bc45585510ade22cc5178215046a2d7a063c56f027a10ec06388ab0a4622cc5cc82c9091a2232063c13d018e10ee2b3872e827b19542e7813d017626d445988ab0a2e108c06c81dd1666159c4248b11032a1f2c407817113c6228209ec6550ade22cc45584230a462e6409e843b1119084e517872b0e52151432a821289530cfc5798c7708360df42098aa1036610320e5cb71039512363e5843b8e260dce588889c83970dcc24588ab06d624d44da856f0e3e123433c8a1318f62f346b88c7f0db61c1c45488b31142099c0d38891113a072c21d888c839722cc2b7837d152e204c40e88190fb21e4c46481ca84cf18bc4f541cb817628bc1ec88b306d615bc09c8b11120e0a5c44e81f107622c641a783f304ce072c12e4373915222644558935136a22cc24584230ade19e46b889ff01b2207440c87cb119219440328981080e284c25486ad05f6186c31782030bbe1b241b9894b0a5119462b786791ae227fc40e87cb01b2087c0a489d9062322844708311111918a63168cee8c4b01a40cb46218c5a35fa176c19705da0f1230ac21913462cca2fac2190e9917ae226852108d1096e12d8a7a8ba703b452184fc8b87148452345bd8a8a1efc521458391aa207c5d244a389a6128c5a645818a4e00e458a89f281d3011407481588aff06f443241ef87ee04fa0f1c1e30ac216ca0bdc17b03dd15ee0bd858281ff05ec07f410582f6041203ac17b00e901c60bd8070832306444474197832e223a0c9c193111d06560ca888e83c7078c44745738ae6223a2b8c571111d15862b0888e83a7074c447406980d2223a036c06d111d03a6074888e81ef03dc44741e183c2223a0eec1dd111d0396072888e81c7038c44740eb81d6223a037c06f111d15de2bb888e82e3))) (q (ReplayFast.packedGroup 6 0x3ec04d88ab091a034c373889111660e8444e82570252151c2c28c4b027b25fc57d41298caa151429c853b0ac2254c384814c8173157405c88aa81a701f40218667094e19542b784bb01f618cc45586ab066234dc23885850a6a17cc0f483370599026e25d804301a618cc35587fd01360922069c043091a01441d080d31122187c45940d38a8a1954021848d11220cdc07d89b507da01442b780d30f6e101c11388b70e12223444e88a11a6a0f7461440d3866e010c2468051026e15bc2a280d281f7010c24680510a8a15bc2ae8a4303ce224445b854707d61c2462188b281bf0d6452740d3916e227445986e50519034625d856f03d60dd42da81bf0a6a167c3fe858514d2134c079847501b901f603e8787085d01f602885450ade01f4455855d1486032445b8709093e22cc45485470b720fac675407d80a21bcc02181370caa15142b7813100fa14b406880d3116e127c44688a911221b9c384856100720fac06680df133e1c940e584bd0f9e21343bd87a90d8e132c43e80c10282160457e889d0eea1c0c180877c81a70cfc31a823719be247c22440d180fa199c028861b156a014402184a71122026419f8a4d04c101f6028807d13e222ca03ec13100a204dc32a85450ade22dc44688b311521c242dc8815084614f441f884716621b2c46a881b01a213941d080cd113a15842a38a050296224419682ea80a3129c2b7805100fa1a8406984890b0a089a069c4a70916014445580d300fa189c2b784a70cfa1edc0988545026e18bc30d85350a6e158407d86ff116e04a4225888d112222cc4548515019a14fc01c81090f5504c664c888c825322dc4468891116622a429f84230072280207dc07d0c4e15bc253867d0f6e01444558337064d039e4468891114222a40668a9a81a7014402184a70ade12ec31686ab080e034c23d892f0b0a06e2069c62d0086014445584a70ade199c2e28a93066e22bc24583270ac101f6021807d0d5622e43fe824904c501f6351818c80a3010c028835f01ce01f4246849480fb0664028835f01ce19ac33388d106fd014609481990c9619ac324866700a21b5436986ff01f601f431680d303d610d2069c1ff01a503ee5dd880b001101f602886ff0daa04a40cc866b0cce010c03e861308ae12ec33486ab0b6a1ff46ac81c103763134069c891113a15bc52188a3116e228409b854501a6004443888b30f9e21e428f40d3869e0fcc09b888d116622b42de8cbe80fb04a4021860d00fa349413a86ab01a616b420b407d83ee1b541bd40518252066432386490cce157402184a700fa04c430880fb097619a424685b5027a18c4002827709de0e4c6ac805081f7115c2698277001203ec35f8a0f133204f66928152826301f409481990c96191c33586490cce010c09b86550a8a15bc30d86a10d3e18b4317860108ae0e642698d2713d22274098886506b60d7437b85a90012002c07d84f90d7e0c4c050807f063e0fb445b888d112222cc0a585bd042a0a243d4803280fb04a40cc86470cd6192433389b717de186c350869f0c5a18bc03e827507be04f203ec24d00fa0c646ae81311222290c09b85450ade22740ec86e3068a0d6c27987cf116e22443df88b283b3157403e859f026e16d40e184df0ade22dc446889117fe22cc45481150a4216f401c8cda82530664323864900860d64640889b1a4e13c427784d706ee0dfc0048017003a0e4c06e8457122e26dc13986a10d3e34dc50381288333129c2ae848a829b22841ee840881bf231443c84f6808716440a6889d094e1914245855d1156158429c85350ade037c33e869d0d3204dc2a28199111a101414e804283330cdc45086550ade22dc1f5870f097a0334373872510fa205c440879310ee1f6446a834f0c8a19f42e882a107e621c444889db033209340688c9a829b0e842c840df81be0a942c840df863a098c2c840438552351406f804311960c2a09bc14d026e129c32281d9091614e415042a59a6e1a12150c64509161a6434e856f053a0a8418d82a90d361a5c2c888b91776182430286850cfa0d0458f80190011076621d81d8849307042da414d887605340ecc4d1026e1e1c44e83a7114905362b784a7026e076414e814d049235142c887b70cfa18d44658c071abe0c2a124c56f094e04dc0ec829d029a092419a832f0d4219f41528d5f1a7617b44658445091614d40f4430b9a7621ea14ec2370cfa08c20a6c1d9049210ec09b84a70ade0c3c19f82611a6e16b43558635029a19f418c888684c3123419f856f08321a1433e8635046e320c2248319000a09e20ecc43b026e129c2b7848908ee0c3c19f822703b21612113c97f0835076609b843b08ee0c3c19f84d10cce0764185864b0c8e19ac2538a43075a01d4004835d044e112410082610d3e0a740948d37014216d40e0807e88ef11dc09b4481916e22a445988990a3e211466e41d98c72123418781d90901123631c84bb124d12060278a8712da25ca185c59109021a84244843b026e129c2b7841b12fe07ac2c2830b09a112060028249087604dc2c8833f0d5630342d689ad04f10c3e187888c83b307642d68b8a849304dc12486a30b5a106c2c842498c5e092435544778f0e1642238c5610915112635582a90982014a21dc13704f60262217c1eb094e15bc1ba841b0ffa1a8c0dfc1eb0b6a) (q (ReplayFast.packedGroup 6 0xf9410f86ed00820cec2f0846308c2340450e8141038e060c0d7875305ce0abc40040bf807a1cdc45280bf1121017e459889900d600f4384849d068e018c45580991122197c38f821f0dda010439b88a50b7202fc02f888d05be0b9426880cb0f821f243e3848d1562212c486833b0efe23243448645016e24bc26282d108663634519844b08b625cc0e185ff0712348205fc7350f0d018e32f80d9127223745d9403d807a125c45b405d9166087c3768ad100ba29c4424405d818603541a4871107ca22cc10f8ad1107e21243ec82050f7a0c5c3a08aaf055a33dc1fa8752809f275c459403d916e226403583e51166087c3768737114a15bc03285510b7200f430f804f11420c444ec87c90f8e1d5440d88c912ee30d42818b19115a198402e888d0a4a07e4564806305b61b2c1d9405d82721ae40ee889c809f22cc30f85b901b2087c376814909221f043e38429085a081457785331192132c3cb403d916615bc44c806b0e6e2294032817f1152154406c83e5043e1bb4448849d01320d1c13f868f0f821f2445688d50efe1d54027888d185e149468081f9170e32f402e803c809f18e419f81ab009e291409288a10d0e09340108b9481730fb4154406b81de226403588b3041a09ec39b88a511561cd44bf8a431b1a22a41d88245111a14a401c81b5070a04f405c86c906923394450884907f61ec4154832110e502e637683e70cbe02e401c821f0c2a23bc21384210f821f1c3a888c900660a444398ce516322bd419186c70ab62f1c639852f021602fc3b0413d87ce197c3d0898f10920d243d888a110e60fec09e41b5911a00e413d88990a520f9c32f821f0dda010444e89cd0a8618543e087c7084e23543a8803310e606d4583404b809613b2077c737114a2264106806b01de227439a897f15d903be1f388b30cbe1bb439b88a50752150c1a3873505060a343e0898f12fe15142c7847b103e16c44468875115901ae45b8497116e15bc035889d0e6e229445b820d04f6226445980651622187c44685290a4a2b84214842d063e22cc2dc88990dda228407789e30692263c3e08659040a0c24577406b916e08341c28737114a09ec0328257063e01aa0b4c417079205a43fe420d8e6e2294106897f18d22242106c9c71132127439b88a511220cfc04c88b3043e1bb42b78065157a16742dc888d09a222ac28b820d0a4a1f043e487c7103623242a68ae7061e0c7e38c81a6861f1f6446a8899068e22cc10f86ed00822284077871107e626741dd88f705360d545808cd4860f15942a081948317062c1e240f781ee0022175cbc11469077606c861f0e262b543e087c90f8e235440d87511192140c01d414f86662af205ac7ef100100760ee80eb06fa31dc1c1835d048e005c00e814f00ce064429d80b485bb0fb453a40bd869e0fc466240638aa20334273846480bf22641f2821f0dda16e424e88b70132134444682df0cbe02f42a981c901961f243e388bd0eaa206c464887d03120b742f0872500be018c26f82ea85cb226424e88a9116e026426880bc85bf226424e88b70132134451242dd8a2e22ac292854f09ed083644c849d09a2145c50141a78e5226042b38bd882ff087c3768551034e1b2c187411f8b7230b4211881d10321e4c46481230bb20b7c16e81f88117108c2a885b9102a14f441f8849108e210c36184c909961f643de881b13fa035c18f81b1077a0ee418b817f02be0c1c10682e50116047a18fc063095e126218bc2e702fe0ef2187c52312a906de45088ad1132227445580ef036d0c2e66b88ac86030ccc15442ed898229920bcc0690c4a05e4033426584ca3002107c6e5019a155c2938423041d0bae386870b07dd0aa64bf8416854b169c35442a18ad22dca14ec039075e1ea43d787bf0efe060608a85c30a420602122ca4312fe03b42e985b701ba126c2398244851b22cc45483b108461852144c0ad1119098625d826117d109f61c586c90022288213bc8b30dd60ec44548423191e25e2131c9a707f62a62130c0b70b5d097625d862d0c4202dc6a842498176065211fc16905d907fe38c899483331d144698198812f025c48941e982d208fa0ecc57700de019a0dfcd2902d201fa0ddc74503a607843ff87b4837312ac0384199882610541948d3681ff0d6407f418d85f20bdc00e807082a707ac2da414d948625fc6578066818b03e452180c4826f02dc353410187e60404215825c825322f442185308173087c52e40b78ade22dc05c849f11661b942a381370caa15142c88051115201f444c83e7043e0a0c2408a5d0c4602da05cc1370b220144094807d116602e444c412980a215bc45b81370caa1514296849f0aba1584455812900fa2262094c6e707d6036404d88bd10fa319204dc8c713ea1272028c56f116e04dc32a85450976014444c8d15013614b424f863303ce0f9c29a85390a7607d44558517111a13841b488a1115a17cc6b289e91a6e255c3fe86ab0e120c5c1bc83cf11221b7c6a0885a813715bc45b80511a2a226409b86550a8a026c2ae892f03ea145c20384e101a72594450409b916615bc45b80511a2a226409b84a70caa15142a3848b043e0f9c3228a5d091a224430f847b115a026c44683691156290c13e85e28137151409b856f116e014444c854705060dca028c56f116e04dc253804300a2) (ReplayFast.packedGroup 6 0x151439288450015005e2c8808300be005c03588a9005600f402a88ab015622441d880c1115a034444e81390aea300459488d1194613f2005c8b300d622a401e801d0b22015445580830156224402f8ce50d920ec43728b19002e00ac06088ad01a222741ac8c81027215d46008b2911a2245c139824d048e002c4af88a10cbe1c241f5821501de00e439287bf10ee1ea43ec828f0bae0c8450a40d19166197c38483eb042a03bc29086f500720ebc14e811501be21cc01980d10d8e16ec1918acc81df1b942ac842119c21c9206fc3af00720fac6728ceb10921d640c040d1905220843ac81810df90306035803d003a164402a88ab010602ac44883b11166085402f802b07d622a400b87090cbe1b9426986ff017e15142ae85690b7a33ac3928a2b09161f3c2dd8877110221f43ec87bd10862abc2ee841d0842109c27c8c0106ba07544508a9f0bae22741f68271073902fe2518b4d16e612e40ed8d370ffa2b3a055c33f0c5e2eec6008a3109f2283c169408380be00ac1f58055115601ac454801d0b22005c38488b30b721bcc30e8083112218ec50280390f42310c44e883f108e15142a5895f10961fdc4508205017e22b4290844d0bd60b0c055868b184502fe2698b93169a04bc3fe82e0810700f402a88ab04f60322015c03d00aa22ac035801d0b22005c02f83a112fe290c07c889d019226340338195075e22b4189815b022a20ac27d83bf0db21354450816912ae0ffc015405580d622a400b805f0e1222cc32f805507d6083a02ac8b3003a017c38480170b2201ac45481390262020c211865f074225fc02a83b7113a224410a83b1007217742b68873110a20fc424884700660c8c40f87590fee11b454784ad017e09ac3f140bf88a61dac3f68ba10b01020e32f861d102a142c41f88490742015446a87590f622274060889080d700742c88083115601ac3348a4104ba0a842ae83c680d7017c00e8591010622ac04b83eb007a01ac44884bb002e04e438488b30cbe1b9438f8c430f4215142a58559107e36342d7884b03b634dc3fe80bf0b3e24bc17886a9180204cc344831d11ae32ac44e40bf897616bc22e84ff09a62e4c2cb8cad086613d431e86930fd61aa43f68649089e037c55d889c812f25fc5218d8c8107007425d8591002e04e402f87091166197c372871f012e0fac2ab81cb0e4a11ec4f488770de6310c3fe890d11221274130848d0b120cdc34480831141025e00e84bb0b22005c09c805f11660e844bf889d0dee015444883b7012e18b423d88ad0592045405f8d870b121f8c41488210eb21f5c420899d1142034413e838e81a325fc20783ed07ee0fe40f48249027d02fe00e80b70ae215841e38620812f22cc10a801d0976017c32f86e511ae28ec34483210d52022e05b85b680ab0cfc113402b8b3e092a00bc01d0b2200f444681eb011600ac45580f30d76056415080bf073210d4370837f012e005c6ae8055037a0bb205fc0d10b1d00ae00e803d01160dd402f8891001a22cc10a871f11c2052c45087090cbe1b942ab851f188628ac43b888110fa1f643de8843155e2c642ee841d084600ac454889d0c5a0f2c0d1408b803a1e1a03dc58f00a22ac2035c01d0ade00f425d848d156203ec49786451b1a16bc21981db1726167a021c337067e12ec334848d156234fc20c80430d2a181c2d9405f803a01762b788b6803b1cd400e402d955a248415b401d803a223439b88a5007a22cc45b859d00ca125c4da852500ba072402f827b0c3e047c01680ff113900b645980650c3e0dac02e80cd0de60ebc12b87651142073438c83ed046a084c55187cf0ef60c8c1c681451a0200b202fc8b70e6e229402e889101320cfc20d841303fe06cc206807b02f501764c081a70e2a11e200ec01d138d00ae08088b2803b007409c8737114a00f41b588b30b3a0a5c0328497136a08544708b110b721bcc30f81e5114222741ec834f07e601742918123096220fc423884d0fea1f6421f808b0f3a051c345802a80bb04e41b5829704ae0fcc1a783d90e221bcc45985b900ba20fc46a87d910960a6c19d839507762aec263815f089e1fc408d405d8e2222cc09c836b052e187c37985b9042a30d410d86c50cc208d42eb86db0fba0df44278795120e07c45b0401d807a1cdc4528b1b003900f601e87091166197c44c806b07ca087c3768737114a017c13d805d0e6a02fc44685290bc61f043e388bd11aa1d443dd88c910fa2abc39285450a96156452088a9076200e457a8b1908fa0a444398c2310020c8c3d1891904be07141fc81a9022205740d640bf8e6e229444c806b007a017c39a805d116607ac588889d101e0a0c2a28a4107621c24459865f07ca087c37680410752150c2fa81290f821f1c2a2854b0ab21ee444488d5119216c45578b190b121fac57b8617146e1cca031c1eb054207d41e3825c80bb09ec38488b30cbe0f943768737114a1e84621805d109215142a988a10f9606742a1888d113a163c0f5826280bf00f438488b30cbe1c7c0358899043e1bb439b88a51122127404c834700c622ac02f80bf111a0b7c26887c10f921f1c39a8283103e1dfc3dd88c90a8a152c2ac8a411152042c36380ef0bb5042e520862f0082354408584b91a6e09a404e89230cf9042e52082a10b6216245a688ad022a1412077c0cb068e)))) (q (q (ReplayFast.packedGroup 6 0x1f641f9804506921c443758737114a15142a4858f01560a3203bc00b00ee0116005803d11421cdc45281eb008a1d1444e4045801600f40568899008a0172036c00b007a1cdc45281eb0121011645986eb01b211bc2ab87c109c21f6432b865d0089012e11f87fe807b01f439b88a5009625fc00589310079019e033819500de01b40b6817109160314004403d911a1cdc452804b12fe002c45083f3069e00f405b8547010612ec2d985f30615020e01e80b7012e020c39b88a5009625fc09885b7095a02d201ec8a1012e1cdc452800b1166101c05f84bb007a1ab442a862d0fae294a05fc737114a012c4bf800b080e025c13d8083026202d425686a90d5a16dc31d85710ac20f1a05ac88d115200e44598423076209ec0b3846d0aaa1fec3fa8759041102ae39188f6812f1cdc452804b12fe002c048ca671121020e005804c80ef15cc3f940638016224403188091131018e44688910e1222cc3758737114a0eac45e887d1272195455881311152108c479404b80161cdc45282bb11661bac450804b00ba155c031889901b2111c270888d0f821f243e386550cae19745cc881b11922f8c4548737114a22cc10c86eb001622b4203847b097616e430f86a904362bbc34484c90169018e450805d07ba155c025871111661bac39b88a500160a2403b84bd0e4a083c45688771152018c46a800b0512003c39b88a51a6a23e203bc00b0512033439b88a5114201741ee8557009622cc32a86570cba101c1d082a7113a1bdc04187790f1e1e9c04887dd0fa2213c4f3899d10e200f403b8011049e04c45818afd14450246005828907ba1cdc45283a1113a020c4098be3115a155c066878f164a20fc1a783f3080e1c443ce83bb0556058c17b818d0e86080c25c883104ee1aa42ca847b0d12043a041c34f07e61bdc388800b11aa1f644f38871049e0ae203ec737114a002c031c1991139013645b89410a021fca025c8b30dd601742ab804b1132036446d84e10f82195c32e87d9008a1272025c3dd0aae1c4445986eb0e6e22940058289112208c424e833300761c941078877115223543ec88710f3a093415587c302ee0bdc023804d037100ee39b88a50016195401d404586920f54388800b07e60a1c3ce8303019100f625d86a90d5a1a2454a862c807708c419988870122106a007c591008a09140228b11008a00f400580830096268444c81391166227403e87c10f8e23543a888c9012e117403185b90c3e095c01d800f12f1025e459803d00160114041804b113207ac44e807d0f821f6446a8347101e0a8438483e90dda01044d083b11152025c05585450aba29742458657017e22841f981a510e2279c064c1f3057102fe4118a8b096902ae459807d0f8224343ec88d5068e1c241f48041001616c42db85890982021c45083f3034a21c44f3873303e6190c15c40978cba03ba043c957104501f61f48106809703cc49988270705011602280970016066402280c9007a002c446889d066e228403e8899080e012c25d82a70aba15a405b86a9031a193c245407d87e60f7402782230212045450b88ac808b0324384803d04f6137c005808711320a2405588a901be227420380e511420a9c1ee80f7115a2ffc05f855d0ad201f4245818d15960b0420b840d008a15fa07bc3f3069e0ebc01c8521022a25a450f87cf0faa1f6c3bf83bb02fa050a072c00b010e239444c40df95e6169460040d194be13040bc85b2810f021c4bf800b0d09021e459803d04320ec406487090dca103c00583e9111a22a41da80cb00720db43e087c90f8e1f643bf87550ea223241f08291049a0bf4043838501a2228403b85590a96037c2dc8b4304a230fc32b8d5309062a9468140df8a96156445982190dca1c842ed8af50b760d3412f4077964a01dc0e38cc081a30fec1b088231366070c3c8813b0d9e2b6a043c03d11660ec406483e9111a22a401c83b5019608641b687c70ea20f8414882fd064222f443e88c90f921d543e087d911aa010438486e5081e002c44e8347049e034445083f3160201dc0e38087061a062415c872115d1034600589648193002c04140c58e360bca060c39107160d4c39c40ab80160312041c8b70ad61fca035c0e501ed017e037848a80ab2da464f8b92807b00f4448404b8476025c2038d8d06a234dc0f6822b057a0bd417b85d500e100f62c887870079011600581c10b4e103418e832a807b002c19a88b300ba1b9424e8099111a032444c8c2f068e00f425d80970c722ac413083e9019602dc2a38a411b1a165c0e188ad08b6045423f8027147900f644c888d00160cd445986e5115200f402288ad0a42012c11340458c5e002c02289e50a8e122c34886ae807b22641a3888d185e1bdc00583350e1222cc37284df0b72187422c8055115a00f41d583e901961f043e487c711aa1f6419d8755119230fc02f88a1065a35341f181c3078a23640ad818480bf0fcc4ce88710776043412c81630ed90156459861d0b720d1c37b87090dca002c2908115089a2cfc60c825900960c041f6840b17461f4c3e0883f0f3e2d742fb868b07a1012e1f4898505ba13a201ec4d3007901162b484b91aa100f6521897f029a0a842d885b702421442016c2af05662332015c86f03dd0076448893f0059005e022804a8017017c38488b30cbe1b9401583eb002e) (q (ReplayFast.packedGroup 6 0x116517802b8056164201fc225001900ae015800d008a22dc39a81eb007e0136276807905d9001e0ac800702a90036027800c8017068c00584d7024605fa006c0a319020e1402688b7093a164444680c90e6a02c4108800d076a05f405b815d03ce073445484d5007235244e787c70ea20a44126820e81630e1424e827b0b220dac0be815d03e602c40ac40c984121642058c0b513f6001c651406d80da069c0bc8bd909aa26fc05881a8814700ac027c0650b2100ae2c888b7005601341b5873502ba05f40f581e70146013c3c380c908ae29fc369811b048607dc0d986130aba07cc34d85b68193028c0ae817d09a6046c12181fb03ee349c0d985390f31028e0f3815d02fa05640c580b7025216dc2d8879909821a6c2cc845700fe09bc309402b805622da044c15d1aa216c426085ca805b13540b8830710d100ae104804d0a3a2cac1b5870907ce078c101889d111a28943e487c7117a1dfc3dd887d041a00ac45487350216195406481cd016e1c945c9852b09aa156445684fb09d214840c08985004235ac1fb83f9011200bc0c180a3123200b4173410b915205741018a250f8e1d440bd815d013a34dc0be80b51252099c34884c1021601fc2ae86528057080c44e8a250f8e1d443e4877f0f8223541a3840f041a22a439a8a4302de03240e68b9309aa22b427d81150a42287c05d802a82df22a40ae820302de05ee44881f3001a00e438086a682df05740be80b5017e25fc52181d702f624a413381ad00d61a44260810b00e605bc0c9420d8e6a079a0f1c209009a1c2428e8b2b113a22340f18735075622f443e87c70ea21f243bf87c111aa032c0bc88a907ce05f40ae8159016e1954392820d1122003410880390522170c12684a5041f184434d8d50841b056405b817d02ba062c0bc88a9067e066410687991159083608a82eb0301078e0268b2b0412147444e8179115222340f18891001a150c10880390f8e1d4414a83210e6a089a0f1c17d02ba062c2b28159111a05e419f81e30e961a6c39a8d5083c705f40ae80ef017e062c2b281d7068e1c24020800900d605bc0ba88a107e61cd44bf898d032622b40398093143e078c35587d10b121a2419c4209916e1cd4027404d8b22013445b405f990205f45048d2a809b013402f889880170f4c00540138026002a0ebc1d700150806233800a825704ac00541e783ce002a0ffc441001507e611c800a83e7225400541f1853e002a0f7c3c1001507b6637800a83d322bc00541e5845a002a0f0cd19001507764bd800a83b32a1400540b38166002a024c049107907564f7800a83a708cc00541cd893e002a0e4c85d001506f611e800a83772e5c00541b9886e002a0dac805001506ce492800a835f0e7c00541ad97be002a0d5c341001506a614c800a834f355c00541a38b46002a0ceccc900150666482800a831f10c4005418d9b02002a0c5c6bd001506261cb800a830b2754005417f992e002a0bec5c5001505ee4d8800a82f326f40054177966a002a0b3c98700150576313800a82b328340054155994e002a0a6cad70015052666f800a828f0d5c005414385de002a09fc5a1001504f63af800a826717c4005412990ce002a093cc5300150496650800a824728a400541219326002a08fc87b0015046e3c0800a82171a0400541078092326a080c8e3001503fe641800a81fb220c00540fb8b0e002a07cc0490edd03ce3ae800a81df17b400540e58452002a070c2410015037e319800a81b710f400540c98bce002a062c5e5001502fe221800a816b17a400540ab8bde002a04bc5c9001502462e3800a8107218c005407d8a5a002a03bc635001501c611b800a80db10e400540638c6e002a02fc00b0c4e17140eb83591422320403184ff0e6a2d8c02f8457165226dc3078a2909161a542ae858b17ee13046c340638016189c1ac88051902171426f8bff00c608bc13889fb040206844968695059d018e6008af2809b002c44c804d172e223202cc00b126623fa026c8b70b22013444c827b0e6a017c178800b0b8a0164313822f0d79017e0058c01045e2d8c2e286270d7a28342f6855d09aa03f43518d5080b3002c3138925093e027413a404f8016189c2968407112a1a9a026c00b0272171444c88910c5626ec11b8903137a0dfc1328be080931744005404580922eb409380e1126e218201ec03108d100ee2038067007619ac16282f900d2063c0aa403b80ce07642b2848a801f074c0f087ff12ae01fc15f818b05f1002e007800b145e22da007c735001d00961108574801f009400788aa804b002c0268025007a22cc3758737114a002c3848045093a224404c833309a200ec35982310176013c031855711420f74392887711021f643c9879d055605dc17b80590956006c0c480710386144a027c045004a00f404c801d09a10116012888d073600f2012c03d0e6e229400581eb015a22643a28a67004900f6005803d0e6e229402281eb126101160058737114a011402781bb1139013e0058737114a011401e80ad114201b44d0889906921c440f588b30dd60fcc03b88b707ae2aac0d2804f0f821f1c45e82ab11aa1f64464887d133a138c203841700fa1c9432a88f701b60be4295805e80fb22cc450800b007a02b444c8077116e0f5c03689a1155622f443e87c71192138c3e088d5133a) (ReplayFast.packedGroup 6 0x2c9c0dc88ad13d21ff2004c099112225fc0f384bb156201440e685b30b2e00240db400587f60012009c0df009d002e0398190801305d40d6800102e205d42448063001602540048a59008e0a8c13c887f18e1002e0b8871d0912018c04b82c706ce06fc19e8be710fe0f32003c091091500060008007016616440058001000e0d64009400b800e00041ac81b50022007c4e3809904f632040ae800b01c2048c02b805f04e634dc5fb84c1068602840ea80748017001c000800b02fa2ca408f802301dd007e2c8862d138e07a400381af003e0004008862d138e026413d800b115632040be84bb01f606240f8802509160b340048b1f0a721954249401f800e000464083fb12fa067c419401195862bcc0718122800f16440328591138e22dc44c80110002001c588840f07ce000404c8211115209ec00588ab070a223428b85290a4e00e44f089d10f821f243e387d90efe206c3a887bb0b0205041c0810902ba1c24014801900420a2c1f683fb003e2284331834911ed00a61f389d10f92206c2ab8c1b17c62c3465c877702390086000809900160064145824d074a007c5a0865503dd007e17182e90606021453d401986463612008c0110b21005e3c181ce8023001c03c400592fe00143ef8547091615c403781970096004403340078b22001c45b87350002005c0f5815701ba18b4005817d0032041406d802101dd006600081eb031e03a40264007916e2264000809904f6002c455888d0a520064383801f04220f9c4e887c9117a206c43e802917c624e4456865508aa001a014c6db005100ae1fd8168803322dc39a88990002026413d85290016145c2c8862d12de05f401580190a8a2902015c8b71132007c1f3888d001622ac000809904f614a410889d10f92206c39a851712de32040be86e3098a00a42ab8be309d622b420e863e80531cd42c8862d000232040be84bb01f6062424585610b16361a00fc7350b2218b4027401996820d8406d88a1016a1954270401185f600840b68102800b0d841fd80ae800301142b78591000200440028019003e01140f5800b02fa05740e68159027a0484070812303aa241c07a401f890a002c45588b70b220004002801b0aae0064454889d03f222841f980ad029601140f587090dce1bdc0be815d027a195405b87250f3221dc43e88ad0fb2205c263851906aa1e74273867f15220ad406b8048803703ac02c40198b2200140228042800b164400d8029090a002c455888d003622a4293801911420044448889d075e000445b87090dce01140be815d010604f40a58655000a155c06682cd01ee136c07387250dfe165c26c87cf0ef61fd408488810a2a27cc142844b00790016022801b000205f4242800b02ba04f405b80830b220064008897f0b6e0a9c351869b082e001430982d90c210016242831904ea0014015401b803618b444e801911420fcc1a78011112222341d788b70b22002c455804500da12ec4568b2d143e16243e78d87118a2f8c2b040198b22006400f8029808a002c0be815d039a04f405a809d097212840b9401f8032006e022817d011d0066000801906b6002c0be815d0106049c0ba8122803318b42c880010022223400c88b7001622ac022817d010601b41f581750396195409940198e3a1224242835b001622ac45b86e7113a01144bf8561007e05c40cb81951a520f34408801b0176024c0fe81ab088a107422e85b3020e16243cd893a802300042c880450031000645b8899016200dc06488a1112203c444e83f307ae0ea41a38709001622ac3738591008a057400f855701b20e8c14384e10f821f1c45e8253049e00443ec87510f3a0eec320816102c600a402782b9000222a420f80610062085c3a7402984220f6c33182d7005206c200fc1cd02ba1644022800b02fa03cc00f85710279007e2c8804502ba073404e88910e12002c45586e7113a1bdc0448457031a1a24348848b097207546c384070b12007c2a140f3808a12ec2c781890ae2122a078c89d07e60f5c1d483470e121bdc00588ab111a145c57c8b7f189e1f043e48111021a23543ec877f0fee206c4f388710776093400881070a4e27cc1c0803d08a61dac3f68afd0f0900f6293803d0f4a2a7a044cd370111023e25d818901f6122a01bc8990192227445083d7090a22441d4800b11561b9c2c8804502fa057401b8281011e155c06c80f109c1023e0ae80450b220a040f5889d11420fcc29583a9001622ac37386f70ac21e6445684c700f2150c10887c1034a253c46a8a9105620ad44ce80f90232045c3c4407982ba01e201bc89d07e622441d48591001622ac022888d0a2e2be46278b7f0f821f2445681090222043446a877f0fee1bfc036859709b2145443888a90262112c01b801113e600f4235808f153d03c632a813c81931644022833681631644022833f0332106a051c1a30ae61caa021c15d03d10066038817d0c5e03bc0058043067e047c00c8148801b01f4006406d8c5a01b203cc00b02fa03f201ec425007901b60bb800503e1013e25d840700fa1ab2022c04f138d00fe5418100805701cc03f816b032d00360798c3105f5002e01580a3190201b401f800b008a068c006845700f22f64003400b801600aa006c00d02fa134c693811b168101e664081a3001a13542b1836303520d9400480f103d9))) (q (ReplayFast.packedGroup 6 0x22dc595870907d2002c3c3889118ae203c12b8a730a86084459d832506461f043e488bd0b82009c01888d50eaa21f40608a7902120fe40a8875303a21d2405d8773061a32c405380a9030e0cec2a585bf100d002e00080070ade22dc1f48b2b113a0d1c0f58009115229ac03e84071122315c407800b1142208c04383ed07fa0ffc2608a7906561f3c34b88bb058a0dbc10182f6801700041f48709068e294c1f987cf11761f6c228834b1a5a1e741dd80d5018620bc103830502be058c0878b53089a1652003c0070016031c448400b8002028c59588b7113a002455a8a730a860c843e088d5017229e2003c00101462cac45b889d068e07ac535807d080e008444881df07da203c53c87cf11761f6c1b7820305f60bdc03482ab010e33d2002c01300ba000468a888d001222a40058099007222641da8ab5070a004c00280cb07d2001c455813108221dec2c08141001a084404d80290f92206c1c0400d800200e41da80cb08221dec0a281c3003e05042c0884d07d2155c58683850082282c00788a10eea334c34682550bf1001e0008899000a0fa444680cb1a2a0024454809900720ed422c8aed0386001c108809b143a1f24290877f115a04ec3818314800f000400981db0ffa070c44c888d01960024454809900720ed422c8007115a148451c834901a5001e38184d3190a24441008597025a122c003800c801f0004290844d07d2032c01c83b5008201f42038a0b11420d2446d8a390f821f240e281c710961fdc2f5846b095a123c35487570d1217f2006c597039a134c381812b03922d046b580ab0286263432682a4800b000468a888d001222a404c803911320ed455a8013081e00344558517026200141f38211143a27443e487c70efe1d442c0801905290016009807d080e008400284010806297c260806906560be4327867a801b000400488a9013200e41da8ab5081e0034456844d0a42003c1f38211002228741b687c90f8e1dfc3fb875102821e9414881131371004600082110a421134521897f00720ed405d80111142278c3e087c90f8e08143fb8751192a17ac2358033101a123c259401186c20534015400f948625fc010800f01a100360008a4312fe002422c870309a62e4c4c68c8500aa16dc150812f00d6165c260807f0ffa09b424581cd03421a4c06286a68017004c02e80010026226400488a9113a22340058891187a22b400880391a2a0d1c268800d03be076c59d83710ffe1f044168d8e802322341e18516801b000444680091152002c44880391a2a227444c81df16761a12005c0011a2a226444e834709a2223402080091152004c22c800b038625fc1d580cb07d21f043e4801111aa212c3bf88ad001a005c00e88ab026223cc546814517e2229c00f86c708c6117c66283870bf5007609a850c802f165c2d581cd03c1003605b85ad03c1002e0008d150e12226444e834709a2223400488a900160eac06583e90f821f2445e88d50efe206c43e8017115a0034455813111e624e41c08d01003e1074212841f027e331432d83f712310036000833f002601dc0ea84d1113a002422c800d114226746a68109122214340e08597081a07343b1848a802f000440f80cb0082113408a852109d2170c2c185071a02007c1fb802f04b2133c466400d802600344ab84c101160782006c00100260cfc0ea800908b2003405b855d026e078424585a70e36193c585850d12020f3a006c4d3131a16dc09285b10af235ac26082ff0b3630ec165848a801709ec19f8d150e12226444e834709a2223402080091152004c207800d07ce0074455851702621d9c3e087c90f8e23543ec881b0f760e0401188a107e626740058b0107760d540868165002e1cfc3c6805b011a087465c82e8804700043b387c90efe1f0446a8347081e0aa41f68957065a2dfc30b808117e2044412d401d800200341f3807700820024454801d115a113408a8521004622841f983bf133a21b405287cf0faa033c3ed87f906aa141c28484cd0b261cfa011ca43067e0aa41f6895710da130405d81e1005a0732010c4070551007e0e38b08803b134c52185790b6229442cb809701ca062a006c147098201dc0a7830114be0032005c001113212741a3809909a2223400588a714721f040868035005e235405e8cc50e820e1c1058ab2802300041a386b4801b00440064013833a271a006c009067e0032007c07d001e0794035803a801b074c03b800c8023000419f800900fa04fc0e982fb017e0bdc03488e900a60a8a004c185116e271c00881e70002271c004801d08b500264e380090b1e12ec06f8a6102a614d42c240118002004445589c70012004c25d80df07d600740e5865503721a941988d370d2e121c24485851b19007606f84bb13d21ff435680511a36073200dc31b0d2d00464e381e68017223404c819a8013002400d89c70012002c4b788b71132000400980110b1e07d425d80df14d20c843fe89e908b611fc013809f0002084444e880f04ae1eb42a1401180f62242005c0ed1486059a004c9c7001222dc4468013066e052c0008011113a004c19b88a1069e037c00e897f0e120a9c69a83f30f9e1f6c1dd815b1b1a15c405b81330006038c0054009938e22dc0098899111a002410883b507ce34544bf81e7097622ac28b89d10f92206c2db8545016e) (q (ReplayFast.packedGroup 2 0xcdc0054003800a01f40de84070e5900060038735000a0024448807100ee077407f833f029200042248003002a07fc0ec400180360002005c001075e095c450814b1a6a0fcc3e787d309ba1f6c3a8879d05aa0a4a003c1bb000b00145888001002622640028007113a0d1c0f5813900820024454840f0ade) (ReplayFast.packedGroup 1 0xb22004c1d08001033a22da000c0050376000439a871f001222a444e888d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3665,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z859,Z1584,Z2630⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,Z979,(R Z1870 u108 108),Z2797⟩,⟨Z489,(R u7 Z1139 7),Z2183,(R u121 Z3040 121)⟩,⟨Z665,(R (R Z1339 u94 94) u122 122),Z2378,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1724,Z2657⟩,⟨⟨Z386,(R (R Z4062 u60 60) u124 124),Z386,Z386⟩,(R Z1018 u92 92),(R u101 Z1936 101),(R u120 Z2898 120)⟩,⟨Z522,Z1182,Z2232,(R u64 Z3172 64)⟩,⟨(R u7 Z710 7),(R Z1391 u92 92),Z2435,Z3500⟩⟩,⟨⟨⟨Z180,Z3776,Z180,Z180⟩,Z910,Z1757,(R u37 Z2710 37)⟩,⟨Z444,Z1053,(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨Z570,(R u120 Z1227 120),(R u101 Z2317 101),Z3322⟩,⟨(R u71 Z751 71),Z1485,(R u57 Z2503 57),Z3563⟩⟩,⟨⟨⟨Z265,Z3823,Z265,Z265⟩,Z944,Z1832,Z2772⟩,⟨Z470,Z1097,Z2126,(R u121 Z2944 121)⟩,⟨Z605,(R u121 Z1274 121),Z2359,Z3382⟩,⟨Z798,Z1512,Z2566,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3674,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z868,(R Z1603 u127 127),Z2638⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,Z988,(R u101 Z1901 101),Z2806⟩,⟨Z493,(R u7 Z1149 7),Z2195,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z678,Z1361,Z2382,Z3446⟩⟩,⟨⟨⟨Z153,Z3724,Z153,Z153⟩,Z894,Z1729,Z2676⟩,⟨⟨(R u1 Z402 1),(R (R Z4111 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1022 u92 92),(R u101 Z1940 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z531,Z1210,Z2241,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z723 7),Z1396,Z2465,Z3509⟩⟩,⟨⟨⟨Z184,Z3783,Z184,Z184⟩,Z915,(R Z1763 u97 97),(R u101 Z2734 101)⟩,⟨Z451,Z1062,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨Z574,(R u57 Z1242 57),Z2335,Z3328⟩,⟨Z771,(R Z1496 u94 94),(R u121 Z2523 121),Z3569⟩⟩,⟨⟨⟨Z287,Z3837,Z287,Z287⟩,Z950,Z1842,(R u120 Z2781 120)⟩,⟨Z477,Z1102,Z2141,(R u57 Z2953 57)⟩,⟨Z628,(R u121 Z1280 121),Z2366,Z3388⟩,⟨Z802,Z1519,(R Z2588 u122 122),Z3635⟩⟩⟩,⟨⟨⟨⟨Z61,Z3706,Z61,Z61⟩,Z875,(R (R Z1653 u92 92) u94 94),Z2642⟩,⟨⟨(R u71 Z362 71),(R (R Z3996 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z994,(R u37 Z1910 37),(R u120 Z2833 120)⟩,⟨Z499,(R u71 Z1165 71),(R Z2220 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z699 u94 94),Z1365,(R u63 Z2394 63),Z3456⟩⟩,⟨⟨⟨Z157,Z3754,Z157,Z157⟩,Z901,(R Z1735 u33 33),Z2683⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1028,Z2029,(R u57 Z2915 57)⟩,⟨(R Z540 u67 67),(R u120 Z1217 120),(R u37 Z2291 37),(R u64 (R u63 Z3218 63) 64)⟩,⟨(R u71 Z736 71),Z1405,(R (R Z2484 u108 108) u128 128),Z3515⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3789,(R Z188 u67 67),(R Z188 u67 67)⟩,Z921,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2746 101)⟩,⟨Z455,(R Z1075 u69 69),(R Z2086 u33 33),(R u121 Z2936 121)⟩,⟨(R Z594 u108 108),(R u57 Z1250 57),Z2342,Z3335⟩,⟨Z783,Z1501,Z2541,Z3575⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,Z1851,Z2788⟩,⟨Z481,Z1109,Z2150,Z2999⟩,⟨Z635,Z1311,Z2370,Z3424⟩,⟨Z811,Z1565,(R Z2593 u122 122),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,(R (R Z1657 u92 92) u128 128),Z2646⟩,⟨⟨(R u71 Z367 71),(R (R Z4031 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z999,Z1931,(R u120 Z2886 120)⟩,⟨Z512,(R u71 Z1172 71),Z2225,(R u121 Z3138 121)⟩,⟨(R Z703 u94 94),Z1384,Z2412,Z3472⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,Z906,Z1752,(R u120 Z2692 120)⟩,⟨Z436,(R Z1046 u5 5),(R u120 Z2051 120),(R u57 Z2919 57)⟩,⟨Z546,(R u120 Z1223 120),(R u101 Z2310 101),(R u64 (R u63 Z3274 63) 64)⟩,⟨(R u71 Z745 71),Z1469,(R u57 Z2490 57),Z3530⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,Z932,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2760⟩,⟨Z459,Z1083,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R (R Z598 u92 92) u108 108),(R u121 Z1265 121),Z2349,Z3339⟩,⟨Z791,Z1508,Z2562,Z3589⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z969 u67 67),(R Z1866 u108 108),(R u120 Z2793 120)⟩,⟨Z485,(R Z1126 u94 94),(R (R Z2167 u108 108) u122 122),(R u57 Z3013 57)⟩,⟨(R Z651 u69 69),Z1322,Z2374,Z3432⟩,⟨(R u65 Z843 65),(R u63 Z1572 63),Z2616,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1585,Z2632⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,Z980,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2798⟩,⟨Z490,(R u7 Z1141 7),Z2191,(R u121 Z3041 121)⟩,⟨Z667,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2379,Z3441⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,Z1726,Z2663⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,Z1019,(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨Z525,Z1183,Z2234,Z3178⟩,⟨(R u7 Z713 7),(R Z1392 u92 92),Z2439,Z3501⟩⟩,⟨⟨⟨Z181,Z3778,Z181,Z181⟩,Z911,Z1758,(R u37 Z2716 37)⟩,⟨Z446,Z1054,(R Z2059 u103 103),(R u57 Z2924 57)⟩,⟨Z571,(R u120 Z1228 120),Z2325,Z3324⟩,⟨Z758,Z1493,(R Z2511 u33 33),Z3564⟩⟩,⟨⟨⟨Z267,Z3825,Z267,Z267⟩,Z945,Z1834,Z2773⟩,⟨Z472,Z1098,Z2138,(R (R u121 Z2945 121) u122 122)⟩,⟨Z609,(R u121 Z1276 121),Z2361,Z3384⟩,⟨Z799,Z1513,Z2567,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z869,(R Z1604 u127 127),Z2639⟩,⟨⟨(R u7 Z340 7),Z3944,(R u7 Z340 7),(R u7 Z340 7)⟩,Z991,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 Z2817 63)⟩,⟨Z494,(R u71 Z1158 71),(R Z2217 u108 108),(R u57 Z3110 57)⟩,⟨Z680,Z1362,(R u63 Z2385 63),Z3447⟩⟩,⟨⟨⟨Z154,Z3733,Z154,Z154⟩,Z895,Z1731,Z2677⟩,⟨⟨Z410,(R (R Z4137 u60 60) u124 124),Z410,Z410⟩,Z1023,(R u101 Z1941 101),(R (R u120 Z2910 120) u128 128)⟩,⟨Z532,(R u120 Z1212 120),Z2276,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z725 7),Z1397,Z2470,Z3510⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,Z916,Z1765,(R u101 Z2736 101)⟩,⟨Z452,Z1064,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨Z577,(R u57 Z1244 57),Z2339,Z3330⟩,⟨Z773,(R Z1497 u94 94),(R u121 Z2525 121),Z3570⟩⟩,⟨⟨⟨Z288,Z3840,Z288,Z288⟩,Z952,Z1843,(R u120 Z2783 120)⟩,⟨Z478,Z1103,Z2142,(R u57 Z2954 57)⟩,⟨Z629,Z1288,Z2367,Z3390⟩,⟨Z803,Z1520,(R Z2589 u122 122),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,Z876,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2643⟩,⟨⟨(R u71 Z364 71),(R (R Z4014 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z995,(R u37 Z1911 37),(R u120 Z2836 120)⟩,⟨Z500,(R u71 Z1167 71),(R Z2221 u108 108),(R u57 Z3124 57)⟩,⟨Z700,Z1366,(R u63 Z2401 63),Z3458⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z903,Z1749,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z4155 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1030,(R (R Z2035 u39 39) u56 56),(R u57 Z2916 57)⟩,⟨(R Z541 u67 67),Z1219,Z2299,(R u63 Z3237 63)⟩,⟨(R u71 Z739 71),Z1406,(R Z2485 u128 128),Z3524⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3791,(R Z189 u67 67),(R Z189 u67 67)⟩,Z922,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2748⟩,⟨Z456,Z1076,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R (R Z595 u92 92) u108 108),(R u57 Z1251 57),Z2345,Z3336⟩,⟨Z787,Z1505,Z2544,Z3577⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,Z1857,(R u120 Z2790 120)⟩,⟨Z482,Z1121,Z2161,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z641,Z1312,Z2371,Z3425⟩,⟨(R u1 Z823 1),(R u63 Z1566 63),Z2594,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,Z880,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2647⟩,⟨⟨(R u71 Z368 71),Z4034,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1000,(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨(R Z515 u3 3),(R u71 Z1174 71),Z2227,(R u121 Z3149 121)⟩,⟨(R Z704 u94 94),(R Z1388 u92 92),Z2415,Z3477⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3771,(R Z163 u3 3),(R Z163 u3 3)⟩,Z907,Z1753,(R Z2697 u124 124)⟩,⟨Z440,(R Z1049 u5 5),(R u120 Z2054 120),(R u57 Z2920 57)⟩,⟨Z567,(R u120 Z1224 120),(R u101 Z2311 101),Z3318⟩,⟨(R u71 Z746 71),Z1470,(R u57 Z2493 57),Z3531⟩⟩,⟨⟨⟨Z259,Z3795,Z259,Z259⟩,Z935,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2762⟩,⟨Z460,Z1086,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨Z599,(R u121 Z1268 121),Z2351,Z3351⟩,⟨Z794,Z1509,Z2563,Z3591⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,Z970,Z1867,(R u120 Z2794 120)⟩,⟨Z486,(R Z1128 u94 94),(R Z2168 u122 122),(R u57 Z3014 57)⟩,⟨Z652,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2375,Z3433⟩,⟨(R u65 Z845 65),Z1580,Z2618,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,Z1590,Z2633⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,Z985,(R u101 Z1891 101),Z2799⟩,⟨Z491,(R u7 Z1145 7),Z2193,(R (R Z3050 u124 124) u127 127)⟩,⟨Z673,Z1341,Z2380,Z3443⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,Z1727,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u1 Z392 1),(R (R Z4076 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1020 u92 92),(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128)⟩,⟨Z526,Z1194,Z2236,Z3183⟩,⟨(R u7 Z716 7),Z1393,(R u64 Z2445 64),Z3506⟩⟩,⟨⟨⟨Z182,Z3780,Z182,Z182⟩,Z912,(R Z1760 u97 97),(R u101 Z2729 101)⟩,⟨Z447,Z1058,Z2064,(R u57 Z2925 57)⟩,⟨Z572,Z1235,Z2329,Z3325⟩,⟨Z759,(R Z1494 u94 94),(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,Z1840,(R Z2776 u56 56)⟩,⟨Z473,Z1100,Z2139,(R u57 Z2951 57)⟩,⟨(R Z621 u5 5),(R u121 Z1277 121),Z2362,Z3385⟩,⟨Z800,Z1517,Z2583,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,Z871,(R Z1605 u127 127),Z2640⟩,⟨⟨(R u7 Z342 7),(R (R Z3957 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z992,Z1905,(R u63 Z2824 63)⟩,⟨Z496,(R u71 Z1161 71),(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨Z685,Z1363,(R u63 Z2388 63),Z3449⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,Z897,Z1732,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4144 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1025,Z2011,(R (R u120 Z2911 120) u128 128)⟩,⟨Z535,Z1213,(R u37 Z2278 37),(R (R Z3209 u94 94) u122 122)⟩,⟨Z728,Z1400,Z2476,Z3512⟩⟩,⟨⟨⟨Z186,Z3786,Z186,Z186⟩,Z917,Z1773,(R u101 Z2740 101)⟩,⟨Z453,(R Z1072 u69 69),(R u57 Z2076 57),(R u57 Z2929 57)⟩,⟨Z583,(R u57 Z1245 57),Z2340,Z3333⟩,⟨Z776,(R Z1498 u94 94),(R u121 Z2529 121),Z3572⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,Z954,Z1844,Z2784⟩,⟨Z479,Z1105,Z2143,(R u57 Z2955 57)⟩,⟨Z631,Z1309,Z2368,Z3401⟩,⟨Z804,Z1553,(R Z2591 u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,Z877,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2644⟩,⟨⟨(R u71 Z365 71),Z4017,(R u71 Z365 71),(R u71 Z365 71)⟩,Z996,(R u37 Z1914 37),(R u120 Z2839 120)⟩,⟨Z503,(R u71 Z1169 71),Z2222,(R u121 Z3136 121)⟩,⟨(R Z701 u94 94),Z1367,(R Z2404 u39 39),Z3460⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,Z904,Z1750,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z4159 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1032,Z2048,(R u57 Z2917 57)⟩,⟨(R Z544 u67 67),(R u120 Z1221 120),(R u101 Z2304 101),(R u64 (R u63 Z3267 63) 64)⟩,⟨(R u71 Z740 71),Z1408,(R (R Z2486 u108 108) u128 128),Z3525⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3792,(R Z190 u67 67),(R Z190 u67 67)⟩,Z924,Z1799,Z2753⟩,⟨Z457,Z1077,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R (R Z596 u92 92) u108 108),(R u57 Z1253 57),Z2346,Z3337⟩,⟨Z788,Z1506,Z2548,Z3578⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z964 u67 67),Z1860,(R u120 Z2791 120)⟩,⟨Z483,(R Z1123 u94 94),(R (R Z2164 u108 108) u122 122),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z644,Z1313,Z2372,Z3427⟩,⟨Z833,(R u63 Z1569 63),Z2597,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,Z1712,Z2650⟩,⟨⟨(R u71 Z369 71),(R (R Z4047 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1006,(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨(R Z519 u3 3),(R u71 Z1175 71),Z2228,(R u121 Z3150 121)⟩,⟨Z705,(R Z1389 u92 92),(R (R Z2432 u103 103) u127 127),Z3479⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3774,(R Z164 u3 3),(R Z164 u3 3)⟩,Z908,Z1754,Z2700⟩,⟨Z441,Z1050,Z2055,(R u57 Z2921 57)⟩,⟨Z568,Z1225,(R u101 Z2313 101),Z3319⟩,⟨(R u71 Z748 71),Z1472,(R u57 Z2497 57),Z3534⟩⟩,⟨⟨⟨Z261,Z3816,Z261,Z261⟩,(R Z938 u3 3),Z1818,Z2770⟩,⟨Z467,Z1094,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z600,(R u121 Z1270 121),Z2356,Z3353⟩,⟨Z796,Z1510,Z2564,Z3593⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3876,(R u71 Z330 71),(R u71 Z330 71)⟩,Z974,(R Z1868 u108 108),(R u120 Z2795 120)⟩,⟨Z487,(R u7 Z1135 7),(R (R Z2169 u108 108) u122 122),(R u57 Z3015 57)⟩,⟨Z653,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2376,Z3434⟩,⟨(R u65 Z849 65),Z1581,Z2619,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z866,Z1591,Z2636⟩,⟨⟨(R u7 Z337 7),Z3882,(R u7 Z337 7),(R u7 Z337 7)⟩,Z986,(R u101 Z1892 101),Z2804⟩,⟨Z492,(R u7 Z1146 7),Z2194,Z3105⟩,⟨Z675,Z1358,Z2381,Z3445⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,Z892,Z1728,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z398 1),Z4077,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1021 u92 92),(R u101 Z1939 101),(R (R u120 Z2907 120) u128 128)⟩,⟨Z529,(R Z1206 u56 56),Z2238,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z722 7),Z1395,Z2463,Z3508⟩⟩,⟨⟨⟨Z183,Z3782,Z183,Z183⟩,Z913,(R Z1761 u97 97),(R u101 Z2732 101)⟩,⟨Z450,Z1060,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨Z573,(R u57 Z1239 57),Z2330,Z3327⟩,⟨Z769,(R Z1495 u94 94),(R u121 Z2519 121),Z3568⟩⟩,⟨⟨⟨Z284,Z3833,Z284,Z284⟩,Z948,Z1841,(R u120 Z2780 120)⟩,⟨Z476,Z1101,Z2140,(R u57 Z2952 57)⟩,⟨Z626,(R u121 Z1279 121),Z2365,Z3386⟩,⟨Z801,Z1518,Z2586,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,Z1606,Z2641⟩,⟨⟨(R u7 Z343 7),(R (R Z3977 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,Z993,(R u37 Z1906 37),(R (R Z2829 u39 39) u56 56)⟩,⟨Z497,(R u71 Z1163 71),(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨Z687,Z1364,(R u63 Z2392 63),Z3451⟩⟩,⟨⟨⟨Z156,Z3753,Z156,Z156⟩,Z899,(R Z1734 u33 33),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1027,Z2022,(R u57 Z2914 57)⟩,⟨Z538,(R u120 Z1215 120),(R u37 Z2285 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z733 71),Z1402,(R (R Z2482 u108 108) u128 128),Z3514⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,Z919,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2742 101)⟩,⟨Z454,(R Z1073 u69 69),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨(R Z593 u92 92),(R u57 Z1248 57),Z2341,Z3334⟩,⟨Z782,Z1499,(R u121 Z2532 121),Z3574⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,Z956,Z1845,Z2786⟩,⟨Z480,Z1106,Z2148,(R u57 Z2956 57)⟩,⟨Z632,Z1310,Z2369,Z3410⟩,⟨Z806,Z1564,(R Z2592 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,(R (R Z1656 u94 94) u128 128),Z2645⟩,⟨⟨(R u71 Z366 71),Z4025,(R u71 Z366 71),(R u71 Z366 71)⟩,Z997,(R u37 Z1915 37),(R (R Z2858 u103 103) u127 127)⟩,⟨Z509,(R u71 Z1171 71),Z2224,(R u121 Z3137 121)⟩,⟨(R Z702 u94 94),Z1378,Z2409,Z3469⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,Z905,Z1751,Z2689⟩,⟨⟨(R u65 Z428 65),(R (R Z4165 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1034,(R u120 Z2049 120),(R u57 Z2918 57)⟩,⟨(R Z545 u67 67),Z1222,(R u101 Z2307 101),(R u64 (R u63 Z3268 63) 64)⟩,⟨(R u71 Z742 71),Z1411,(R (R Z2487 u108 108) u128 128),Z3527⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3793,(R Z191 u67 67),(R Z191 u67 67)⟩,Z926,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2758⟩,⟨Z458,Z1080,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨(R (R Z597 u92 92) u108 108),(R u57 Z1254 57),Z2348,Z3338⟩,⟨Z790,Z1507,Z2560,Z3579⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3873,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z966 u67 67),(R Z1865 u108 108),(R u120 Z2792 120)⟩,⟨Z484,(R Z1124 u94 94),(R (R Z2166 u108 108) u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨(R Z647 u69 69),Z1314,Z2373,Z3430⟩,⟨(R u65 Z840 65),(R u63 Z1571 63),Z2615,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,Z1723,Z2651⟩,⟨⟨(R u71 Z370 71),Z4057,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R u101 Z1934 101),(R u120 Z2897 120)⟩,⟨Z520,Z1177,Z2230,Z3158⟩,⟨(R u7 Z707 7),(R Z1390 u92 92),(R (R Z2434 u103 103) u127 127),Z3483⟩⟩,⟨⟨⟨Z178,Z3775,Z178,Z178⟩,Z909,Z1755,(R u37 Z2703 37)⟩,⟨Z443,Z1051,(R u120 Z2056 120),(R u57 Z2922 57)⟩,⟨Z569,(R u120 Z1226 120),(R u101 Z2316 101),Z3321⟩,⟨(R u71 Z749 71),Z1473,(R u57 Z2499 57),Z3550⟩⟩,⟨⟨⟨Z264,Z3820,Z264,Z264⟩,(R Z943 u3 3),Z1822,Z2771⟩,⟨Z469,Z1095,Z2117,(R u121 Z2943 121)⟩,⟨Z602,(R u121 Z1271 121),Z2358,Z3372⟩,⟨Z797,Z1511,Z2565,Z3594⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3877,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z977,(R Z1869 u108 108),Z2796⟩,⟨Z488,(R u7 Z1137 7),Z2170,(R u121 Z3039 121)⟩,⟨Z657,(R (R Z1338 u92 92) u122 122),Z2377,Z3437⟩,⟨(R u65 Z851 65),Z1582,Z2620,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
