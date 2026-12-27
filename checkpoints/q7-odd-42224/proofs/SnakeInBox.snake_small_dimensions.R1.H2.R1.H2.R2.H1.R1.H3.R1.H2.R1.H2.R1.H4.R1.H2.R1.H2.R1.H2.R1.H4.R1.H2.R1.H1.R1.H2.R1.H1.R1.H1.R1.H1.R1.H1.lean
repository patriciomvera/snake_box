import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2295635 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 106115691405471) (lf 141302345474209)) (node (node (lf 5435957257) (lf 3539297) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 1477229060987322376) (lf 2105583)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 9002984002601856041108) (lf 70926889607261)) (node (lf 981886983952621714) (lf 1107986125593821334) (lf 68725718556701) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (lf 2617548835) (lf 9371810785588483047582) (lf 196820501119046)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 33538393350157) (lf 7315496973) (lf 2056437)) (node (node (lf 963870386419859607) (lf 117661971955796) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691405331) (lf 1777753) (lf 70927023726687)) (node (lf 121506572181645) (lf 102816351084699) (lf 121510330736797) (lf 3391763))) (node (node (node (lf 10268844169) (lf 3457357) (lf 10268844169) (lf 10268844169)) (lf 3557072901) (lf 96718788228421268288241712) (lf 15772442795)) (node (node (lf 29138736029701) (lf 3416479) (lf 29138736029701) (lf 29138736029701)) (lf 1062944631225090188) (lf 123709085556881) (lf 16980549813)) (node (lf 84628054252200188107194376) (lf 11363464596172608782372) (lf 119311374647448) (lf 9445881521099733975230)) (node (lf 6375858207) (lf 68723570860077) (lf 12913288357932668993566) (lf 3391773))) (node (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (lf 11879637157) (lf 5704818693) (lf 15906480301)) (node (node (lf 99516071190661) (lf 1245208) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 14698569875) (lf 8389615675)) (node (lf 32437673631771) (lf 93694038668630720082395158) (lf 14967070875) (lf 17249050817)) (node (lf 53330676293663) (lf 35738356244511) (lf 53332690051105) (lf 3391789)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 140200686117047) (lf 9445746397716005191840)) (node (node (lf 10805715085) (lf 3457381) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 1925325) (lf 1941713)) (node (node (lf 10256777044239291965458) (lf 138550545711156) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879686289) (lf 52232641470487) (lf 14020102025499227422780)) (node (lf 85835946946058649289785356) (lf 31339772813337) (lf 139103322218715) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 35738356260913) (lf 1612353545167224870)) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (lf 59926403915789) (lf 14832738501) (lf 2056439)) (node (node (lf 13745439023113) (lf 139652339056726) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 6510288983) (lf 115457138711704186634747966)) (node (lf 990879889489084556) (lf 1126004372998078618) (lf 8265136760400524181660) (lf 3277079))) (node (node (node (lf 24740957921293) (lf 3227987) (lf 24740957921293) (lf 24740957921293)) (lf 12148121765) (lf 96718788228420168508112928) (lf 7315742765)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1728595) (lf 8523800663)) (node (lf 88520954929289) (lf 11363464596172608667668) (lf 6376104027) (lf 2105473)) (node (lf 12819112095) (lf 68723839311925) (lf 123710025195679) (lf 3522847))) (node (node (node (lf 385055) (lf 3277149) (lf 385055) (lf 385055)) (lf 1368201) (lf 5704818693) (lf 8523735147)) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 12544200349672429731908) (lf 8255266875)) (node (lf 10404369013426501148690) (lf 93696104730989123407757334) (lf 68725987057755) (lf 3187075)) (node (lf 53328528777233) (lf 69823350956087) (lf 106390194929471084095537184) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 105015911309471) (lf 15772442787)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 5436448837) (lf 1007735)) (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 103367511432038939215052822) (lf 1153060609606975724)) (node (lf 85837127663781805736230924) (lf 1531963) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8338730055520019054755) (lf 35738356228129) (lf 7449960491)) (node (node (lf 15944596496403) (lf 3506547) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238057828838834188) (lf 14832738445) (lf 2056419)) (node (node (lf 31338296188951) (lf 2080894) (lf 31338296188951) (lf 31338296188951)) (lf 12282388627) (lf 53332287332377) (lf 115457101795695841518534718)) (node (lf 2214846487) (lf 35738222026805) (lf 69825498701915) (lf 3424537))) (node (node (node (lf 9887797121270329483268) (lf 3391829) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 810742502000967812) (lf 140750441922720) (lf 7315497005)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 6107619411) (lf 7986667575)) (node (lf 720660063086346376) (lf 1098977826827436180) (lf 6376087579) (lf 70926889394241)) (node (lf 14966579355) (lf 33538661785629) (lf 140202699612375) (lf 3457315))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 712775) (lf 17114718443)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737416605713) (lf 12544200349672429617172) (lf 16980599003)) (node (lf 102814874558611) (lf 100617327796375) (lf 53332555767885) (lf 3260675)) (node (lf 53330676293657) (lf 69823216705591) (lf 123710025212121) (lf 3326257)))) (node (node (node (node (lf 2483200005) (lf 3244351) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624773784) (lf 140200551833775) (lf 23891640356)) (node (node (lf 5570207763) (lf 3539303) (lf 5570207763) (lf 5570207763)) (lf 26941055131685) (lf 6241755205) (lf 1007667)) (node (node (lf 118209782145171) (lf 1523770) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 9076798002144061571222) (lf 1153060609204256988)) (node (lf 86322065875085) (lf 94905178124558541550600218) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 1188963496839159812) (lf 3244363) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 3557072931) (lf 70922862583841) (lf 15906726059)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 792728653582860428) (lf 6510223437) (lf 1859763)) (node (lf 84626873552489231146975240) (lf 31339638579237) (lf 119311441764505) (lf 140204310388927)) (node (lf 4228112411) (lf 33539064504365) (lf 69825364451415) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (lf 3691372583) (lf 1613893) (lf 15906726061)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 91277957943850287122169894) (lf 14698586323) (lf 2056315)) (node (lf 972865490711134344) (lf 34638441930791) (lf 14832853203) (lf 17249067233)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 1144037465621479582) (lf 3260711))) (node (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (lf 58827831894059) (lf 5973270537) (lf 139654017663150)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 12953460911) (lf 134704738771093) (lf 17114816699)) (node (lf 120409073868947) (lf 135801968320663) (lf 53332555702301) (lf 3350935)) (node (lf 106113677910173) (lf 69823216672799) (lf 123709890961617) (lf 3473717))))) (node (node (node (node (node (lf 141839281831940) (lf 3424567) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 140200686117051) (lf 123709622460577)) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (lf 129204361732267) (lf 1477229061658427400) (lf 1958097)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 1450157) (lf 9003002017000365523092) (lf 68727732019293)) (node (lf 1286173) (lf 1107989974220062870) (lf 68725718491165) (lf 3522821))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (lf 2885984291) (lf 9371806279240076607646) (lf 196820501119014)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 59927477755949) (lf 100344827939109294114897932) (lf 2007267)) (node (node (lf 963870386419851410) (lf 1736788) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959840803) (lf 53332287348821) (lf 69827243663455)) (node (lf 720662262378037388) (lf 138001260044443) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 83572548509828) (lf 3178833) (lf 83572548509828) (lf 83572548509828)) (lf 11611185315) (lf 96718788228421268288241696) (lf 9224444023324234498218)) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693858444) (lf 14027432081) (lf 16443416757)) (node (lf 88520954929301) (lf 11363464596172608782356) (lf 123159866687640) (lf 9445881521099197104318)) (node (lf 86441664369572614550798358) (lf 68723570860061) (lf 12913288357382577635358) (lf 3440925))) (node (node (node (lf 918820095555379332) (lf 3490135) (lf 918820095555379332) (lf 918820095555379332)) (lf 11208532105) (lf 565253) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 94568469331996) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 1744981) (lf 8523833451)) (node (lf 32437539397651) (lf 93696104730989123407855654) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 35736342732825) (lf 69823350956091) (lf 70925010329681) (lf 3457325)))) (node (node (node (node (lf 10872832132) (lf 3277113) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 140200686117039) (lf 9445746397716005126304)) (node (node (lf 10805715081) (lf 3506533) (lf 10805715081) (lf 10805715081)) (lf 102816082649251) (lf 1925339) (lf 15906513073)) (node (node (lf 87421443301523) (lf 139650057355316) (lf 87421443301523) (lf 87421443301523)) (lf 12953460881) (lf 103367511432038939215151174) (lf 14020088513050138345532)) (node (lf 85837127663781805736280084) (lf 35737953558553) (lf 123709890977949) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 35738356260897) (lf 1925227)) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (lf 90671650296583557193433100) (lf 15906480325) (lf 2023651)) (node (node (lf 31337759301653) (lf 1835104) (lf 31337759301653) (lf 31337759301653)) (lf 12148170899) (lf 53332287348761) (lf 115457138711704186634616894)) (node (lf 990878240020267148) (lf 1126004372998013082) (lf 9298167940976811278492) (lf 3326231))) (node (node (node (lf 24740957888517) (lf 3277139) (lf 24740957888517) (lf 24740957888517)) (lf 11611185285) (lf 141300197744817) (lf 68726792478765)) (node (node (lf 46732801122309) (lf 3359103) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 5839167571) (lf 8523800631)) (node (lf 119307817394327) (lf 99517749035156) (lf 6241869907) (lf 70927023841377)) (node (lf 14966595743) (lf 35738221912093) (lf 140202833862871) (lf 3178785))) (node (node (node (lf 148437157003280) (lf 3211615) (lf 148437157003280) (lf 148437157003280)) (lf 1351817) (lf 117111747289221) (lf 69826438324271)) (node (node (lf 117110136348821) (lf 123155772080156) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 12544200349672429731860) (lf 8255135803)) (node (lf 87421711769747) (lf 93696104730988573316399126) (lf 53332555816989) (lf 3195139)) (node (lf 53330676293661) (lf 69823350956079) (lf 106390194929471084095471648) (lf 3211569)))) (node (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 140200551866551) (lf 15705333922)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 6241787981) (lf 974931)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 122610110881943) (lf 1153060609606975708)) (node (lf 88521223397525) (lf 67624193450027) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (lf 1351717) (lf 70922862583865) (lf 13355992209000642732074)) (node (node (lf 29138736029715) (lf 3539315) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292645) (lf 15906480269) (lf 2056403)) (node (node (lf 31337759301641) (lf 139654889193596) (lf 31337759301641) (lf 31337759301641)) (lf 12550824099) (lf 5973385241) (lf 141304358756543)) (node (lf 4228128799) (lf 35738222026797) (lf 69825498701911) (lf 3473689))) (node (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 1153027620231053472) (lf 68726792233005)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 5839151123) (lf 17114783959)) (node (lf 7969714099905612644488) (lf 1098977826827436180) (lf 6107586587) (lf 17249067261)) (node (lf 12819095703) (lf 68723570810925) (lf 140202699612319) (lf 3522851))) (node (node (node (lf 11678236816) (lf 3342687) (lf 11678236816) (lf 11678236816)) (lf 32438613270563) (lf 5436399685) (lf 16040943791)) (node (node (lf 7822230220957885309060) (lf 98967589650476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1369121227842879504) (lf 121510599237843) (lf 16980598971)) (node (lf 120409073885339) (lf 105015642742935) (lf 68725987057749) (lf 3285391)) (node (lf 53330676293649) (lf 69823216705583) (lf 123710025212113) (lf 3375413)))) (node (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 140200551833759) (lf 23891312676)) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 26941055131661) (lf 7315497029) (lf 679987)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 1108004270019068054) (lf 2089087)) (node (lf 121506572230805) (lf 94905178115550791936065562) (lf 123709890863261) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 3260747) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338053) (lf 35738222010401) (lf 16040943843)) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907620) (lf 6510223377) (lf 1728691)) (node (lf 84628054144109948558278664) (lf 31339638579221) (lf 123709622509721) (lf 140203773386943)) (node (lf 6375596059) (lf 33539064504349) (lf 69825364418591) (lf 3244315))) (node (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (lf 1324087980348203042) (lf 5704884293) (lf 139104127639725)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 11879702699) (lf 14295916691) (lf 8523849851)) (node (lf 972865490711117960) (lf 31339772698647) (lf 16846135515) (lf 17249067201)) (node (lf 18144022470681) (lf 1564735) (lf 1144037465621446814) (lf 3309863))) (node (node (node (lf 5435957261) (lf 3473761) (lf 5435957261) (lf 5435957261)) (lf 58827831861283) (lf 5436383241) (lf 1958125)) (node (node (lf 30238650343447) (lf 1409068) (lf 30238650343447) (lf 30238650343447)) (lf 1450159) (lf 9003002018649834406084) (lf 16846250171)) (node (lf 837756402579759250) (lf 855784546461073558) (lf 68725987057693) (lf 3449251)) (node (lf 123705863954589) (lf 96114251522628260181950494) (lf 141302345474265) (lf 3506485))))) (node (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 106115691372719) (lf 141302345441441)) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 181426532859980) (lf 1958065)) (node (node (lf 10256632915856673923090) (lf 117659824472116) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 106114751766673) (lf 9003002018649834291348) (lf 14020102025499227553884)) (node (lf 51129237069845) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (lf 2886000675) (lf 1581121) (lf 196820500791334)) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (lf 59926672416781) (lf 14027432133) (lf 2007251)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 5973401685) (lf 69826438225983)) (node (lf 8117288054694580748428) (lf 855786745484361882) (lf 139103053652125) (lf 3211543))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (lf 12148056227) (lf 96718788228421268288176160) (lf 1941613)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 15101206673) (lf 2023543)) (node (lf 84122774184073) (lf 11363446580124630417428) (lf 123159866671256) (lf 9445881518900173848766)) (node (lf 10805829787) (lf 35738221977645) (lf 123710025195735) (lf 3490077))) (node (node (node (lf 918828892453707908) (lf 3539287) (lf 918828892453707908) (lf 918828892453707908)) (lf 1368229) (lf 46734412128261) (lf 1135037413930401964)) (node (node (lf 117110136316053) (lf 98966515908636) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 51132995625029) (lf 8523833435)) (node (lf 50031738724379) (lf 93696104730989123407855638) (lf 1810525) (lf 1157564759124213952)) (node (lf 53328528777241) (lf 35738356211759) (lf 106390194929471084095537232) (lf 3522861)))) (node (node (node (node (lf 1089541) (lf 3309881) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 140200686117023) (lf 9445746397715736690848)) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (lf 129205167055019) (lf 15705260236) (lf 2105521)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (lf 1581233) (lf 103367511432038939215151126) (lf 14020102025498287898684)) (node (lf 85837127663781805736280076) (lf 35737953542169) (lf 139103053766869) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 70922862583869) (lf 7449976939)) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 90673421238059478307651620) (lf 13758931085) (lf 2023635)) (node (node (lf 48929945346069) (lf 138553498501216) (lf 48929945346069) (lf 48929945346069)) (lf 12550856883) (lf 5973401625) (lf 115457138711704186097745982)) (node (lf 990879889489035404) (lf 1126002723126591642) (lf 1826911) (lf 3375385))) (node (node (node (lf 42334217805837) (lf 3342675) (lf 42334217805837) (lf 42334217805837)) (lf 12148056197) (lf 106115624206496) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 6107603027) (lf 974935)) (node (lf 119307280507017) (lf 134152566751396) (lf 6241869851) (lf 70927023841345)) (node (lf 10671579287) (lf 68723839311917) (lf 123710025162911) (lf 3244321))) (node (node (node (lf 1302673) (lf 3244383) (lf 1302673) (lf 1302673)) (lf 96768164659336) (lf 14228750533) (lf 8523735087)) (node (node (lf 117110136283269) (lf 1277980) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 12544182333624451366932) (lf 17114833147)) (node (lf 102815008792731) (lf 105015642841255) (lf 68725718605909) (lf 3227907)) (node (lf 35736342700049) (lf 69823350956063) (lf 106390194929471083827036192) (lf 3244337)))) (node (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (lf 123708011454609) (lf 140200551866543) (lf 7315431461)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 7315529805) (lf 974899)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 1108007568621101266) (lf 1153060609606910172)) (node (lf 88521223397517) (lf 94905178124558541550665770) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 1677795333) (lf 3162443) (lf 1677795333) (lf 1677795333)) (lf 29140078338083) (lf 35738356162593) (lf 16040960235)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 8707854109071898083468) (lf 2056371)) (node (lf 31338296188949) (lf 12550824083) (lf 6510288921) (lf 140204578824415)) (node (lf 6375612447) (lf 35738222026781) (lf 53332690001951) (lf 3490073))) (node (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (lf 3154436131) (lf 1153027620231053472) (lf 13429788191944845393964)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 12470404365078758055954) (lf 17114783927)) (node (lf 972865490711134356) (lf 134152566636692) (lf 104576584825608357357961242) (lf 141304359002337)) (node (lf 14966579351) (lf 68723570810909) (lf 140202699579551) (lf 3211559))) (node (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 4765294601) (lf 17114718383)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 134705007239381) (lf 17114816747)) (node (lf 102815008776339) (lf 135802505322663) (lf 53332555767837) (lf 3293443)) (node (lf 87046200935750735069642768) (lf 69823216705567) (lf 123710025212065) (lf 3391797)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3350935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671490523280) (lf 7084410014100092207262) (lf 195720318058532)) (node (node (lf 5570256915) (lf 3457387) (lf 5570256915) (lf 5570256915)) (lf 59926672416811) (lf 5167947789) (lf 1666398940255895602)) (node (node (lf 819742003801809042) (lf 1572928) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959873587) (lf 1108007568621101206) (lf 70927023825007)) (node (lf 121506572230797) (lf 105015911276699) (lf 139103322218653) (lf 3326223))) (node (node (node (lf 9731907717) (lf 3293515) (lf 9731907717) (lf 9731907717)) (lf 3557138469) (lf 70922862534705) (lf 16846282987)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 8707655931444491223180) (lf 1513262256791060496) (lf 9224480056518695862450)) (node (lf 84628054252200188107210772) (lf 31339638464533) (lf 123709622493337) (lf 9445881521099734106334)) (node (lf 4228112407) (lf 68723570860085) (lf 12913153249393756520478) (lf 3277083))) (node (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (lf 12282290339) (lf 630853) (lf 16980484301)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 14698602707) (lf 8389615723)) (node (lf 1269787) (lf 34638307680295) (lf 14832853147) (lf 141304358772929)) (node (lf 35736342749213) (lf 35738356244535) (lf 1144036915530088606) (lf 3244331))) (node (node (node (lf 2214731785) (lf 3490145) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 1477229061658427460) (lf 17248936173)) (node (node (lf 47830836387863) (lf 138550008840236) (lf 47830836387863) (lf 47830836387863)) (lf 12953460911) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 981871590655615122) (lf 1107989974220161190) (lf 68725718556749) (lf 3457285)) (node (lf 106113677910169) (lf 106115691405495) (lf 123709890961569) (lf 3522869))))) (node (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 106115691372703) (lf 9445746397716005191888)) (node (node (lf 9731940489) (lf 3424613) (lf 9731940489) (lf 9731940489)) (lf 129204227498147) (lf 1794253) (lf 2105581)) (node (node (lf 10256777031044749778962) (lf 1474612) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12953460909) (lf 1761367) (lf 14020102025499227553852)) (node (lf 51129505521685) (lf 35737953558581) (lf 123709890978005) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (lf 10699336765825203077155) (lf 35738356260921) (lf 1612353545167224870)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 59927477723173) (lf 14832771277) (lf 2007219)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 48934106603545) (lf 115457138711704186634747998)) (node (lf 990879889489084564) (lf 1126004372998078634) (lf 9298167940976811344076) (lf 3227927))) (node (node (node (lf 24740152582149) (lf 3342673) (lf 24740152582149) (lf 24740152582149)) (lf 99517413499043) (lf 96718788228421268019740704) (lf 8389501035)) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (lf 3288719403) (lf 123159329734800) (lf 1040503)) (node (lf 119307280507029) (lf 11363464594523139899412) (lf 1794139) (lf 9408965512754617893054)) (node (lf 10805829783) (lf 35738221977629) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (lf 1450151) (lf 5167947781) (lf 1957999)) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 51132995624981) (lf 8523833403)) (node (lf 10404368998033204142098) (lf 93696104703966975552176150) (lf 53332555817045) (lf 3162371)) (node (lf 35736342732817) (lf 35738356211743) (lf 106389051217826615441096736) (lf 3506479)))) (node (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 105015911309487) (lf 9445746396616225063072)) (node (node (lf 14027071633) (lf 3359079) (lf 14027071633) (lf 14027071633)) (lf 129205167022243) (lf 1679437) (lf 1153052362329948336)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 1450129) (lf 103367511405016791359471638) (lf 9445872513900345131228)) (node (lf 85837127663780156267462668) (lf 1405154423445291032) (lf 121510733455517) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (lf 15235113123) (lf 35738356228145) (lf 7315742763)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651596) (lf 15906611405) (lf 2023603)) (node (node (lf 18143619768329) (lf 2064508) (lf 18143619768329) (lf 18143619768329)) (lf 12282388643) (lf 6510288981) (lf 115457138711701987074490430)) (node (lf 1302559) (lf 9224227823600260169882) (lf 53332690034775) (lf 3408153))) (node (node (node (lf 9887797112474236461060) (lf 3375445) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413499013) (lf 140750441922736) (lf 8389500973)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 5704933395) (lf 974903)) (node (lf 119307817394313) (lf 134152566751380) (lf 8255168603) (lf 70927023611969)) (node (lf 12819095707) (lf 68723839311901) (lf 140202833862815) (lf 3359011))) (node (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 13691822212) (lf 1648386740300103726)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622125) (lf 12544200348022960848916) (lf 16980599019)) (node (lf 120407194837147) (lf 105015642841239) (lf 68725718605853) (lf 3252619)) (node (lf 53328528744465) (lf 34638576148511) (lf 106390194929469984315408416) (lf 3309873)))) (node (node (node (node (lf 4630618117) (lf 3326269) (lf 4630618117) (lf 4630618117)) (lf 8264866511433774596240) (lf 140200551866527) (lf 23891640388)) (node (node (lf 1812111379) (lf 3506535) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 5436448781) (lf 1007699)) (node (node (lf 100615985488019) (lf 105565599039546) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 999917878962176150) (lf 1139548161054703836)) (node (lf 121506840682651) (lf 94905178124558541550665754) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 1677860873) (lf 3195211) (lf 1677860873) (lf 1677860873)) (lf 3020202019) (lf 70922862583857) (lf 15906726115)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (lf 130303739076749) (lf 1712209) (lf 1859795)) (node (lf 31337759285257) (lf 1482805) (lf 123709622509781) (lf 140204578824383)) (node (lf 2080595991) (lf 68723839311931) (lf 69825498701855) (lf 3522841))) (node (node (node (lf 112709673787525) (lf 3490133) (lf 112709673787525) (lf 112709673787525)) (lf 3691307043) (lf 140750441808032) (lf 16980484331)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 14430150867) (lf 16577650871)) (node (lf 972861642219094152) (lf 1499191) (lf 14967087323) (lf 141304359002305)) (node (lf 14966841503) (lf 68723570745373) (lf 1008928926708973726) (lf 3227943))) (node (node (node (lf 1140957193) (lf 3408225) (lf 1140957193) (lf 1140957193)) (lf 32438747488291) (lf 5436399625) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 121510599237781) (lf 17114816731)) (node (lf 120409073901723) (lf 135802505322647) (lf 68725987057741) (lf 3326211)) (node (lf 88521357631641) (lf 69823216672815) (lf 123710025179345) (lf 3424565)))) (node (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 9371810785588751483038) (lf 7449665575)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055082509) (lf 7315628109) (lf 2023669)) (node (node (lf 963857191877664914) (lf 138551351017536) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691405347) (lf 1108007568553951382) (lf 70927023824991)) (node (lf 121506840682637) (lf 105015911211163) (lf 139103053717709) (lf 3358995))) (node (node (node (lf 10268778629) (lf 3342667) (lf 10268778629) (lf 10268778629)) (lf 3020201989) (lf 96716463925156082222497824) (lf 16040943787)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693907596) (lf 15101206733) (lf 16980549845)) (node (lf 84628054252200188107210760) (lf 33538661720085) (lf 123159866687700) (lf 9445881521099734106302)) (node (lf 6375596055) (lf 33539064438813) (lf 12913288357932669026334) (lf 3326235))) (node (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (lf 12282355879) (lf 696389) (lf 16980484269)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 14430134419) (lf 8389615707)) (node (lf 17044376608787) (lf 34638307581975) (lf 14967070931) (lf 17249050849)) (node (lf 35736342749209) (lf 35738356244527) (lf 1843297) (lf 3309867))) (node (node (node (lf 3288473609) (lf 3514795) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 1477224662940811272) (lf 16040960209)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 12953460909) (lf 9003002018649834406036) (lf 2072701)) (node (lf 981886983952629915) (lf 1107989974220161174) (lf 51132995575837) (lf 3482023)) (node (lf 123705863954585) (lf 106115691405487) (lf 123709890896033) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2295635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ea572c5a309fd2b8e2c6856293cf0e041bf82e713cd299656b8a650e112b861de8a0295bf1b0c1a885058d76140227ec4fd0d4a141256ec6990e162b6e3db861895b3132c292845f09da27c430b4ad78ae613aa56ac38b07ba0c7421f8ad392b62aea568c69709d52b3e18a8a8a959b03ec07b895495970c541a2496f877a25ba564c25307012b1e1c68348958b117c30b4ac38d3613aa560c70b157f29942754abd910e185a4d9c25d13652aee07f86d106c92ae6238862493f30c1417b8072911307942f747b793f222223dac9eb0f691ec645b87b08f0b1e143db47958f2a01aa55bc7f502812ad6075834e9567140c22c848095631acc350860f094a13ea557c6631535271608c8380931f0ed44c74839907212124c7c1e3088521464c788509153132c36684ed138a213c46688a8955b045428d4aab8a6207c409e4a97814e2a5a554c0c9154f15d45504aa58dda24c2550c52f15412a8e22f89d89543117c2784a9f822a0dfa54ec0c509d905260a4826c90d309741be483b90d21dce242877310752a6e03082c295330b841168294952f07340c04a9590fe1ed24abc9570f612a4e14482c0930f07fc4c34355822a0e021a5c34b0d4e0d52548c75103e226b43834a838b1a2a0a547c0c50691216e466885a951b0cb41fe83a895170f4c1a04a89814615740be4a87841e0c2c22a4a85864e0d3240dc06b07f61e64451881a8f47023403940cd800603343b388b90f452a0e26c85029503171426e851494ff07642214a7d87d21102465c8cb119a1fca17dc2fb00e520d618889e285bf023416f80728ed31da441a848494f70c5c1d8834094f322ec3b54a778db61c1a10ec8b71185086610c806d043901f603f807d088d29d6316861694e707442b085d894e3132c2864a6f8902020423e4a6d818a14cc1a1869b09d91cbe12986c70c451cb639786910e5929ae373839494d31a5434c872a94cf1b841ee870912ca1112532c8c310a722dc42947198d960fc41b247158e2a1a8438c4a6385ea09b2530c6990e11297e3e2807314bb05b420883a88f8b0a043e24a5b8dae0dfa52cc171138520de41b848494af0c741ee83968f8b103c1d347818f021f1252ac6d506fd294e20a841700e529463aa8a4f8b961b4c3a04a4d848608c2525c24304d91e1e3c3880f072d292614283ac948f037c2d186bf09ae13fa522c6f30df224ca4fec32d02da10444fe49f387fe27ca521c5b30e5529060e28a3f87520eb450ec1c9143928f617a807294771b4c4924a398d8224ba51bc41306fd28d612f840f06f528ce2a8854d0bd528c61e283b111ed28be39589a1117928b6205840d00e528ae1fe837e9453097c0394a27931613b2512c2850575288e1e283c911f928864c58346943f0cd4199800a943b0b8c0394a1b9392112250cc6c1048e0d324b4c96903211f0646087c0942f112450ac9c90691284e36a841b06fd284625584a90e1d283e360834c941b1bb43874a0b8df20eba504c6db140f193c3834a0592be1892501c6e10e11280634b870893ff214c45b87c293fb0dfc4fdc6a9075127e645388c493ef0974197838093eb102436a873e93e7100403949f19112229c42a49e584be279420289ef8d5e0e0a4f6c25d065e0dea4f5c87f118d27a616e89e7839201ca4f2c40506f51f1e3c287c68fc7229c3f149e385f201ca442c8c111092786122834c93bf197c38849dd89b213fa3bdc77b10f1276e1ea857b0321276626584ec93af172c369851893ab0f542c0870a93a71e943dcc8bb0f711f8646087e093a30cac4e7c0d1069d26a64d48850939b0bfc124826c93970c0c18688f88eff1fe43bf88890c35272649f8820938f17242b1496992d21f02447c787111e18824e2c4cb0d39270e26d80ac9383220c30d4887916e221a3ecc8a30fb126fe4d08874937b07440be49bb87e21caa4dcc13d0fff1ffc46687ac936f01ac2428795136b22ec41b49b386fa0e040e9811e9363165c27f49af8b461c4a4d6c965089121f643f887c935717a445fc8bf1353230443b49a789ae146a4d2c32b01b20d3a4c9c9931195224e45b889290131e1440449a38aea07ac2f449a1919a232a4cfc893116e23424cec1cd014e04724cdc5a30e2d26664688803916e200a4cbc8d1132b22dc42f4993919a207a3fec7850ff9264626b85148feb1fd44c7c8c10f5d263634e87091152233445e498b92e21fea4c4c5810e11261e1088072930b1e1c264898391521a724c0c30d03fa11524bfc0eb06a51e7602c82c28ef301ac3bc879c92fb15ec2f4497b87a608f41a04979840208540394977872a1c1c14e844092eb0c5c385834312e7250c46149718f02215a4b7c317068525b616182bf04560a524b3c1f112cd25ae4b2844292d32304410496788861c244b2c82112c7230445f4961898a182a4afc88312bb2334447495b903e256646687fe92af22dc4114955800601ac3b588bb0f291e460c8818b00a2058c3c8876f80061db63b7876c92a718644a8c7f9129f229c444494d862a0d0a413c785104d252e4608850929301b4037841c928f000c242876d116a20e24a2c5950e1d250e3bd87f692831b84383477780061de43bb493f91821fd249ec06b05e61e4c45c87e892770e7c15f41fb841607ec039493988be13a249bc56b0b5e17a249ac387120d23661c3838b11b1) (q (ReplayFast.packedGroup 6 0x2fe62d6872a97ef07c42214b978dde2e5a5fac4bf0c152fce18b8b9297e30fe41fb879497df07ac2214bed81ce002a5f5c2cd0e512fa62b385e897cf0c941a74be589261244278449989d612642764be383be0f842214be183be06fc09e4bdf899a15242754bdd818a2baa5edc5b3021129e653c8108836b06cc0da872a979b1b9c2db8bcc97b313b4234876a97af0644278804508b200c25eac24f06952f4e0628bc187622f025e8c0f502792f3e266856709d52f361fa872a9797116425a4bc9808a02425e3c05d12d92f161f1898e9787115c228840713f12f0657583e3177d286e57583b114352efe4e48442977b20f43fc4bbb87d60fb43be4bb98902186c416c88510592ede446861a976b1b9c1f18a4297670df41c081d31763028408f48eb83e2078c4754baf90b61eb25d6c94b09e12eae3738a4297530c941a64ba78ace15c441f4ba5897612e45d04a438d92290a5d1c65f0e292e862d885b7136d1e6e139879a973f133c07b809e973b19742464b9b899e13aa5ccc7150e26195c32e8b978de212325cac0e701aa002a5c9c0c506851ece41887b297230cac06a834e971f18c45c6c0030fbe09f25c5c09b1713059c4e98106970f2aec41b83db0b5a1d025c2c27112a9255e4ab814097071b2c1b14b818af607ac0c54b7f8d421acc27f4b7d898a1d643074b778ef221ca571c32d050a090c12e82310d560e041be8111081e01cc020830104d9228e069810d1146054451a8a0b808201ca4fdc28516c212324e3c6a10751233618a88710686230649f880091771bf42b1439f873e112c15f48b98b8a158a45bc32d0826282a45ac31906361dba459c26906f922c625784ab0a05213637e884d075122be19684130df20e9a44ec03d012105de26c86fd02ee161c4e342f785ee0c1444e48ad8d5e27ea455c5b10b661dcc3cf8982914f0cd44e148a3866a136c0858175015922764f9807302da0e92431c55d0dfa218c44dc3330759225635086b30a0121fe35386bb0a0521c618a836490cf0c541b148638dfa002c4268335075921360bc800a90971dbc424c64d107120de3688b76903b1bc45714817903a205a3f8c81d0fe11efe40e87be8f5720743d5478b903a1e2a242c871090901ae438806a800721c4001477191461dc226ac8b509a91f5e45a87d68f4f22d43d34829917620da3b5c8bb0ed51e3e45d878e8f0722e43c142279052089a0e1c82903850076414801c8fcb20a43f247d1916e1f42417c8b7105d1f3e46087ce8f2723043c94811918220422aac87f0aa9210643f8862906721fc41947c9914e1f22251c8a709451e5e45387968eeb229c3ba483d914e2252418c8a7106118ce46686328f3723343cd409f919a027a34ec8af0d391f9e458869c8fa722cc34e47d1915a1a723e7c8ab0d3918ce44d86328f932274319455590ce155226ac84909a91e8642684d48f3f212c26a44a39082128a242c83d09090b663f382d8844f1f4c113479b8f9e089a3cbc7d1044d070e3e481c2813f1e7c04f47938f42027a035c79b00d51e0e3c9806a8efb1e5c035401d8f0600723bac77d0039000e3ba80028ee31dc400144738a5211ca533c3b714cd297e1968a5e96ef149c5bb4ab18b262ac2571c4d915c52a4e32d8a928f8b0cb43e24a35865a28d238cc31d0e312dc62098b7095071afc5414a19865228624d2c6c313492c4e1728b129513066c5444b7b88121d6c22a4b7995a21c225bbc4cb01fe14325bac7a907570eac0354b73820e29e60018a790f4917362c085cc96e31b5437c8746936b12144da886a8ed71dac0014b6f807a09b25b6c8111182233a5b5c28705752da6570815d11922d9e1cb881590522052407c8cd101d27a604689e896cb04641bf4983919a260a51ec30914792d8e14283a696c31bec1d3476d82ce000c3b687ba96bf0e7c15c406580821d140ad84b1004a01925aec6d702360dfa5adc6b50e812d662ad85570e812d5e561834296ab12bc25882be96a7172c3a34b518cea1a3a5a7cabf0e112d3608a851696970cb437d8289074d2d26338873e968f129c257868e8fef01040a847cb8e521c1433386450d1d17963e5806a88e71794239850a8f971e4c45c87ca8b9b0f5406487f68a3b044c2e685178a2e1ab428e47998db61c221d5c8a30f310e961d586b507492d162ae8b4103462d0e02f8a1e9683156c2ae83a8967f01640d14b3d8cc21a3a59dc6db0e552ce60ec8452966f19c459ac6590d1d2cce0e980ac966302bc2774b2f84ea0e52596c4cb09d52cae1bf837d022228a2594c25f06f9087636d821c964f199c3944b258ab2155c28a4b23880e10140394b2192a60d0258fc419083601ca3a2c04101211d0e3a286a90e8527ae34f873c90af215c4f5870c963b1c2458dc69709d12c66265850e962f1a543498afe8fef0d0c10ec7f7043a1c2258ac0f50b5a1462589c63f05212c46121828505712c3e0b881a6961b0c5c1de83468b5f13442d7850a9617230c3824b098db61d2c395476791721d9c0014b0785920d8a42fc0f50a1d1dee2f4877b10bd2c16354869f0cba1c3a581c51b0a3a13742ec4b0185fe113a57fc34315fb262c2754afb8dc22be62bd8708907f20fc2424af786862bd63fa813895e7256c2214af1864e0d4a577c14115db1fd41a14aeb862e0ec41a14ae9862e0f7455d4ae78d5a) (ReplayFast.packedGroup 6 0x35162bd89aa9a871b6c57c4d41871a110a4e2c331138927be19383a886f727bc1bd489388e21b2429485b3112534fe26b85370d7e165462d47a3838a1e8a69ec65d0cae123269dc6fd091934e617182e7046134de1df839689c31384051856296d719645b54d3595a21c12699c75b0812113a4bfc6c312fd34c636e86470e0d34be2b585b10bd134b6129826c87070c2c17c8b2300e604441c149a7822a1b5c29c89a699cf15bc6734a8b847a193c54586990e0d34ae08881589a53056c0e381569a4f13fc27d80af08b234963bf83489a470b2c2f785e9010a07043be49458d7e2512690c5cb0da6145268fc2cd0592188a68ec76b0fd5346e11c876e9a3308f41794d178b4a197438b4d138412344a68ac3031535344e0fc80729a23081422b42df88121b54228844f16b60b7a5dfc5cb0eb21cf2097c68f0e8613142e78072825304a40978bbf0685343e3a8880112b2258c40f84431a171d441f283e70ef21e0c3f48d0b0ad215dc41f82f31a1b1b7432587069a171e0c3f487090e1a1b7436f89b70ca60bca684c1f10ea2112253ec74d14f9341e3b98d0590de170a681c64f11ed28064b1894b0ae61d445008c269a030c5436586db01fe2aec4668801100602f44b188d114ee1c2459d87290a92127c316858499ff08e41a04cfd90b6144208ec1d5023933ee36780ff0a5a11c467d850f0d360d9c62e862499f71b3c67cc861107a189267bc5cb0a2a145c35984df023a074c3a04cf583e233ce29885730bd133c634d850e937f1cac4df85e893331ca44cc836899df03ac4d84ced816a030c3b54ceb81be13f2416c617105a11f266cc6df0b5e33643844ce98ad2339e36f870899cb1c24383849f19c715a441c4ce18db62004401896311a21c242f08b3a99bf0f6c0ec844c99bb11042248c7107ca07cc4db4cdb83aa048a66cc96310b9335e41e8854989716b46254af595ea2b1a66acac70682334e06088b499a31e543be876b116a02cc1a14b5b838e072c5ad4ca9841207e45918ca895fb031457e88c911861ff44298b5695fb0314530870917261a5c57e4ccf90da22d44c14ccd87d60fb44db4ccb88b2140a532c4cb0ae62992664c4cb018a2b5a4d5c9ab0e11331e4d08b08998b092c02f829585860ae431c829492fb07944be4c2b985621da661c99f0c4d330643e847309d132fe08a8aad0a2e1aec399837e997b1e9c0824cbb8f6e1c3265cc24f001532de53b83e912d52b7e0728ade996b116430b4b5b96b60dfa659c3cd088132c63898caf8d0e1c5a656cc7b0a2132ae3e989830ffa213c45e834709de18543854ca993f2113a4dcc9b910e1329e28d851503aa028408e4b2793422c9a64acc9517ed325e40388031082234464b4b038a2e146c58186bb03ae2d723c6c249141d013e3c1878d009d26a64d484e895930c4c5644c9f8dc6327a652c4cb0a15328e23188b49943135c27d4c9f8dca26da64ec0e30a02008c0ab4c9b8b1a13fa64cc0ff0a562aec34d850c992f143434b8a428bd707ac2f54c9593920d0a615c94b09d5224e310889711262104468850b0d2e311a079c98b154103c6078800501e5278e6498c2b164607e44f1844e99270824648c30b08ad323e3778710991b15d426584eb0a16322e4a5885c991303144664c878c2e27c64f884e8990b078c2758c8390a204f2640c9830fe52ebe2868baf027931fe19489b298fb079409e4c7b9082225a63cc24d18ef09140054c75849a002a625cc4b0e7931ce07a85ad0a2d31c61f38c6f83c2110a636c3c9076e240260ac3b7182931a64c58342957f02fc2c08abf18310ba617382e90e7d255e0608a17089200444ab42e185c231a2009c0c1002605043d7893f12960d1400d8a9c98bf09041a240138022004c62f4b6386662d8a635c33502e20ea261ccabb187220da632c6cb070e03246324c69845a0a4217dc30f05f52fde3a78bf698cf14cc05f81e3071a0f1c09e8a6d0f5d31961e383e91199318e18a83e906c931861248a8494db24fc4a58a6c94570cb45154c5f944e0d1262ec83d1009316e27d84ff18b300b42374895912a12a45bf4c5789a2134c4a34c558dae04544d34c53851e08c2628c32f0662002a627c0fd01f22552626c31f06421daa59ec30909862cf261bc6fb0eb2104c36a8b488ef714c43bd8836935b26b438646778cee1cfa60ac3c9079a0f3c48088f711d230541278247186d312e333862098930c1c2294c478d9216cc3934c4588b626da621c0bf0b02308c60c4c41860e115a61fc397013630f61ca83970c5e059c3df883e987713342b68c210e1130e64208806986f2e4400548e797da239a4ecc52713b130d606a8352986714c42b98c230e0930c61928350985f0cac194800a985b149c59641db82c2076c0c54c2b96461142614c0af09d9309e2988ad692cf15cc4b34c2592c61c22611c8c310a613c2610c8c310a613a260fc4cf09d930760d881bf0bd1306e19187ce98331b841e1898887df0c7407d83ee982f19c437a873c982b0d341a5832b06522fb2602cc050899304e084813e98230edc1de8902981f0fc4394483b87360e540dc81668b0b20ec2c24c0d88122952605c1b7072d30263608712980f00dc0a04c058f3a2c8a601c1ed0ef9300634b86e90dd6126441f4bff8c6209f25fec21f0edd0fbe1f7836497f71b54192840906f9))) (q (q (ReplayFast.packedGroup 6 0x1fd409e4e4592b226846318b15962a1caa3b3c7670f11292606288e0856f001c5248dcb050a0adc12182c093f70f2448642b7800e292403082b713f5390e15f82b90c8a08cc30c4e418de638fe35f89ae9c7b1b6c521489b862a2aea15bc285000e2924199806100b212344f98a530c22226c37d81cf14be108469c82eb056e190a71dc6630cb6123271cc2dd05ee108271bc0bd03c6285a71ac711095e1c4a719c9311c631d644954e2f87e22e0a716c93f12c629841a14e2b864e0d3a524c1730dfa287c5244e29816a2e6a713c59d154a1c4a712c6b51abd388e17182b89c4308ec45a4e1f8ce21a3a70ec1730351386e18b8d969c330c342264e17861a114a70ac6570e29384e02f82c29c2301ac4524e0f88ae11441888a2c8f0f05743c34b498dea2d2269ac94b12c634d2706c3d30c9e08f4706489b8df6226a706c6e1161a25cc3854e0b85020ae2704c6fd02e60ea25b0c63916c1381e120884a9c0b0eac3d48108998f2fdc663881e99ab0f2466a4e038c9a15dc3864e019536130c0104dff8db634c453b87090c9a15a44db4cd3879224fc4b18ac70682334c6d34dfd9a82207c41089a1127e1ca434a83409bf716042658525169d107e46e837d04620b8c20f45e58bca07d23ffc7ff06c937e61ed83dd0e8237de37c891898c71b2c6314df5862a0fa40994dcb8cc2342e32c848c917705cc45d4c85817e3212241c037090504ae366812a99130e2464448bf8ea222fa5adc6d516b52f761c68bdc973f02d45cf4c538c22314a239c5730e961b6c38488bd0a46216c26586c90b66230c42984e9118e21f423944298852342a64ac6d71b9504ce1c68c94825304cc094412f8eb204ba6f3c6cd1bcd120e29a8482825714b40954d9b8a5a366a481c6c9120535e63a88d7899c31d2c67049b9871226e265bc74d196d32663688c9892cf1d444b34957871a255a6edc3871bb537ce366888e917f0f3c45f4a658a462992662c007198931fe0048c7e97a70e345e949fb866627ea57dc3c315f533d63a88cf496b7106c5ad4d158cc2345261dc6df18751e6e191879a973f0c845cf4b81879e2e020bcc6fd02f137161808dc49b831abc6e04d618d9635826afc75b1abd361e36a8d86977f1b4c5df4aad8dae2ab2629c33318a530d61958c34976b1d3c5da4a4180da29024e2c6d7138936be36b8dae9be31d845d14d3b8df634ea6f7c2e305d6190a6f6c44108920f7c0f9877c9bd72aec40487d2990b16046424de985020e9a66bc4cb08e2149422f862519ae13b26f3c52508e2132c22f861b1106222c42d883312e2143c24084ed01ea00cc05781569bcb038412683509bc70cf430d4de181662552241c4bb03de120c3d9c7b3027d377e69481229bbb0a241d64ddb87620f744664dd98cb61c4263ec0ff0a5631f2579caf310cd375e4b9870c9bab161c2c9848c9ba7118c120861a95db14b4576813c9ba314c43a8857307922bf26b6c92309ae249215ac65b0e29008602a8005005e008415982b50752024425a819702f931561ff83ad04560a42426c5210a6a14a429788e1124a3154491417982f20cd40048005091621346b683ac9b9f0ef46e783fd1231373e1e98dcd889a0bfe17f88fa9b9700f46d7800a96df0c2c5b74dc981d2002a6e3c3fd065a0df26e2c24b16dd370e36b8d569b831aec1b8851e9b7f2c8c5ae80729b7b0cb412f840f06f936ee5468d5706fd36e635d85149b6f241c1c489109b6b02fc5534d639ac6233a4d9c009136518ce13a86329b67216c2854db1839e107a6d7c4df0232147a6d6c4bb03e617ba6d5c4bb0bd936a60b881aa9b4f34c46724da588ba118c4a349038b66356c34b850a825711c422f812b0c4923761c081d306f904ae4488897129621044ec812b1631236648188d911b91c9e36d874b0e4d368e22f8d989b43143c3f3c8410fcd367e2658581017e2b026cec8411115366e367847101fe32b43104d998e162af44614d9787a608f41a34d958b16158a6c9c053034532ee2b98cbb1589364626d8c790d760d4245fc57b03d622fa58ec94b12c62c726c7c46b0061363628084ff08b215946c5ccbb0c2d362628084ff095211ba45fc5ef117e1c326c3c25f08320df26c2c6cd0d2e189463d850e93670cbc4d94869865e21a26c1c47108f904c6295874b0261352e6a58b4e9aaf029c6ab4d81844a096a6bfc6c707d619b439448db83d615d446d41318d9204c24f0c32913c104c62d981309afb0fc45d54857817e160442b84ea9aeb02fc2c08b4e9ae31bcc4f741358aca1c4a098c4cb1aea04d40988d7115ad35ee21889aa9af307c46ba4d77879a28226bac52b0ae617a443a887710b6252c538812b185935ce689844c9a971a6c6a58346999314c42d98cc91ae3322c5384d6f8ef2191c326883e9adb0b8c1484d6b90b629c26b4c3fd089d359e12f8d129abf102c615c6750e7d2fc63658bf10f2a16dc39548db985617a246cc8d911b5240e6af89031219357e1c68d5e9acb1ed409d4d6392c628226b0c31d07e20daa481c903071223726afc8d911fd35760f98435072a088c16389549ab71d3c5214d598daa1b5c49885b31249355e0e6811e9aab030401a814084f320e413c877c9aa7171c37b87409aa30a2c1184d4f82aa007c0ac4d4d8ae61c226a5c7fb128625c44618b789a9316046164d478db6) (ReplayFast.packedGroup 6 0xdec6b3832f163e148429c853b12461a54495408d856a238475486c5022a28dc48c83b10d261a4412f825d1d6a09ec0468041125e055c0ac8ea7015e0844476892b0af61d444d3884d169e248a75ac25d04be0ad44708ea90d8a045451b89190a4214e429d892312561a5474880730baa370234ac3b1056a2384349869500ea010475388ed03d603242ba84eb12e221643fd888b0f8e0d1c0c88015158a08f411c84a10f213a9e1018151197f036c067800a811b1b1415a88e11d52097c13d811500820564046808f197e2ab428b86bb09ba0dfc39d8e9b9a7a1a3a13dc1151d2201cc35d8ec484ef127400b82790ede09dc13d89b69acf0e041bd8d6718a1292e6e283011496002a675c5a319d53a5e0398b1f16b93a4658f8b2a9c4f199c2d68742924314bc29489209b9300ec0ad4d5d83c235726b3c03f1a9e055c4f4802b04d930462b2857b09fe2c5e06f88ec92531b1c49442df9ace0b7c49742b5962e0ad419b8db70d8e24c41c6891d08120c342274b17856a0e3448e89798d8e247e3ad8930922731445b2800a856b0ad458b86c70d8a24c43ae8ea90b961b3c48884090e821ad46c38dbf12f20c2c5bd42b5856a1a4c34a891312463abc5c94913962e1b1c49884e31d6924366a9848c8d63035c6e442b5962e1ac448683c9056a244a358c6c712621b141ab86b0856b1b1c4988755123a24441e383c507621b4447688fb123224942ce8e27056a399c2e586a50cc622ec24646b18d62247a5e4c3371d4d247e48e83c9123d27ee1e383b111d1247e765891c85bf1d5c37682de922f070440d46b1866e1ac435086b30dda1be44fd891f1822245a58bcbc91d821b144958923018a14c475e86cf12223a4448e8e97162e15cc2ba892f11da1d5c4f14e918d9e244475485071d822f2449180c5125614c475e86910d2a37447658b93162e1fcc3fd85750ace203c54a8e9b1d9a0f6c2098919072e06dc7484ecd92562f2449185310d2a3b040628ebd0d9e24446e88ecb17261fec54a8e9b01ea3aa409286c50a8a146c35d837e9d9724bc1e383c5076223b447d891908260cb45a582b714be31ac1d48301001605cc125848d0cc61e7274bcd67125e1d5c16f4dcf8b4a12325e4cbc91d821b3c4888d33861a34ca6b3c3d51b9e3a5c6b388ec9d9315a4425495192a21872763c7530e25304e209832d07092f263488695123a24ac0f88bc907921d4475485070d9e14d476380c101663b241a0897b0472000c3b8876f0fde1ea46d388c9104e1e1468484430596304a764c92b1d52141c76380b30a6a1d441e481f10d221fec4a18a951046230c68484430e0e1c24165849f0ad2369c698864f0f4e20fc3f88c1385e6019c01b8c129d8f14d43a883c903e21b1c348869506862bbc3f987fb128600dc4078a951046230c09e8d0908861c1c3848af9037a0b2c24f8569103626dc748862f07353b162ea85189d531b344924bc99d8224bc3a98bc9017a3aa44764bc9925624bc76086ed0d9a2494271891d0d7e35b476287530d8a1b3c4888eb10a6a0c3c0f881250d2a0d0c57787fb00662a543c0887d027a03d428f85ad0ba234f450685651d1e168c2f38191043212dc5e44ec5925e1bb41e383c5076223b474788fb12321c5c331865b091a174445d4ec3834e06ac0e3808904353b0636389309d7f12dc3474ebd8d261a5437686f9125e24642b983bd15fd3aee338848c9d73002c751c5a11d453ade35f87131c6a16342464a37865a28da754c6bf1d513ad649186c50d9a24946b685cb0a6e1452759c5890919291668d8da693f70f241d889fb1236291419686bc9d632c7c3a0873f0baa27d633a807285bf0b7c4fa4ca999522f0a757c98b1d553ab612983db06f524a6366892892271b3c4894eab8a663a0a487c6cf0d9a243a754c6ed135d047608e851495f31a443a88af89d4f24641d88c11123d27ee4fd8912921b1b3c4864ea580c20ae45aa802b035923e6511891f07a623e2751c0e908d613f2750cb4109193a7e22c84fc949b3714526800a9d3b08e44254e9b818a0e345554e998c9a161274bc3c9077a24746e3891897a32a545e8402d89f600b427f4c598b1a167c2464a1189f613fc5088c58843b08741a04e958b163a4e26e88ba9d23026c0b389d302113a3e49188ed0b4624ba249c5e9092617b2746c7a702113a2e491892f11f61afc744c6f31d0f197c38b4e8187c63a02742c3c9078e0ec449788ed1c822462741c45f15393a061d88442992f16cc64b4e7f88b613a254fc6d7065a2a7a73ec0b301821dda73dc0ff191139e6238850a86cf08841b34e7781ce39d602f81aa99c71dbc6714c5598aa0ea26e1c37d1b860dea739c6c101ba2f9a26dc4db001539c626585b311b539be07a8510956b1b0c55a4e6d8d66147a735c10d070139a636b8a9e9ccf167438a4e6584922bc25f7c3c717dd398e45a877c9cc307cc3bc4e138496384a72fc24b004a0b0a717c2490695337e18e8e2e948716cc5218cdf0bd133de3698cf6940b11c45028ac486d30f241b44e5d85e226da5c1c387062a0fa45c14e5b90520bbc178879495ab078c56a4e598b4a395e2c8848c9cab0c541c383409ca723746de80729ca30f342b989ac9c9f0f346598965141139360de813c9c9727244a643698e9a29da1b0c3690d2a0d82724c3c908e5391e46787288feb)) (q (ReplayFast.packedGroup 6 0x9b20c2c18512550a7673f829c8fab1dac3ea825a8e4f26843934185830a1f6c08681470f111f6e3ed81848fdf39cc7748473125d1f6e19287db0a7e1b0c072834e8fb71b5c4fb8ef5187e1e2663c834a830b061448e472790b6257428586970e563ab43124629807e036c76a429d83ee01ca0c2c5210e9e0a7448389230a72249423885b3030a03d4288885d10b626544b1887511a22ed448c815f11da3bac3b2892f1d0a1b6c53b879916121c9c6bf849f0ad20fb46d5415f88e216cc288899511a2057a0c2c9230a7224942d984710e9e14840c28765125e3a1436d8ef111da070c46b88cf11aa20544b1884114ee1e6428885af0a16127c34d856b12320f8c605456b81be39fc51a8a591e12104403941c381be16cc5da8b091e1624620c2c9230a722494238852106ae04944d788ed020a000448c4105878e07ac2d984710e9e1b9c1f18bb5062e26fc46b88d511a615e42b58827102a210443e883d088a0e5c28881e902c2026c0824001878e07ac2d984710e9e0d5c092832d030a235c46a88d3104e1ff4419884110fa20f428885af0a1607a42f484930d36134c2b28001088a0fb465e40018d7e11c41ab8125020a01a444986690001041608287a50f5220a41d58669059218a20c2c32d0b6611c43a78357024a057c0c283db07da0fac1bd825303861ea41d581e910ea1da64ae8624838711c408284d319f2142a0c2c3c703d61afc2d984710e9e0d5c3958a690e5a240c37186e50cda2194430885b104e1ff4418883d10ea11140f485e909261594000c4850ed21fbc3ed878905e61894000825b015e08d41a3400186ae1894129825b0702000435680391565057e0f585b308e21d3c288886510b621d469781e90bd2124c0af83ed13a5057e3fe8827078e1cac534872d088a1b8c3368485136e20e43f781c302be0bcc0c28347046a08ec3b749d387d626dc64f8669188d26be2d9852106ae04940c189af12321b9c1f18bb5062e0ec446b88d5102a21041cb85110b5e026c0db816713a604126d5c669136e07cc6d54f0b87b62964784ce7f13da28a40fb8f10935f168c35f86f3195e26ba73fc0410406054214ec74f0a420a74483892f07921b6c2b984730f32249445e88c3118e1b5c08a89a110a621f46d68f0916122fe473f8f149e130f6c1f18a9f12313b560a8869583ee1a5261fc331187d28a6514837a853b138c29f81150dae148414e8f090d760cb428f85ad120e23b448c83e31da93c26271829d1e2602bc29f81150dae1d3c290837f07020f6c129890711da3c2c0f585751daa16b428f84c909d6213c42c885312ba26843e38879032217bc6d68f0897f3132434b8bf90a3d3c4e14e84e30a7e045436b85211e2e1aec198832f065a147c2d68f130aea23b278bc29d09c614fc08a86d70e9e14841bf8381187e0f6c129825d120e002c4768f0b007e07ac2ba80c902a2279c03a8ed50b5a147c26484eb109e2164429895d13421f1c43c81910bde3c2624b8f091e2b1d3c3948d7f174319a45d04f098e46188a76ac57503d61d3c4df86971da90a76271853f022a0a7406780db18a21b5c1c08ee184ba002a14ec4e30a7e045436b8f091dc20c4c35d8331065e0cb428f85ad0e9e002c48c803f0dce0f8c0a88ea70e5607640fb88d7119e01cc4138815110a097c222839505da09b4119824b11f60a7430c4f138e9e002c48c803f0dce0f8c0a881d9137d3c2608a86d71dc21aec198832f065a147c0058a3114e600fc02f8151035607dc7844ee1822a1b5c1c08ee1187e0974788c1511e1f00fc00549f188be27c430d4e478cd21f3c7234ee78b023b9a786cc8114f53bc61e4874f1de1264e48c8bb513263a025abc93f12962d5a785c3c711d93bae775853e997b32f45dd4f098b221762783c69f0d523a1a781c6f307523c0c1d381730d3e0a3c782cd1709192cfe0b88b3f00e53c0e1c2822d074d3c061e388e29dff16440d34d4583d60f3c6a24b2d8aea032459641e983d236aa637c3ed18dd3bf62d98ca49df70c6c0824a238bb2147a484ca2312120f344794a31946224041d988f29abb35742204ef983c217a2636cc6d1792242277bc6c1069d3bd606880e100153bce37987109dd339cc49780dd079a0edc5f3834b11f62464350824f1dd137ee36d8dfa9de307ac6a34cc18996233c46a894b10823302770c14b1dc13bbe5a58c591d153bb6483892309963b52775c5a30d7e0cb43798a5d0e2e176c69e84d911753ba615b8a5f0016080c02c817103452966196810d14b13b9e06486db0b9a1a6c5a74ee5835a00c42d2846c9dc734f438b4ee18406279a61fc4df023202b45398dae9817302c61f4edf8d860d441268d889da327841a78ed106993b7606c80ed00153b6e0b880ac9db3120453780389daf00fc1364ed58192236a4bcc05b03590ad625b847c811b0ad4362808d11c225e475486c70d9e24c44888409022a0dfc1bd86b50e820ba42ea8a8700e53b4e0888a129da300ac005497992f20232767c3d511d93b3656d87069d971bdc2e887469d8b1be463544a98952169a75ec04102b13ad610781fd00e528ae08a8a2a9b97372c47d4d4d8dee174439e408d811a1b3c4884a0b9cb223b2452c15502b6044c5054695840601ca001c003114909ee34887511a99023676082b50d8a238448e8ea9022a28dc48c808d0702) (ReplayFast.packedGroup 6 0x256419f893f103e253463880b916e5178607a845f070e0fa42908cc1024a094c5318c65129a1fcc3fd8943134225c44118aa109da110c2f086970e5531961c383e9062a02e43bb87710f52041c2db8c7103c226a441184e7174e1b8c3e84b1b848208e422f8cc107d20e1c290887110022564401894b103e234419f88cd18e2110422180b903e61dbc3be82cd0e5a2c6c394433f9006234440088851296090411c845f0a42330419f8bcf154213b42b88697099e1ca43b78a7510712abe0f58e74853b141c793838707d23cac18a8cc103862abc07a8c651706200449f894b068a29ec55480af123223b415b8c77001600fc125805f0aba0a740184c6581ea117c1c38521024a094c5318e550ff6250c4b8882318e2110422182c903e63bda531c3c7076223b448c82b718ee002c01f824b01b6298a557c38707d20c54632887111da200449f834514f602bc48c82b718ee002c01f824b00be1574018814b053b0a7423682f5155d298e2ae8a6305393cb676d85ee9e57248c7938cc111f62474795853e92ab0f141c387f3103e253472a8441019608d417882ef12a93cae28383c5070e0fa42908125047a117c72a87f30ff6250c4ac89711046318c5c18c7108820bc41648ef787561ea40838ef7017213b258dc5e116353ca6049800a9e4f070c4884f259b723792791c10f0a2d382e17a8e0a9e4307ac1e584429e3f178464f872a962b25644d08b1510e131ce639872a9e3b176428b4e57874e395c1d64e4587d2391278dc1eb079e110a78bc6bf1e2e13fa78cc4d91a793c5e26c8ee29e2725644d0836518e62cea788c1eb0e9e15ec69d4f0991fa0edc47b4eff992e21c277bc4cb099e041a5cdc0b917353bc642784e8935326fc2f486971351395e0e7817c97ab03845ea4d7b8226145a63bc6f3019e0cd40b88c6b075a0a241408c770346069c0308e56984b0cd40b88ddd091910ee36d874f0876109c6bd443b8db61d3c59d89bf119e10ec6124eed899e2bfa772c05f15253b6e042893c9dab209c2234a25848e289273ac923120e0f1c0648e4b9c96110a737c1f305e2111a65cc3b7079a246447d8af1056e32e2730c0db1ce936e63578db89383033c4e04d3b879e34ea729c0c9129937ee0f08e609a7725ac3cc4029805211ba4e0c335138134a61938ef69383043c4e04cc18e9e247265ec335138131de0e48420982305cc77f4b038b6615cc6608e3c95cb020c69d455d80be3b92254c05f035a068c018855d0951273e22f861a9383137c76d499580be30ba490cd89005e14023f7c019044203322b5c6e11dd9070e0008930830b08f41a4415f864a24840e187ee800324740008325030a057c2b58921807e03943618351048a136c6c4456b80020c940c289210d3e273c36b869f125615ac492492182be01040008325030a2484068810d13ce0552490c18502be2c0c000892b008200fc1928921124a2654005825d1ca5057e0008325030a070c0af87ef81ca1b0c1a88de518ed15ae2b585b30e9e0c9463c89230fde23b41a884cb015e236a2b5c5231245057e0c2800102be24ac36b89c112421d3c2d984710ad61c9c057884f1546248a4e0c6d71249057e49581851606057c00041c381a204340ab415f924a16cc0af856b01a2270407a8111195a0bec0e149c193ee002a2b5cd2902ae0bec07a810d195a070e1298c7904d9057e070824d1a52055c17d80f51cde09b2082c25315650006495891d00020614483892f1daa24942d9810511da14a477841058a5224bc08280f51c92248c2d983c90e9e070c34f86ad18221e6445e885b02bd070e497810501ea392449180df0b661d3c0e1815b007e01046288b2b08e20f6c28889971c79070e4978105022203d42d9820300e636f448c8bb511aa21040afc4710a21041672489230e9e04140e1856b0d3e1ab446789191822258c570410581be055c0aa8e7f007e31444f34001923a0614000869f0d7e241c0828b031e11041635f869f0d4e1a8476a89251246148c4ca8de71b7a3c42000c74f13821b5c5728907124a23b46ac8cbd06ae0494426810502be000448c4ae593821ab40c28ae51bf53c2e389871116c239626fdc6d70e9e06144838921124a248c6ac847108be379c2658727047a213c47d84e90aca3c1a572c0df15c933ae071800a997b248c2918cbc938306141ab81251606241c4e08f091e1624924e0c1851606241c789818519d611646fd874f124a23ec42684710b6608f439389c09e27241c4908925124626546f3832d1b7a1bcc788c233047a297417d88fb00e63c3632f879c9e173c2c48c88ed109a0412785c8ed109a057c000c0f500013c263a78921124a16cc65e49959246265448c4eed862e3c32775c699164139be1298cac8e4f216c7378726995b2ae4294847119593ba6221881f1042268449f8a69068137ee06f865f1bf51fbe19280dd0fde39cc4924937892624dc4db4ed58dae2c0e08a8b029d5b087c13e4e738dae04540ab81550116279a6fdc6bf0b462dfc38b4dab8de61afc35e4d3b810a17b265eceed11d92fa62d88be8991b1f444094c478d762ab251fcd3b147d06160c28930987f134c04a850e9567090c51e826c94b30c040394a358e9a37ea4e9c0c9191909a61348150935f0ed41d888e4932b2ed423888d510823bf2449c03f0c520bd412587db84be)))) (q (q (q (ReplayFast.packedGroup 6 0x248c298874f018a07c41c68b75109e216442989a1104e1ff43c2887915960d1455581411aba17bc2f48699063602042d981090f4e2eec5cdcf1f0e512dd60628aa08f571eac6ad872902120b345ba47ab8ae21b8c64f8ba7059a1eac5ed872c853b357414e4b898dca16c43954abd98e22af2065c0cb12612bae06e834a957b396c66e4aaf92f6193c6eb4a7f98e2040c2da8cfd103d29ce05c8c691195298e3bf8e54948f193c65b4a27870e1b6c3a683e912b2268448188710a122cea4d4cb6d14d524de1c3874d0db60c541e483e91c8e240c3f988bd1caa25341b48799003202e42b6884b04421f4c4048b8292070c544c140cb819624aa3f7c32b01a20d4226cc6bf09b2326a065c0cb1239041e3bb87a08197032c0e181068bc313fc19fc6c31b2107a67158c1483870394361834b134a278463a4107820e032c0e1876503d2241c3a784e3024a24441f48387125e3a144928f111c7a235c3fe8809120639520f4c9070196070c083876503d21d3c48883e9062a0e1c19f892f1e260e1c1f4874f103e22f453e8c6f088607cc6708b83059237fa19fc7651d0907a648381e9070e24420f4c5390a421d3c271812512220fa418a8e85125e24947888e3d1dfe235c08087fd101239541a187ef1705041e08380cb0d7e304448341078bc2041c2948924820f0cfc0f48f27070e0fa4065874f024a291c47681eb17de2bcc40f882112b224fc63180f509ae141c1c386bf1caa253411080af016e031c27f876b0b1a1e9408381af1e39240e5c18c63135225322f0c33f03d23c9c1c383e90e9e032c49b89250b66289c0f58bef15e6207c42d89a10bc2240a513c6ff09c623b474780df16fe3c5a49bc38707d21afc3a781250a0e135c52388ed03d62bcc1c3874f07d22fbc40f895918c6209443e8821127e39544a68221003202bc05b876b09fe1e942b28d5d020d0cfe49b80ca83d3032c79385210a7224dc492833f0e9e0e1c1f48eff020616cc0f4433f9e4e1d3c1c383e90a42032c2718539126e249477f81010b660c5435f86ff11da3a3c06f8a27067e2462513c6ff0de63a2c38b823d1a7a298c77449a9812a1fba49bc6bf0dfe138c1e383c507623a3c47d8e891231032e0658922921326a422247f1821e230a2aec2370ed5043e443861c8197032c0e1810f123912a635086a70d460a145b183ad1a72073c210410f922233043f8810f125e24944c28e4912a9043e48883e919820494283892f11da15cc0878955062a0e1c1e4855d0f32087449b88c9046600fc06d84a9104e29fa087c909021d1fc61f48183144e24bc3f883cf0492350c1a588c3015e214c5534a27925e23ec1e78d431383230c22f864f1579261649788fb124a0f342394955920e09241a5878781ba23b2087c8ed120e0fa406e834b049a304449788fb18f230bc35286db079a27040878d77123202b445e831d0f0d15761c38cc1179224bc36d85730e1224642ae88bc92130e1c18a8337121224bc2b9821d047a23ea49bc9c1056e002a0f4c1eb17de2bcc40f8825134221f46ad872d03d21b8c16a8936867f2ed419f88d70482209c3fe881517e1032e491891d18ca032a3f8c935155e23b2065c0cb120d11b603485b70fe10a762238ef70bdd032e793893507d233040e18315155e23b414e89250a46132c77f81010206255447d80cb144e1fcc40f846d130a2462513c5230b663c9c1f48cc1144d255629185b307d22554513c95910b626845c18efd0bc3187c396429d8a5e0a722aec3b10dce0c541f48959101e26846318397179a1cac04d855117110a767938cc107d224d455788ed062a0a740e181251dda23ec2ae85650bc21fcc40f8e7508da246457584e7017226163738c8d17e111b615b8c77001600fc12580db00be00c468a846c8bc33c1c49a81c312b2318c07a85e10dce246415b8c771309032e0658469144e39d24c2c00b1cc229cc28b45e1862a2614722455d8a0e330449a83151daa178440f884f10ea2e6c6ae855d126a318c60e8b829abb16dc77c4bf18dce0ec47408d5d14f5157640188d1100220445cd8935062a3b5447d83e9155e23b422f8aa11b5a13a405786970e561ca42d68517021e3c7c0ec855d0016087c15b876b0ede24645f883b1072a0b1c6f6455d807e092c2ae4f1f888e26a62f782cd1db5178649a83151daa141c66083e912b2318c5c185e110ee252c5cd8c1d0b6e078422f89a8983b049408387a504ae1daa2f0c959170624d463189a1062a3b546608125183a178276ac0cb08d239d44c584f0983b24d44ac8c63198230745c188fb07d22abc4768315012602e45cd8dfb10b20ec43fe891915960adc119800b007e036c2ae81d90bde3b5477bc2c91db5178628382570bc13bb6283893507d233041e2823d1caa1fcc3fd894312b226844b8882318c611042218c711dda0bc417780b9099e2e6c24c8f1e9ddb110463882f105de2dd40834dfb81723bb23f8cba70fe237ec2238ae505e539d60658c5e853b0a744838c658d82304260fcc2f06a130464f08ef516e70d2c1a7832b18f12c6e36080dd17221e2214ec29d1245298e0ec8c10853b0a7448e48cb8172307a2f0c7770ee21dac3d4810700d2019c60e8bf10dc62e9a14ec29d0a7d0cfe53d88cb17690a76793838707d23cac66081c3024a141c14e823904822c6c2f08b831002) (ReplayFast.packedGroup 6 0xc945ae887d1b7a01cc03a810e8f970f8c1f483db11c224bc47d8919122209241938c6106961a7c35080af06fe21a44f780f5172a057455588ed17021f043d746798cf223844c7892e8cf31d3c470853103e224bc36d857312ce34ec1db88fb123223b4124867910ea220443b89a1104e258c39484470e0a199c176864515361a3c3ce84c68cf323ec3a785730db617bc25b83030f96235c46789630e0a191434782bb05120a0433c47cb8db6207c41089a112c61f2a087c5730db62fa42f7810f136e191c585c45f0fe21c12087c64d021e2c2a4c7c6db079a259a46bc74f1aba2e6a46acb5509622d1c172896c8093012449548d38aea02fc1f1874f0f1a263a445c8dd10f70bec1364847864a0d44126824518f2244c08c84df138a02b41738db08f2f15d405f874f1e421e36412887d03e21d3c29885ef1042208c4a587b10a62050423d84f08dc7003c027404980920f8c1f483db17b6244448c8d71064a1b0469480a31da10a86192878c80932ed40f885310e9e2f6c36082a111da02fc2ba86e307162444192878d1da223ec04983cb168224944e282530092235c46788d511a6209c3e3894b10fa11140c884eb1aba0bbc178804b05361a6c3ca87970ed501261e585750e9e211c2228821104a1f044a5887d032213c456889a3093a012478a4847879615d43a782f1108e220443b87c7129606442788ad1093a3c544df48478e9e268c2d68dae8dc70a844768575176a02fc0f885310e9e1b8c4238f208dc70a844768575176a02fc0f885310e9e1b8c423c821104620944a587b110fa211a371c2a1176a2f6c476874f178a2464193845b8f1a23ea150cbdb0d822ed4150838b172224441928ed085432ed45ed86c10542159422d88fb0dc6235c4138bf707662464372c6f319611b8e5ed82a10aca116c5da80cb11f615943a781f10a621b0422f85450dc61cac6ad85ad124a145c372882317ee0ecc48c88178de62f2477146e581ea15943d8813d015e139c76187d1014e0c4c76846e38d821b6434b86e70e2e24643228d3d064e18740bc888b18f225c4614835288b71b041248e871a2a2e5a1ecc45f10590a865da874f03e214c45ed82a111ae233c46a8827129621f45fb84470bd217bc2d989250b5a1b0437286e311f50a8e63c835285432ed43a781f10a622f6c1ec888110ee21ec413894b17ee111c37288fb05420a8c7378817137e2fac25c845b09450f663a78bb503e214c45ed86c100fa17a42f78dad09720f64410894b17d73c5440bc69712711b9636082490606197c1618aa100be02bc60f43d98e9e07c42f485b3124a17bc25c85ad03061bfc5fb844707b21b8e1d982ef12322e943798bc90c563c12248cbeb12790f663a78d5d1e3e1ca437386e30dca0f6440b883e821f124424a810e97b701f44834bc98b223a4a5dac0cb11c12d063a78e70908f13c42f7847b02811e2e3c58846960f1bcc389407d80fa2472563cd0d1cb9297e45a84d51305285e11c8241109622d405981328f57160469d430994be0c243ce466b899e260a2b8ce350689159e5c98e21151d11b632d8289057511a62c88e1c868b2d042d4407d924601f4065892b11c20e346e8892e853b132c4c1407d81962384495892303e203143a78bd312320a742b285750ae2159c476807d068a08cc11e88fb08d237d448844698de624ac3a781f1071a11b452f83db1792110c09985ad103e2684534434592561d3c0f88bd312321bcc4768531018a0e345638a170ff61fe44a18a950fc6208c555814118de2fdc07a807f07b60fa41f58c6b122226dc196846d1e060e9c47d800b04de1924006804f056101f606588e1124624ac3a781f1053a14c4062838d078a0d141f48315137203ec07b8469159639d411c87770ede2e9c335877d0f561eb440f807d02811eae37189a10cd21ca2335c6e307d219ac39488d7104e2024583844688d30fa43f987fb1286256454a882306c6050422382c900fa24f21a2c0cb11c2248c495874f03e22f4c48c86f3053a15d447683c511f6244452f834504660c04786434581962384491892b0e9e07c45e98919053a15942ba88ed078a23ec488846d07b61bcc52f8075018a0e34234884f10b2268441387fd0f0a111c1a28aab063629a42db87aa88db1bcc52f8e870d4e297415b8c6b16960ea41d3800b02e612343318a3d1c0111a64958923053a15d447683c511f6032c470874f03e22f4c48c86f31222297c03a8531018a0e3423687ad0f5e1ec44d0893f10460d1422386990d3629a43948a9d0b6e0b342348e6288db24ac491829d078a032c470874f03e22f4c48c8531018a0e342368bb5068911b649580cb11c22aac2ba88ed11f61bcc4888a5f00ea0adc3a781f10fe6250c4d08823088e11b42d685b717921eac1258f2888db07c43a789431046111c3fd887d0fe626842b385710a621cac39686e3059a11b44db4bb58d363a0a14ec0cb11c224ac49185310e9e03140f8838d053a2d5c41087af10ee31bc5fb8449155617a41f48d230b661e9c0848b75863637ea14ec0cb11c2248c495874f03e22f4c48c86f30a620e341e383c511da23ec5da823316ea213c42c885312b2209c43c85e90b5a2f2452f891107d20a745c14bc98de601641808a930f3a39643318e87091a1a9445d4b75819623845ba892a976b0f1406588e11256)) (q (ReplayFast.packedGroup 6 0x3840a289110e9a24bc49a833d98ca238219dcd3d091a0ce62cc870e828b03843c687490e9a24bc0a2890711c2117c19c833d0676186c441894f10b61a74492853b16811a7626582290e3e1a7219cc0e10f1a1d243a6892f028a241c47087211682249423883390a4a2a8c38e888f109d1c8607088e10f1a148429d892508e22a8c427885b12ba0e3e11487210c410516360810b973216642c4848d1a7a323a082c98702b60554020810b00e503861c780e111c2041449a8910820b20343c686db1222117c4e088fb04922bac47689890b0222f446189591342214c39585ad15362d5449285171b723c8c07a81131662145434f8c611e4a0d4448c800b028a04146b04b318d4a1324598835096ab132c2928a349537148429d8a35099624924e0c9c11aed1f66020815a871f0e3c470878d120e2a6c5a089250a4a11c45cd8525071e1f6254dc38f120e23843c685210a7624942388b9b071e1e34470853b124a14843ecc90716aa1ea623884cb06ae25744d08983153618946bf83190f521f6412d4b9b96aa1c8e4ae87230e4d2d56427888308be378c5514ac992ba189456489828673149422f833896831b5c08a8aad1ace27dc26f800b04be261c6a74a9b89960d5c42d872713062c642dd8efa8673379c19e8339115129a61278247001528d62c08c2113111c8e3918620871f0e3c470880d98ca24ba1c7c6db066e23841ab80e10f1a0e3c4068a35131235dc4aac95511f528d636d88bd118626844438b3b0e522b142d686690c9a283c24285b91249283e29d8b4c937f1c1c4ccc8c3110e2b124c7c24915d526261e78988901715f441442298996149473c41758ada1c22070c3e9122208a41f180e112320f6c3c6832d11c22a7c492817506fa0dec34f86a901ea241c405892e930b0dec086891915c6263c43dc24b0015202e2928471163221744a5875f1e1623b40648aa282eb0f6c1f18919153e24943c68253101611c4292825f130e09741298175001600fc0a880f519f22c62405c0af19ad08a61f4891107c6246421383db11c2202c119822906f6043443d800b15c61e5a43dc23304961e5e47a88fa8453202c47083e312320f6c19684270f1a08a412f826304c2261c3cb815102ea0de40058b2b004e131444e480b91c20f8c48c83db153e2494265832d0db6109c1f683eb07d21e344c2887b04ba097c4c381750016003401f815102b603d41bc85211656202c03a8bbb08e222d46d0487b92320cb41be837b0d560434088887b007e01040058d5100e5263e1bd8111021a24645718a3d1dae002a405c3db101505d6196810d06fe05443568041015a05d40394985930a24623cbc0af04ba32fc54f87971249261654f8925131e26141bd498f815e263c0678796931f097400580db131d265e2c088ec931f02bc3cbca3511d9189e2928471163231ec31340e181c20fa448840e191c20f6c3cb8c7911c20d2c1ed80e101a2002c12e89ed130b04440a2887a92132cac020821102b5202e1c78b2b101601d41d541698aa6133c0b448f59412193c56d48e78222051455948d78f2e31e2469c797064a0d341a5869f0d4203841be83a7045a002a3cbc325021a274434f837e8f1b0124495444783da1e52184c81f12b2203c605871880931c6c21284e300fa241c02482330696111c184892f0d8223b44f08b948c2b0c7448c4447815e24243a781f100920c2430a88d70aea1e5c176878d088d1e5e4848615084a1c6c06580490612235c46987970306138c49786c10466246447d86f31d0e197c1508e5f05860aec07784b100c60a04051806d084235c246bc233125e0e2c3608ba912211f2e5d687ae8e5f2fb4477461580920c241f18233125e24642dbc327141d0c26212871b09c601f4184890688772e5447643098db601241198309121210ec7888967131e0edc1a5855d923212a647d87cb11d910ee119843b0d421a7c353874f0a6215cc38d842507b60fa42ae83cd079e0d2c05785b70752028c254837f01ea2aac3d7894b1a6a185427845b787c62462254c8e7095223d22aec3e907b607c436d874f0f3226ac48888bd0e4a0df44ae872e88771b6c46b43098dfe15cc024874f121214c41c5843b122216dc1928d59130a15741e683b7061224622aec53103e215cc36d874f0f3222f446488c3118e2684413885310fa1ca42228e290bde0b340428edb0f2a08fc2ae498587b6109c392837d0f32094c45e895d0c452426212871b1769235e46b8967150a305246bc3e3150a2462024c71b084a138c024476585920b344cc4679932e29a2087c4df02321462024c74f009201f406589070cf2043c1ed83e90862109c4708531125e244436d857313560c943cc87251ab222f41be895d04a6188a087c74f0eca2ed429881f1125e1b6c2b983cd137e1e642db88c9118e209c43e844505de0bc408747658e9e2ed429881f1071624bc48886db0ae626fc2db83090eca2462184c5310e9e24bc2b981f10db626fc2db88fb049231841a586a1015e0c2441088cf0e521f2c47683cf088a0b3443b8f2c8f970adc5ca4309925e15cc2988a011a6a0f3c322830911d91d961db8799117a232446389a1104e21f448487288cf3032c03e80490eca241c3a7867907b60fa41f183ed07d61f2c14b88e10a6207c449786db0ae60f343cc89ab1222261448c88c71ab2) (ReplayFast.packedGroup 6 0x399a01cc03911c200044918907011a1c6c21280cb08be2d044928de70a4a11c41c78241047220ac4278ed911961d9a01cc8e10002248c483808d0e36109406585210a76249422f8471071e20ac4278883090229bc4658dd30c3600e411c8766871f11c4046885b12ba0e3c238808d0e461ea2422c923108a24440008907011a1c6c21288e1019624dc26589250a76133c266831507d21b6c1e4874d01c23c4c22f89bf0fe6298c3238e751d392116491884511c21b6c000890707921d3404680e10e361094065845f137e2d0432389251bce1494120823914e630ec425484591c21b6c000890707921d34491808d0e36109406585df0a4214ec492845f137e1ea42388c3b0c9a191c415847d14de20a442248d399861ca23ebc9c91ca9096e12d88388fa71d341e486db0bfe1e642b283690c9a34c418b808d19ce20e43eb88d31106374c4aa82391096315c0b18b670fa5255644187f3161a186c0578e9e91a7203c4ae89a1072a2ae46bf8d808bff0c5c04688bd1186203c4ae89a11306221c1ca8ab91afe134c6e982250fa9178601f80e302b513660718dc883d313642ca875f1a7a2dfc4a241dd9c761c5a000c33703ba1c6c212800111c2248c48886c301ca1b2c065853d03d224bc2ca85e083d3238419b81dd1246000448886cb07d21b0c38d8425019614f4072833f09fe15940f486db0e9a057c0ad870903b218042ff88bd119226844138729088a199c176868f0c8a36320afc03f1b11000619b81dd0e361094470892302be14e429e89290001138669e870e847f127c61e41dd8d8e241c0ee874d047d077648381dd047f08fc49741dd89c2244447088d303ba255251ac58b09191eae5d68a6883bb1b6c20f83cf0f5626240ee81e7117a23244d088271afe29f44e0893c945f193430b44e1920e1e34270892f141f1b0408544e191c2234c48384e112ab27044aa44e191c2283c49286db09c1283e36d83250f1a14ec73980dd11da283c4c485ad145d234e1f1891907d20f6c48388e111a62442270c4cb0a4a117c51a4421866a05c463583ad05c60a240fd842103522eb40eb806109c212326adc1b7013638126a8c8fb095239923ffc38b0ffe30826a7c9e117222e543c44d4d8d822e4476845e58b8a2f220dac119197906c62f281b1036a1a641b24c1d997e3072232c46509e1350e06483c7129915562668554958f0bbc5634d0187123402669c75119a500862438020803b02ec00e47ab8e9a1eaa66bc74b1a8515ae046856a95e70e1c5794a8b87a62a2a46bc3cd11ad274e04689d2940b1b345024b2d871a335a291c5231659351e36a8e9094571b5c5154ac7879a2b1a680cc9f1a01334e1c68cd29a8b0e346fe402180da0082655c08d195533663688dea803b118c00e4903811a240a53fc6d114fd2fe62b48cd88d271a4c5fc4d4387aa351a69dc6f31e150b7e36a82de9a6b1d447284a118d7e2842579c08d15e533561c68cd491af0f3c46b488f8e9a223a313c6cd0c4d2abe1e98aae8dc701dc3714a278d92289a691c3d51dcd274e29189d2995b1b346564cfd8ea23512489c6d7122533e636a8eb099c31d347274cd7878e38da664c6c9199126e604689b8919b02344664a73863629ca660c7511e3532c63a58d42993f1b4473d4ad5876a2b5264dc08d1bb5323e3668cd6991b1d6c7074c89811a32220b5c33102d508a6366822894bb0cb452e4ab98d9a2ae2641c6ed1d8d31ee37983a895f30f3c57c4c778e9a35da637c38d1ba131b63a58e3c98c70e1c63147f7841e1fda438c08d10e1219e04688668a3b14ec28e410f8dae043a634c6d31d95304e3698d4c946f1b5460944ad8daa28da014c4ad005102e605c8c2986360d0a612c11b00e530860f180bf0279307e15b858b0b362cc4246800b0512017c1d682b9039e38e2390c2b71c120e9c63582810512002c0fd848d00be1c824c7c8fb095238ba46bc425076e31b4784898f11d1234e46b88d2983b06b460ac05f00152e0e2be864d0e090d5636b835489cb14cc18a83e9018a107c3a686db07922bf44a68c890fe61fec09489591342240c4198b830e52139430f8480954714944a6898b1545300e6418aa28c6f18dc30947dd87d21f744a64ac989962a8c427885f88e2216c42f8ac8888f077c2234bff862a2e4a5f8c5251545096e3eb825a908b211425e4beb8b32198c38a4be98b3a2c1a58ac3c90e9a216442987fd11862e4c5478a771a620c6418d8e068fbb2c543f9403b807602421ccc76f0eda1f741cc82d317fd2f6e2be89b6976f093c5784bb583c602fc3da898891df077c601472f91de03543974bad82e22cc40d34b9b803622d2598c58b0b362a6e61286fb09191ed63da813c911f078c3d547218b3606b220fc0e1071a241c20f823f8d821e34085c75f02150076025823f006a00745db471f803e09b20b5c11702d602b22aecc6b18f1109e36b88691225107e070892f0e9a0e3448389c111f60924181834b0e9a03844e0838d120e107c1db83cf0ab9107e070838b12220e3448383250e9a14cc4e088fb028a1a7c34e86db084e1a8c124871b084a26fc32282bb1cbe1c7c12e8285083d1c7e36d874d01c20e344838b95001623b405089891aea22f44d08bf88d3b04944928bb30257094c095442787b6109c1bf8869137e02843228e5f00150516124834c81c3))) (q (q (ReplayFast.packedGroup 6 0x1c763c18843097917fe1f4874d079234021b4c0bd0f6a32c211fc74d047e0e340f180bd178108fe18b83e307920e3404686db0e9a207c410880f134224fc4b18397167625bc1b48ae103761544059823e830f03fc4ac885b030d17861f4838d0fae2fda2c2c0bd119915be1c681e3017a0f1c72544fd98ee0bc4464877d0ffa335213fc27f10421ebc224813906f300dc49e427f847209041e4874d04fd041629683c9071a11c4082803703d10cfe11c824107921d341c681e3017a110c410827f927e258c1a183691a62339c18d884a83d302340a08aef0f5a1a6c42d895d01c2142a082c3eb071a313c5dd88b515d9020e3a683c911ea0fac1f686db071a00d401b893d17762cb466a81050106254a091c3c9071a023409141e7871a078c05e8a15088506fe4d089590dce31cc38c41b1805213f20c3ccf1157500b62cb89b1005a035c0054177867e3b7a0a9c6db0b6633f2091c5b3198d020e3268082820b023466a88b51901020e34d8b21043a191c2a5858480730f3452340018e361094000890711c2023406580390362020c29e81e90a3a038c3af85950d7e08cc48381e7047a1acc37786f111f613ec24683031562054c13f8986810724bc00089070e9a06c4470808d0e36109406580390a7a138c2ef810512320f8c0918911126a020c4ac89a10e322cec51380f50b5a145c4924083862e0f8c11c82410db60f243a6808d0fe6207c45e896f08861c240c38083019a057e04c87ce8247041448c83e3125e23840008907011a1c6c21280cb007214f41ab89a7037e24943e988ec820b00044708907011a1c6c21280cb007206c4119823d11f60c0c0828911126a0de449783c90e9a177c0af84c90246001c142815302ee15946ea879918a622f4129895910cd05de0008935125e1b6c48383c90e9a2384046871b084a032c01c853d09fa13ec057869f129a1f743f98a271249054e014846f09560af2091c001120e023438d842511c2032c2ef892f06f200e40d88233047a23ec1818105122224d40af84c90db60f243a6853d0a3a15bc351869f0d42048c2b285870b261e6424688bd0cb20a2459386428247238401c851d0002241c046871b084a032c0d88233047a23ec18181050a7a13f4014812308de12ac16141238072238428e8001120e023438d8425019614f427e8911126a06c411e88fb060624bc1e48233007e11ac09185e10579048e002853d05120a04246898702ee2a0409181528bc319143438689196e0764307456f89fe14046c685870b2600a4322848d05120af20afc3150db60f243a6808d120626343e787f3103e020c4a681870885041629e8ae30a3a041412f8dbd04da1a7c356815e820b261c0828f0f02b50de60008907036208f447d830304662384046871b084a032c01c853d07b60fa44888ae3065a1474484869f0d5a36240af8c9d06f209b228ec0d319d506c60d8803911c2000438d8425120e023406584798d7e042a0f3c5950ebe284478c89448363000401c871b084a23840d888ed037f241c04680cb0b2e14f406f84fd040e00a40d641b1836224bc36d8001120e0f243a6808d08f2244449a83151caa08743f989430ade160c4ac89a11046230c4338c6316761ca42218d3105aa06fc0f389b688f3238401c8001120e023438d8425019614f44d3892506ae06c449783c90e9a11e428e8a0911f60c0c3e989190822103c571898700e6228c02084c50e8a002c012815a8a3b238401c8001120e269c4928357036224bc36d83c90e9a178447080390002241c046871b084a032c29e892f07921d34208840f130e01cc451804102b20dcc525879688f30d5c0d8892f0db6000448383c90e9a2384046871b084a032c01c853d08f2282438488fb0aca269c49287d31232261428e8ae304be220c4c3861b1146116400580e309f911e64708357036224bc36d8001120e0f243a6808d0e36109406580390a7a22f44d08b3b0b5a11e428e85e18bfe246228ec00111c200e4483808d0e361094065853d125e1d340d889a1167616b423c895d07920e443cb8ab904a6261223ccb4d124907d63568d2683630f6c1f1891907d224444708001120e24bc1e4874d011a1c6c21280cb007214f43cb8ae3130a097c4c388a30bc2002a017c02f0015020e1e4874d011a208440088cf14fa110c4338083059206c2070c7250c4101a6759871480732114497803912221c6c000890711c2023449180e10ece1094065838f0ebe117c3918a63124a08f428e88fb05f6197c03481f50fe611e44a641f59246197c0008907011a1c6c21288e101960e3c18a83e90ebe03844ac895d1342219c63180f50a2e16b438e86210e621a5c0fa84798192399c47641f5929a07d43fd897108f213b238ec5170b8a1d7c333871d0d1e260c25f85f30992123428d86ef0d3e1c3a0fac65f011a25343fd883312e207d430f87310d2e13bc23fc5650e2907d6310847f0cce3afa034c001120e08f447d82390482023438d842511c2032c491838f07d203842ef872d0fe6207c4a680b90882110c064876f01061f343f68d1900d207d2396c65f07d20004483808d0e36109447080cb0ebe25644d08c6301ea145c2d6872d0cce1a3c2f987148ecf023421280cb071e248c29d872312490e3e3af83c5078e0e3a391c45f0ebe298c551823d01920e3e47d88ed0cbe) (ReplayFast.packedGroup 6 0x31e213fcba51b4a11f211fc1e3017a26e20dfc639075906d62d980bd036a0d243fd87f910fa253c2f6847b0c3506d655b834882ef0cb437985a318f61c5c1d38d5716c20b841c241538a3e26742b1413380022fdc221892b03c623b429b8cee824f0c9c4bf4123856e06b45d68c14816b1c3401cc6530c9620fa016c92f000200b449581f1016a24441c583e90d9600e4788878d11f623b44918123120e1b0c12480eb01c230d448c8cb9024e16c466341238d960fa41c581f10db61d341e483151a8232dc6638133103e193432380b3115503863618d50816b00b4495892f00021c6c21280b512320f8c1db80e10dae048c4918153047e3c4448388ed0d8603ac4234153881e0002091c6db000204144b340e1925e02d448c83e3000200b449585350e9a049438d89251252150c0a98123160623b44838923064a03ac0bb40b5800200b449581f1125e1b6c3a680b501c23c4447681b5124606fc483808d0792350466388210b62258c6698da71a62285c53b41bf865a2ad20dac00118de1c9448340e1865a00041c68105120e096c49140b5865a0004016892b0a6a07c449781250e3610941ed80b5037e0384483808d00fa0f243a284d711f609fc47682b70f5601842d086b1036a06ac0d6800b02da086c045824b1b1d09fe36b8cd706d216b40f4c0f50a3d03861968a5b084e03d4126872701c2248a0dfc001071a0414213890712460934070c0ed0d860d4205ac3db000200b44958535125e049438d89251252150c0a980e10f1a23b448389230e8a23ec3d58083856e16840308ea303d100b6497874d0002177c016891907c602d4491841f047e241c361827f12221b2c18e82cd157624946b68537037e020a166c3b707c61b6c3a6880112b2200c4088963103e23441cb8d3114ee1e645e28b3b0aa23a6213fc001125e00b448c841f047e241c2ef8490847f0edc1f186db0e9a023411f831704fe3a045f1844103da24f416682c713521ca2248c0b508430cfc491441f800200b448c85df016a248c1c58911081f0e341ccc907067f0c9412d430988b2187212dc6c3134a3b42093c31d076e0f8c36d874d196e110c3268308816b117c49783b707c61b6c3a68001020a02d4483808d047e09fc5e98a6d17c611040f688cf092102d636380b50a0e0414497874d000214cc22f83b718760f8c0938be3088611040f686db0e9a270449e8d7f133e347a093c6db0e9a000440f8821104626844b187b1167628245c18d3111f61dcc124886f069616f40578be0816b0414497874d000214cc22f8c43076e30ec1f1871b124a24a405a8be3088611040f686db0e9a2704238893d0cda0b2446940b589961b6c40f8821101e26844a5896318362cec39489d9141216ec05a80c307310416363841e810733bc40f8bc511d900b62ef892f0db61d34000802d12220e2c1f486cb0106241c1e485ff062a249408289230a6e3c4c3f9881f1caa25346a08441048208e409381df03da1d9466841058d961392041c00112220e2c4978327010623ec124810512461b0c3918d5106a60f3c07680d9196e002c32283031449041647d8249064e24441f48001071624bc38d8425111e0c0c4768d5109520adc35087210842307c0058e7700be2d7a041c32700020e2c01c81e311da31dc46188870c9e1d344e08619124608cc4bf402d925e096c4838105010600b213fc3c9071a1d3463b823d19c2232417784fd104e077c6a0402d80020cfc476850707921d343b388fb056e09fc4918d6d0a6e165c01687970d421f140fd427f87920e34299845f15fa29b42b288210f2e07646a04083800224bc12d89070e8a23ec1ed81050dae141c2ef840f124635b429b851b01ea046404188ed056e3ae43d5408387921d343a283eb07da0e340f180bd04fe02f40f183c9071a020c57a440f87921d34000874511f60e3436d853308be2bf40628d23137e29b461d85650afa23b432387af0f2e33340ec8c06820b096c483892f000224943968923020a0cfc476859707921d343b388fb0f2e07640fd85b9081e08cc68a87aa8f2f0adc18187a90f5610442078073098a016444e879703511eae1968b4b1c1212323d4c2b700c234540d4824b0f2f05c400545b987920e3436d874d1a823ba46a288210b7219a449f888519aa212430c433f87921d3419f81e68ecf08f447a4105924a00043a288fb07b61cb4491832d0bbe0414476859716960adc704848d1a2a018412581e98016035c6d4410588e21cb429683c9071a078c05e81e9006a020c11c81048e8b0fac1f683c9071a1d3463b823d119213f441387fd08923354477472d8a5a0f241c6874d08be132c54e8c3b1629096e196892f0e5a096c2838725124635b429b86c31dbe318407680d911f6002c63c864f18ee097462988c31baa221c65a8ca08e4b1d3400086c71382107c447898e84b70d5c49786db0e9a1c6c49289290e4a248c3618c6111f6193c63b88bd118625744d0888716761ca42dc8d7f157218643348617046e117412d47258e4a24ba396c32d125e0f6c0708925084e296c07a8727124635b429b80ed1dbd1c9e36386db0e9a000420f853313822ed44c740e18d8e1d34000852d08e21c9449186c318c223ec63b88bd12ba038439347258db61d3422f89c116aa263a210cb3108411c8e47d81d903c623b425487ab12fd)) (q (ReplayFast.packedGroup 6 0x1c2405a86530d2e251c061804709de006c1554199864e0f6c2aa83a7052e24c42ae828b07521ec4273807500e604e60b688ec813f0c9c2aa83a9074e355c498822b087608b451b89108023004427282cb05e20bb414b83910002027c09c8531033205d4686827b0e1a119432981bd038233d443a888110ee25743c28b1d027e20a4450866f08ea18820ccc8c710fa245c6794139864e0e441ed84e3024a1554498892b07520e9c40d822b035e06f40578a89014610ec003828b051e03bc03981730332064c24684c1012200cc09c87af1296258c384870d0d2e19145e584ee813f0b2c14b839107b615cc2b6857d0aaa24c440d81bd045616f42998327075202bc1d3826f02ba04f43d687af0fc2252c3278d0d015e1c1c34c8697013e13b42f0801700360ac22f0c947043e10ea2dec297126208ac05788c90f0a16ee299813c84570c9c2aa83a70aba08ac1a5455d864e15541d38b130b76013e2ae88ec8023139416582f100020f9c2de8465117a2324461885b0f0a214c00884cb0a4e03fc368850f09d211d409f4011918e21f44618853064e00442988cf30ef221cc2e18bcf015e013c350834e809f004419383db009e0e9a232c175158e194c386404f8a620a5c1ed88c3118e214c43e8cf30ef21e542d688730b862f3c676821f1626013a05ac0110ef205d405a404f926228ec3a34011918e0c9c1ed85550ef20ea4439815d0b82107c01c853312620c9c1ed8555074e230c42988c90022013c0618464809f22f419383db0aaa0ea40ae8b9f074e09bc3ca88c9052e31343b5821f162616ec1198257044d004613787950fca1e1400880c319da013c11b82b08b7b0f9c27282cb05e200042b6857d158e232446187850fca139e2aa87790f2a15f42b6832707b60e9c41f80390dba139c299801184de04f40a086e30562004411b8acc8b7716e421d83528b731a7c719873e89cf030c2738c4d0d9e1f422cfc6d9140d159e35086f917ce2452272c3db0002263c05f858109ca23243e3818b02ba27bc2aac6f9126113962c080bf13121b644f7815d03161f0c429853315a112460dc8079103511e65da8697190911b6500887719e5107e36f856d0aa9103e07f86d1175d0fb64b181750e121c3458e86dd09361dca0bac6df02e90fae5cd8a8e87c70c8c1398a6a871f09141a941bf8df606fa1b4c6fb1bb909fe03f893c84e306ac0d3806100b228fa12dc317190225ba06ec6c113a2278412d80dd0f11096e4748c750b6d07d632b8eb283cf385438a865f173a382447141b5864a39a2082c36306ca096412b8acc80fb0cb43af865f16962fac750871480d3350422081df03da0bbc563877d11921ff42b3404981fe14ac2d9841e805b297408f4001800201a4483808d071a012448c83e30dce0ec418b802d125607c43a7853517ee207c4108823104a203c4d0893f0f6221f41cb8a6b179a1ca43958d55036a18c416985b1174a17bc03e822314f501f63b6876f0af220e2016c02d08f201f2024c001005a0124034807d020a07d447d86bf0de63a1c62c865b120e1bfc2718e8f078e0a242d1859f12561d3c18182bb057e08cc125806303ce2cb403a83ed07d624f20fac069120e0f14000802d009201f4082892b0e9e07c435f84e3071a1bfc11e85e11222096c1ed81f503ce16b44768e8f102d096e26b832d0dae36ac37986bf074e190462c8caf1d6d041637984d70d7e165429b871709f612ac69f407d80d2241c0468049005a000438d8425124601f429980c5071e042c3af86a10d4a117c082891907c61b9c18b8bdd0fe61fec4078971072e13c40ae85650e2a22e469e410580d2241c046871b084a01f40168923071e00041c6810b08be29b43d786a50d3e1d7c299804904b623b4610810501ea23ec32f87150a3617c428f425b8ebe399c2f28d3c836b02cc04d813c82670b1c49e4105818a0e3411e845f1a4901a60da833f1222138c0828369125600b436086ff0002096c48c813311f6092403488ed1d1e25fc35a8e8680d31b2c1f485350e9e07c45e2881f10462094417887d1a5e01a2099c25b12321b9c0da833f12221b2c1f4804909ae04141b4892b0e9e00b43608001076604cc40f8823134220bc39585b100d1096e0da832704b506d61b489230d8e1e32082c001081e041449141779c0a042413887a5072a0c8c3b540698dce26843a787290e56256429a8cdf0e3235fc30f866904ae03dc13f4049924a00042488907071a01a449581f10e9e264c4928069125616cc3a7800103e21c6c4948049084a1244483807d071a14b401686ff02ee07d447d8e8b06063164747846d078e08cc0da41f5878a08f47744177805a1244483806912561c6c4948049084a01f437f83db07d224440bb8eef11f505de1f4891107b60004092802d124a1244483838d00d224ac0f8874f0e3624a4212807d0d7e01242a1852d0dfe0a5c1e2823d036a23b474781f502ed01a624889070002249401680691232139427ec4cb1d5e2f72034c491120e2494016806909cb11e449144a98d62048a034c001071a00b42658eab0ebe0e3c42c87fd151e08cc11e88fb0606197c5f5846d00d1124600089250a5a1c6c49483691256012449185b30e9e0004207833f12220fa407f841f992e2aec33c8c98881f0e2c12d832512210da6507802c859b03ac09381a702e2) (ReplayFast.packedGroup 6 0x2343a085ad09ce132c2938baf01ea17341ed836708f20ab43a484e7071a1b543a085ad011a031421c852709962ebc07a81c10b9e000417486e104b50ba636a83571232206c51b807505d201ca2e6c3df095a2462273c5df0002027a156c47907b60ab436c86f912320c5c046838d0b9a031408b84cb04b5045e37a86f7124a23b408b848c8383070427345e19c5a20820d9c1b31c9917065f88c8b04510ab623c83c9071a0d9c1ed8001055a149c57e85650b02130636a87590e7e19d452784e3024a130447645bd81ea0dfa23cc011120d0d9e1b3801108f2167e4838c6f1255157662687ce89cf06cc0de8bae88f3246437c84e708f21b7436f85df0022109409288d907b600044838911013e15741f283e70a4e07b421c8bdb15f9159e246848f136d11e648c84e70df20044212812511b20f6c0008479087215762ef89071222027c277c0c517fe149c276c0ff0fe911e6273847907ca2442273c01109cb0f24483447988f20f9c488447992321be423c85df0022109409288d907b6000436289071222027c0628315099632044a6447987b6246437c8011084a049446c800109c611e44c487090aca23b43ac873f0cea293c260c2d703f60b8223cc3db0eb2293c3a085ad08f2206c03a82d688f323243fe88bd10b620dc5ff890480230004008893088cb1d642e78735055f28f434741178eb2172c03dc4bf0b3610b2008c2af08661d44008891907ba01ec1ed891112561bd437b86a90d421ad4434840f1b0e0dfc49280f50996149c6428116885b1d0c305867503f5107e0fd859b12c10ebe2e586a91cd9039e3d78aaa80af2d74246842718f20bec2618057007a0d4404880e704310abe1ed83af00f6004420f4117891a249421d84cb06a20abc08b8c78883f107c293840f1249107e35a86a906fa21a448c86a1081e24942658abf087609941a8440f8d521ad41bf86a102323b421d7c01112320d9e1ee891085c315045be42d78eb21d0439f85cf13e901ee0008931002224641ee83db00f61d243a884330002244449583250daa293c6a9809f0e821cfc26585270b9e19d4168c671091a0dfc157c073024a03d46ab8bb1190a23b40fd859b00b7016c0d2407b802224641ee83e107be0f6c03d422d8c76184a03dc919076e000411688ed03c602fc60c85811192230c46387c710a621f40c8818b185a0594156892b0a6211b42f785c300f62dda156c5df013d08b648886d512321b841db822d125607c42988573135616b4147c74105171a043a3422d845a244206ac183039a092406a834a845b1b5400084e3024a08b42ef8e330e7e354c33a867103f6123425f859b0a82183a116c5df008d073663c8c7f033710ec1a54169864a05a40c9c11914b505a663c834b01ce109a008c001002215540008931087210b421987510e920f6c0008169032506662b089bc83270c9c1d4815d11da24ac05f8581013e062c4ff8c2c82d30f6c000818302d20a5c4c7416982d205d619383a902da0e9c704818312561574145828f091a07ec039859b12f105a619383a902da0e9c63580af01ce066c0c981251256002c527809f045a0a2c03989611aae132c29385ad146e103c48840b584920d4a008c011079a0f3c4c740a78ede01d43be40118022078c4c78297002207c40f183db000204942aa80b507b6004421a843107ca05a436880ff0002155419383a9074e0574137864f03da077c05381751a1a2f6c38640a7917a23244ac87e5055e0ab44778447002a029c626836682d300040f181f103da077c47784470ef20eac43785c1052e0c9c2aa893107520e9c2ae815d04de087c0b4803902ea107c4634169814e05d4686880b0e19029e45e88c9173e1f943b782af002a0ab2008c32707220f6c000812509ca00441c582b1045602fc2c080a70a62280423687af10ee07046ac85ef06fe03d409d808110360b5c16885810a6202fc50088770bde1ebc09d885d08da05a4532869108ee2c620b4c531017e00040cc86530c9605a40ba8d0682d3232446187c710a62e0456b8bcf02d21efc01c41998b0202fc38688571186231434b84cd10a61f242e18be51369029e092800107b61394008838b056208ac2aa8581017e0a5c19383db024a029c2838c2d10b21f1c0c5815d075e24c471986d518fe05f6589873e814f060c14b83db064e24c436a84ad06fa066413d83af039a029c0be85611c661d0213dc63f05c108ae193822b07520e9c13d8dc3045a10ea158c38b122109ee027834a84571aa437c8567122a23c406a886917d90046008858109ca08ac32789ac8457139417880110b020e441158465037a14cc23c422b8596160405f88c90f8e062c0c881b9054a1e543dc81690a66215a0d7c7410b5a29c20ccc92b124a1b4c5a9409f9c66006e52789248023139400884491042258c686881f10b60a5c00d809f0c9e34d204fc5270a0e258c0ba83db0002049404f83e7106e16fc435886f105215f41f6401b80221124410896302ea209443e84e5052e0f6c00081250036167c05a85310ae633cc1f681c11a0902d6498892b013e011e7198a4e80370044224882112c605d4412887d00020f9c00d85310ae633cc1f68d0480370f9c1f2800109ca0044224882112c634340ba894b0fc2208c40f8297064e0f6c2aa893107520e9c0ae826f173e157410f8199135a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a21c9c759104224fc4768bdd0b7a2462034c011088607b40ec84410b961d6436a853315fa15942b6857d12c2182c03484bf127a0b14612851f0d6613742e64117869e045a0f3c7510726079a2dec6f90459045e08b859e85d3241c5ff8910822f0ba408b88ec85d300440fac925120e327c48841178eb2004421285070da6172c2de81d903ea179448389111232322408b80f51cda0ba22f2c5cb0df23a542e6cebb177d16f63ac812519ee14840088907122202340628bff062a1fcc57789590b7700dc01a8104845b1cf43a0867514a607ec11641e78a62079a2b8c7b3090113be209837c89331b84265831d19b10e4e3a88392886f33b45ec443392d61c1a174c5cb05d1045e00886e112ce24ac0008e33022e006a116c22d0b162582218c325028910ae25f866108c90fee3a8892b0e9223b436a89250b960fec20c83ed163d0fee3a48117149d0fb60fd8961083e162c24686f504590fae2a08608872700440f8896708861a64569434f9a9e23b2174cbbf0ce20bac20e81fb039e07d424684dd1b290aae298892a83cf004400081e684f7177c0008e32845b1cf4338848d03eb166c5fa41e783e215cc4b384430d321a4436f881f104220944ac83ed10fa0d944378cf501f6170a0e0c1fb12c2162c20f8eba836707c471940f9925e280449540b98f623082054c31715fd01de0f180bf031500460088067800224c2009c0bf0f0a050405f81e30f0a1f1c610818b032201dc6ad401180261b5400881f103da078c05480c5071a019c293808d0996070400082e9154a0f6c476892b0eaa1d042e780b912320f7c5ee83170ef21fcc3fd8971036502e6283812500fb31ac08f84ac8027004421581f103c6019c00082e9154a02a41c688ed125624443aa83dd062a2ffc48c87f317d2256442d869f170d0046054806705d20f6c00883c70762004a016c7531745004e2838001154a0e3409288ed123231ac009802d00f9004e29380c5122203fc601401181520e3403384ef018a149c04684cb038200041748aa500220f6c48886d501721d2421b87410b5a2ebc07a80f9095a24641ef8bdd062e1fcc3fd87f915de004c4b887e3129e126418b808d13061ba43758393128e26dc242823900ee227c15586550c3102e6054838d00ce13bc0628527011a132c0e0800101721ebc3d8893f1296208c5c98bdd13b211241f582cb10320fea05cc0a9018a0e340338527011a132c0e08141017224641ef8bdd062e286c3f987fb00fe25c43bc81b39802260a05cc06701520e3429380c5027a03d427784ad122101f651b8001154a0cb41d488af0daa1d4c3a0873f0ac2074413d807d0bad019e00082e9154a0f6c0338a511249019e1ed82e900022a9405c806703e224aa05cc5310bca2492033c92500020ba455280a90da6019c1e383c507b623b447d87530e7e2e8c3388e5880cf08b400082e9154a02a4062838d07b60d3c0338749122202e43d7893f16ae2a3c5c98bdd0aca15d41898919047a079a05cc6d30e82174439f813d01ea0dfc35385bc80cf02a41c6800101721ebc3d8893f1296208c5478b9317ba112434d82cb153a0fac3f6881907f6019c68c40b981520e3404680c5000206cc09e814103ea0b2c03f87791c0a206c05c831b099e2dd43f98ba70dd2260a0fac38d12ae1124410893f017207d45c9434f87b600041748aa50da602a4062838d011a0f941f38bff0fe61fec4ae8a95027a0d7c1a787490e7e199c311434f871a03145ff894310460c54577844900fe1e0c3f48d1908be298a116c3db00020ba455285e483eb0c6453c40a9920e00440fa892f056210cc21883db0ae21b54192837f01ea0df40008aa5084a049412e80a90bbe14c410c822d0d9a1d4c2e6874110ea16b46b5422d864a1b541be825d1b0e1b040008aa5124a244c5ae8e97049a0d4401286d505f616ec44e40a98d82179449587550e821cfc2e7811f015208b435e40a18d820d3c1a680a118f115c63608d4e8217042c49542a38d820a8a0fac1f505d215c448345ff8cba169450645ed8abe1af22dece350e2218d4246457187b615c42f680f500021b5455285270996141c3a985bd0e823aa447685ad0bfd17b61928a548ae31b040008aa507b6138c2f6861f0d5e24441ee8753123234ec08585711905187e283890f0002283c30f88eb00022a9429384cb07b61d4c3a085ad175e02fc476461f954a1b04309c75319061c442c88d3c8bff078c05f8bae8bdb03fc48845e594a224aa0fac1f5124916f636085e483eb0ba40fa890707b60f742de45e58ea6345c641873f16b23aea2e6c7410b5a17a42b28c088b7b1b040008aa514a21b4c212812512221d4c67c87410e7e17443388057864a296c08c80568b771d4c341873e88f317445e443678aea062a174c011125d07d61ed801103ea096c1748918868b241c156c6d30e921cfc33887410ba224bc156848c85d3241c00883db09c60c9c174892f0ea61b045cc8d3b06890ba64978753055b1b0471a41f584b61d645278927120a1b0471a871103ea320a12dc6ed0df2246a008c001126200442cf83670daa0f6c23c838d018a0ab421c825b0d6a1be448c8bdd0ff62a54174852709cf16f409e42e988f20ab412d86f912322f743fd8a95087203141c68925075e03d42dd425b86ce1b541ed82ad0e9210e423c80c5071a) (q (ReplayFast.packedGroup 6 0x24ac497875105620e3448383251976051432788fa80a3003c158800100a22a9400980b9098a0c3c69e8e1f06750146007838d120e0ac403480bf03c60044000892f0b02015c322805108262c7c48c80750dc21c2c56088bd1192230c34d84cd099e203c3e38853072a06440ed827709e1014619286d506fe03d402884cb0d9a30b4560884f0db2216c0d740518bbe0144492405780d2003c4978581071a241c15880bf03c60044000809b00ae106c2098b1f05f6246403a84c50dc21a3c333845f09e2366442c885512e2193432387c7129e01dc0c881db0c36058c0b289b7002a212c111825505b1015e19286d506fa015c130834c813724bc1c6890705620004176843d00ae104c48c845f1885015e2ef83251b0e1b541be837f025e094c07a866704ca0d44313869d00a3103c04f401790a23082007c017124a003c034892b0aea02fc1568645185a21544a78ac4802f04d41ab800100d2003c08d8aa5125615d415580bf03c600442838cf900ea015c21f881f1042208c40787c112962d5c3d8836703222b442788907184205740db809b093a005c08487a50f1e01440bb8919082635c202bc00100d2003c08d8aa5026a1c4c36a82d705da0004034800f02362a9409a8cf9125615d42128183024a086415580bf03c6138c2e885a90912129c2588b4701221cec01981410f5e2d5c02b8906826b01a4007811b026a1b4c13c8001154a0b5e39e867b055b01a4007811b00022a94388427980d2060c007811b00022a9409a871309c616b42e885d51a7a16a425384b104f21cec152c2fb0d1d09e6369800102362a9437f892b0aea0aac0f1873f0cea01cc13c8821104a24fc43e82e9055a17a213cc00102362a9437f892b0aea10940c1812504320aac05f81e3002210fc22182ed012200cc0a087af16ae0d1208dc92b017e004449780f910423302009c6d5163e0b5a007c4c10002003c55280b900d2060c2608001154a004c4928339017e078c0088d3d06760fec3878671098a159434782ed087e20844a58c2c81731b542c485c7141a19ec39e4013867207a436a85cb14a2305c20d833b0b1216f2007c06903c624bc2c080bf0026249461688590f8e064429387850282003c0088827087e01fc265884f09823aa405c81e912321b8456082a50942046a0f4c6d5186e104c48640b980263aa403481e3125e160405f8925185a21643e381910a4e1e140a0800f0022209c21f807f0996213c24780b912321b8456082a50237260c19187908173004c034892f124a132c2938c8501ea12b42604013802614cc26086f91232141c034892f0b020d5c05f81e30022046c58f8075017210fc410827912962b0a05cc0690982046c20c86d50b96305c37c86d90d6616042b680b882371be448c86f70db21b542e58c170a0e16041ab80bf03c600441d7874301ea046c33a8c85184201cc34d84cd0f5a1ebc03a8279101e1f044b1843f072a076c38582c70c5e159a009c533098233e4527841308321b542e58c17125e01a425a848d09ba004c34d81e8802724bc48c86e100ea141c2c0835703c6004413c843f0b9a191438588bd1192203c00982c70729173605c892e84f31b842c080bf03c6208413c87c112c615f60c884a10e1502e62c080bf03c615f4022851f032203d405c87c28b7b13742e585631b5e05ea25ac4c1149e104c48c8cf900ea141c034892f0b020d5c05f81e30022123c25a869b064613ac42c88270f0a1f1c009843f0282064417785bb801e1e4225ac48f125e13045278413123233e403a84190daa172c60b850700d216041ab80bf03c6004425a84af096209e421f857d85da24642be896d120e383447d42798dc2160405f8011103e2084411880f0f821ec41ca81db1842252c2758e29099a3a3413c457d864a36bc76844b5925e293c20989190dc233e426284190daa172c60b85070b020d5c4b089e9011212d42b6c6451b4512d605f81e3002212d44b6845911f613c442c882700260bbc21f413580022a9405f8911124a149c07f8c210f5e252c09a8c2c8673197419c44c18bbe042c497891100d200442608919093214cc22041e983d23212220c9251222246418e8581017e078c00884410d9e13ac427885912b21e142dd81408983244403485330097012c4928461899603fc642404b8df2160405f81e30022293c5df8a530cce01d43678441190a13ac07d884f10b2257441387c7087e0644025893d04b2188a025c581017e13ac42789590d9e01d43278ac10d32012c08244418d9e172c369801109921a6c28f80f50ffd0fae2ef8e32869f24bc48388ed064a3532034c069071a0d3c48342e187d6173c170807282df1b4c5838a0d0bfe195c2468c1309ba17442b186750e8205bc20e415389ba17440a9406980d223b21c9c6d1030d045e0e4841c80d301a407ec001154a184a034c92f069e167c08b834f120e03140348527072611040ef80fd0fea13021c9c90700d21b5440f885b072616b41144441920e023406280690a4e132c2ef8001088211c426087f30ff6216c4b8850b153a30b45ef85bf08c21c0466744c191da1d6436a8bdd12321be42098c371aa613042cd848c8883138c09280690a0e1504293875900222bf4221856503b218243078b7d0b8e12fc1fdc6d5091a2c7c37a82d680d3249436a80110b960fec1c9844303be) (ReplayFast.packedGroup 6 0x2860bb88fb125602844978439035e2464488800f02560f3432786e1063a1b3c1b28801102222144b187cf072a0e5c30b870b013a152c13a82731b4906be00789230b2e076448881af125d0286488892b125e23ec0508919063a0f74007812b039a1b3c1b241cd8dc20f3440089591022258c40f897683832b3c11d8cd0835f0b340b4417791f60284488892f001e24ac095891902eb1b8418e83dd079a1b3c3278365100225644088885103e0e5430c8299087d02860078911125e23ec49180a102d3241c0a2c3150283193c11e895312f504de2d686671b3504d6276894c825f110c4ad88708257248c07a80ff124a35b429b89d681431c6c49585970df203ac093817518f2294c016c1710059003e00780668023090468d400f801e0004092801107160e34158805b064a04ac1da83cf123224bc05084ac825704ac48c83b7069d04ae209822a82371b5412f8419070903f615088f681ab0a8447140a981523c0447940a987960f14472407d885601ea028c07d00a21cfa03ec05f1c463312028c05f198a0b9415c402d835602240d3401b856e31ac1d383a900160a040b68a591c250046000801b154a003c008812500a203141e383b111da2464016892517e2213c4ac889b1222104c52e807c805b006c0078051078e23b41d88919078a23ec23c80a90b4a00b2054c2b7091a2a6c005824b1dc9014600d86ff01720004552800f00a223b41e588fb0ea6277a028c01b0dfe02e407e401b925e014400d800f066e02e41e783b712320f344c7407789ba174428c401b925e006c0284031807a092c018405189ca003a00dc00f125e005e1e783cd076e354448c400f800224c400b800f00b60e3405c86ff05621a7c092801b055624ac2b9875100ee249426580a900a223b406a88fb0c9e1c344618853127102a600b8077124a003c1c680b9003624ac158869f0d4202a43a085ad1d5235e203bc00f002e0e3405c805b00360ac437f869f0d4a138c092807700a223b40b4873301f1043e3278cba80ef003c00b82b10d3e0e3405c801b12561d442b981f105561a94271812500ee104c48c86e1135616b407cc5450a2901de00780170d3e0e3405c801b12561d442b982ab0d421d042d68cf510ee117c58e401b8d4e0ac402d838d01721a7c00d80770153104c48c86e10a4e132c366847108be2b2442f81371056120203bc12b06f9006e353869f0d42004c18787591b0e02e400d89250b9603e460b807701ea04641b988ed18f2078c05f858104da00cc299845f0f9604ea02dc38d120d006e3ac801a80af249409280f51aae2ec45d781d903c6016c4764017802e2494054892f0022003c02b810f0d421a7c062811b082613f448c411b8ea604bc3a0410f866e07d2054c057066e167c3ac8057018a0cdc00b800f0d421a7c353801109c604940fa89250026132c293806f021e104c48c80a90aca1604476820b05c1043e009806d00de249429384cb0eb2354c168873e80af003c02b80b99472241a02bc0570b3e005c37f800f0d3e0044092892b0236259c05c88ed0dc224642098ec50399015e483800f0d42043c488801300de1d6434f8057017e23b41f6800f00ae02fc47680170d42043c48880130d3e04942e3813508262464370820b00de1d6427180d511f60b8432785651b4504d6350801300da01bc49285270996177c34f86a700020b442dc4057801e005c75486a1021e2444009806f00ea249429384cb0eb21a7c09a8c170e8201dc20988ed1232078c2c080570dc22b0442788590c9e19344c187850f8e0c8c0a085bb032104d600b8925025f16b42e0410f801e005c49280110d3e1a84293846111da126448c812f0b5a30e418f84cb106e21744a58321086e1fac07f886510120d844b188270eb2173c073820b00de01d434c84e3024a043c061876f04b223bc170843f0aca0bcc327870a825f1d64116410f8da203fc29384cb002220dc61c8baf10ca2174190831f1012252c21b836104b2111a073c07314a630aa00bc00f002e241c08780c512561a9434f84e3024a151428d845f01ea29b4073410f8b961a8407c8759149e074c5df867500e603d434f8c17120e01dc476845f18cd03e6352869f0a3d005e00786c1002e24ba025c9650e19005e007801700961b04008892b0236259c47686e11232104c0b440178096003c29987590b961a7c60b86a1177e19d467c807711da160405f86a50d3e147c22f80f5002e13c203bc1fb083e28d44b0404b801e1b04087804b01f224b2025c00f0d8224bc00786a10d3e1a9403b87590a0e14cc488804b0881043e05c892e81f324ac05cc1e7122101de3ac8bbf149e19d42e587590a3e074c03981c111d901a62f0844280af02fc6a4400f801e01a402b875300a324ac2ba82ab00a21d2405f81e3002224bc07c846d104221dc2d684450bde021403b891901371a045b84077817e30643708abf117a232434d880f0f8e0e540c881db058e0a6c49e405784f6003a028c749017e078c00882b1088620843a9875901f1003e2998069001e0144158838d120e000402b8aa505420c946c380bf09c6049438886450cae34f404d8413052602e403b8ad9124901de58f86d500ed02e636a85d10abe26cc31b86bc81371b5443487410c6e17b203bc3250a8a043c28b851518f20dcc35b888b0462325202bc00f00a2))) (q (q (ReplayFast.packedGroup 6 0x24641f083df07b6029c4928039120e0c5c37083c90daa003c49182970e7e1d0433886750b5a048c05780b3015624ac29589ab0aca15a42bb812700e601d449e83ab136e342454887bd0c5e207c0b3880f0735049e2e981d10396123403081a481571b5439f86750e82004c2cb81fb1aa6173c02c81a5152e0604055837e82470f841ef8317005a0a5c50d893d00ea01fc0098aef0a5624aa053c02d006e00e4483801b12320c5c37083c9001e028449581f10ea2029c221881f1042203c49f8963072a0e5c4b78a7b15c21c1c111862f012e0304764401b8826006a053c00f014224ac3a881f11246135c0168303006e00e448383c90daa0a5c1ed801b12320f7c09183e1024e1ad435086f70dea12342d08661025202bc06080b30a0611ac252837f0d1e046433a800b184a087c0534129862e286c1bc8af6824f00b401b83db003624641f083df0072241c18b800f014224ac3a881f107920a5c67c8075127a342450d8821018224fc67f8cd0824700b401b83db003624641ef800f014224ac3a881f10a0e00e448386d506ae0a5c07a81bd024601d467c86b506fd048e702893d0166286a00dc6f9065a1eac330801a806f050401b409f8d7e376475b40518d860f6c1ee891915e22d8c76e4037922204a4492892f00a2241c04f869f0d5a1aa418a83c9005a0c0c07f852d08e200dc67d88ed04b2095c091892b03e21d4453f848315da05d46f0412399f6095c12c825308e214b418a80ff001e248c2cb812715da048c05780330a0609b422c823314c5049e07f86d1001e248c0ec81df03da049c48c83dd1936061c06087f319a1049e2cb82b70951048e57b8571015e332a04fc02d062a0f24181892501fe1b4400789230a5a027c44d88cd1002201c05780c1016624fc4088a9510820d0411982390ede1eec0938033027e07640ef81f1125608fc476859702462464370839702ce154c2a8850c824f09b41298cfa813f0f6c1ee89190df2049a028c02d122204a4492892f001e248c3618249002e014435786a912fe23b401bc1e301fe1b4401682970a5a11c467d825904ae05d401b83e7013e1d445fc84831ade04aa01bc52d03c603fc36881870f5a207c09e813f087e02c401b8d1d05e505d623180350ae101460948925122214b4016800f12460c0c02881e304921b0c07f86d1052e33ec238825904ae05d43d6813d027e02bc05d80b1006e2bc43b789190fda0bcc56a4129925e244401681cd120e0c541e4802d03a6250c4a68341017a08cc09488ec83a7074c495875103e20f243698823118634246a0842907ba37e403a89190baa1be4073412983a624ac29a800f1246135c18186d302520f746fb81da82531d440f88315079204bc5798d4101ea03dc09482571042209428f8aef12c621f42d680c11a6217a42498ce283b71b4c1ed83dd1bf21cfc48c85d50cf61e7407341d3801e02820e6c92f001e049412489230d86135c3698911060602844958051030605bc48c86f9064e2bc435e80d91dba08bc1d6899d0332147a0b7c75107ba2bec4b28cc082571b3c2bd8751117e1c344d684bb117a23244ae88271a3e31c449e405184921b0c14b88ed1aa225fc35a8051185d00b60b7892f005a23ec007892302560cfc48388ed017a0f2c327823d12a60d220a0c00f0282248a0bbcae112e625ba050c507014105d607f885b072614442d68df8825705bc09541378d7e04da0b7c00f124605a63a981418d7e1bb409bc7130b1a34f4388410b8d7e042a095c8fb122224bc0b48911005a23ec497812b11da193c2bd83cb0ea21c34464882703c626b417782f118e21df446188870f8e185c30c8463046e0a7c3b780b1032104ae4768911001e24ac09581e302ea2464050852d08e21be400e809f0d9e0c9c007892b0256248c361864f03c6061c3d68883027a1864057823306a5049e39f81370e81028649189251ada14dc690409f8d9e003c495812b0e3638cc0f183db07ca0f9c04f852d08e233ec1ae8257014200dc09f87ad10b637cc713851081430eac3be886f0ede02c42698da1175e1b7c2df402d814200b207dc7531419028600789230b461afc641402d91f600b44978039120e028437c80fa814300b447d892f0072241c11e864f0142254c3a8823d0c9e2b6c54540a191f624bc01c8907014203ee48c83170281028649788fb0072241c11e864f0142249420986d50e3638cc39f86670c3211c46f988828143104c023c92b0e36011a027c8390dbe339201cc00f084100b601c86ed0dfe060c0078425024a248c47d8e8f009e02841e283b3120e24640758327059a0a8c520802d0435028648880a1120e012c483800f12461afc0c186ff1d1e244437684250fe625643a98e4102de246457489248143003c0c186ff1d1e1bb43a98c08809f003c49186ed0eaa38fa025c23d1ca900e605081f111f6244449783cd0ea2012c483808d062a00e417882ef1a1e013c1b2844301f6208449f817680731d441e681f11a12208449f8963159e25346868235047602cc3b7877719ca1b7c01c89470aee26b2027c3e707ca0f34178842912e605da025c751079a003c49181f10bbe0494025891907ba1b84221882112c6281a025c0eb079a060c21286f9064e049c63c804f02e2270c1ed8ec30c9e110c2b2804a8383193c0d7c23d0c3105de56782350381) (ReplayFast.packedGroup 6 0x1ca404a8221171d04ce34f8ae6825f1bd433b412d9b6e03fc2c2412b802624c2094ceeb1d99049e3738c0e82471cfc1718642823f1b844c14119817a31f2024c74b0091042622f80e18efe0d1a061c5ad194901262b986cb0db616cc26580490ef620dc1fc83f703de21743ca894b184e030c2ae40d992e625ea065c1e519ad015e01180568177252c4b18b78815716cc28840a78daa13ba050c6a10d4e0ffc6f4409f87ea0e5c0dd872a810b193c585408385120bdc15f407f8026238203ec3f3072a0b4c394407b890e122c33240778d860364578406984ba2aca02ec3250325015e6ef815680a31c2438686e11a0500e60e3811e806f084475a80ca805b3844337401b87ca0bbc65940178daa1be40be88b6802b0cc45b2401380261d4c0098749005a24bc00b8039120e0f2400a8057125607c40938919003600dc476401580261c6c0d983db125e00b40098749002e1b5401c890707920d5c00789230e36049400a86b50d421acc36c86f90dee1bd448c848d07be0f841f5892b00a202bc05e80c10166225447685a10a0611ac2a1850706fe017408c8da717fa002a028c0130e36005437c891907d6014200ac92f00261d2400b8039120e0f241ab871b00ae24ac03480bd0af638b40bb882108920b2c00a88c914c20d0c3fd878113b612445c04015859602f41e487fd0f8e0d241a189db17020c6400a807903723342034c01300ae24ac497802d0e92005c01c890707920a5c476801b12321b8418b83df07c201a4492852b02460304059807700f60d043fd8943152a21f44118449127a2b9403f813f0a1215aa03dca45125501de295892f005a004c3a480170072241c1e4808d052e22f446488c7104e1e1443e8449127a01fc572813f0a12260a034c02d002e004c02b88ed003624641f083df125e1b8449587490072241c1e48357001e1c6c2838051018202cc02e8ae10ad2369c3b784d5047215aa02ec0b3052e232446388270f0a21f4224893d00fe017429a813e80bb0214096810915ca17bc3d3854910da170a028c92f002624ac0168749002e00e448383c9052e14d40944017925e004c3a4800f124600b438d891100a2005c35a86f912320f740938907049225fc476816f1c65014638d81b2802f244449780130e92003c491802d00a2005c48383c9024e04bc2b7891901ea03fc4768925056e1ac41818cbd00ed005e488892f0e92003c49186c30492005c221881f1042208c4ac880f0f82258c3d8875912560c0c034805d124a03fc295813c80bb1b4c26b805c80d3003c49186c3052e02bc57889190dc20c741cb8395012e09bc03488ed0af62be405d870d06c618bc11282cf17190176124805d12321b8418e839504de01a4476857b03221c340228645057901a64bf899505710176124829701c201740ae8b8080bb1b0c1938af10d7a0eb41178edc80a324444978013001e248c01683db07ba246402889070792015c495830300ba249407f852b00d202f447682b718d601de00586871c2501a63fa894c80bb00b4181800f1246014448383dd12320f6c009805d017a23b415b8c6b0016092c7098d150cb219f4634848c80bb1b4c0168303062a0f241ee891900261d240078923129a1fec4a187811046230c224842900fe01e45778af713b6148407a88ed010601dc15b8a9b091a002c32c8e1280af1d64009405184920142009c02d0026003c49186ed013d00de05e857b00d1004e0168037125e00e448386d5001e0494181807b03c602f402e892500fa015c3a8892b00261ad437c86f70dea2464246896f0cc212fc29687fb0d1e2a5439b84e6802724bc03e80570ea224ac092800f005a00dc01c890700f6078c05e805d07920a5c00980a100ea104c48c86e1062e25bc3f98943101e208c1ca8397087e05840994057824a003c01680370072241c03d81e3017a01741e4812700d224642bd86f90826015c495407d824a003c0168037125e00e4483807b03c602f402e89250daa0f6c03e87511256028435a86f9123225bc29687fb17a20dfa050c6d51aa60c0c497873f0026015c3388675091a19845e3407d824a003c01680370072241c03d81e3017a017449283c9052e01f437c89190a5a04a203ec3db024a003c01680370072241c03d81e3017a017449283c90daa1d0409185ad1232015c495857b0a5638b443b897c80af0cb436a873f0e8216b433889250072241c1e4808d001e248c6ea80130b9e07a4296837f01ea015c34d8aec80bb060c18183c90daa1094050892b04321d442bd817700d224641ed86f9065a1cfc3a08cf90ce21744246805d098622cc048407b805a00dc01c8907001e248c09288ed00362464053807b125607c43a8807d024d01ee18180ab0dee1bd42468661085612fc347873700f502ae2cb83030156004c10584c512c22cdc39d85c7167a1232093c3170dc20f24221881f1042203c49f8963072a0e5c4b78a7b15c21c1c111862f012e1534060884a80fb23b4053802d006e1b540078923024a0f6c09387511256354c05586f500fa1232055c6d500361d0405585cf0d622ec4197837e824f0f6c47680a7124a00b401b801b123200e448383c9001e248c14b8125024e1a8435986f70dea12342d086610a5a04a40578b7f0a0612942a18465085904a61f083df062e286c13f8aee824f00b401b88ed0036)) (q (ReplayFast.packedGroup 6 0x2c8c0a4844c829b14843a48311029a0f6c591840907fa112c020891904da09741b983751d4e1fdc49888ed015e3bd428e85450dce15d4483843f07761d844978383169e09a64678692829b0c441338e69029a094c13480f5093515363b0892e8937148449284710936225c42080ab123d126e55c892484d3053412e82671cd20c440a5843f0a3a09a20a6c29b06f60534136436d8aae1062133c49b04ce09b40a4836d0899151628e89228707160405d42678d5e099c1c1449b807e314224ac49b092a11f229ec21103fe01ca252c6d3075e129439e84790a7a0ffa0cbc6bf032d150e34f853f8e7a1d0429ecb1f14a60bac08b40cf8df2033c6358a53082a105c1018b3e8a7715041ff45378622385a28cc1a7004a06a2276c01909d9130e3b081db098608061008835089d143618684310622113a218c31109850cae218869f1c5e0924169825d11ce27da027c1290c8e24fc44289630682186c651804e853f287c14f411d8d760cac08e45098dae2c8c5948dbe89fb0c4462044ed8ca2192427644ef8d822ea2276c237128d05ae08680cf1cfe05ac03942f98d7e0be438744e78ce2305c1bc82ae89cb0fcc26ac3390919131e1928ed2898b0f044a0410580ea04120efc3f3087a2c920e2c327089e114441a8a41038a1a8437d83a5150a27840ef44c3964608540ed44c182c605944a344bf85860aec0448a1c896b080410a807289530e3c202421d8e960872253c6e112e9129636983510e8112764a88e548687253c30e413587aa04d210ec3d50af6087204cc08d00220c6c4c18099068512662b0841a8163058c058818a892727ac38844919492248a247c34907f111ae3b0846a89071b4c1a883af0a2912061c78a2c88f30ffc04783fa88db1b4c1a88c1688d70ce438a446585f20fec33f8a110d5a1cf21c3c3510e79065e17c871282630efc0cb41058d9e0412024c131009104b619b812c80fb1b9c03e409f8dce027a09ac389026908ee1c3823a88c30e1c6a144498d9a39e208cc389023102ae36480aa802f104c00b41278d96049a0f4c6cb03d1111e1c4889a80970f14025444587122ffa220c6ff11ad09563ad8254806f01bc01b42f18ec20bc221fc5df0a7d10f62ef8544842f177c10b44398bbe16aa21bc5df0b5110b62ef85a68857177c2a1441f8bbe131a20dc5df0bb110662ef85d6881f177c2ed44058c1a24aa200c60b12550ffe304892a87f7181c49543f98c1e24aa108c2111255085610a892a83ff07fc4954201840224aa1fbc5c512550fd62c5892a87e7162449543ed8c0224aa1f5c58712550f8e2fe892a8427084c49543e18a6e24aa1efc60512550ebe29d892a875717dc49543a38bf224aa1cdc60312550e3e262892a870b17d4495437f8be624aa1bcc5cf12550d862e4892a86bb171c49543518b9624aa1a4c4bf12550d162c9892a8677166c49543398b3224aa191c5971255081e103892a863f167449543198be224aa188c76312550c1e2fd892a860b14f449542f98b2a24aa17bc75f12550bce3ae892a841b083449542f18ea60ba2177c761058d0bb6000812a85d3019c48e40ed8d8603b45db42cb860e1d6c16542ab95ba0aaa172c6871809052675a825f029227920bbc2570ed904f618b83bd0dc202345708177043a22f44ac880f134204f2171c317077a1b840d681a30aca2da2001c0030cdd0b8608684ac85b701046a342d9866239aa0c4c04503110b5e194838e85a70ca4003800906960d3436180ee823f0c7408f42d1841e1f62166c03f1a590b2e646844f041e28b2163c30d03710af61e987668567357c03942ad877a2502155c953068d07f60fe883485471bcc6b483fd151a114417c87a2832f0f8c0cb42a18d5a1aec75a820f080a2caa14fc9f3075107ee20481fa830b0f440c2429b889620d4088837a85330444039429387760d1a13fc4710d9a2c646ce8ac484f70f54658421b843606e40fe89f884f3002414282b71cad06ce2d980ca832f0efc0d94021894e12bc02f816d032e27e475282c312760a041d183a1004201ca13bc6d7155a045429d8a2284e302f41ea894c823b047428d42558cea102c3a1423f8b0203241ea823f068e1fec4a1897111862b44385423f8d321a6c560423b862a0f1c0648afe846b1b0438842318776394a117c1970749054e3698152845b030462f422b8d521a7c3b089de812f1b9c04b42238ae6280a0a5ceb502962792110c0111071086e22b8451060a27ca10cc317077a0d020f3c20b0412344c4f981e68417114422b831113e507ee186875b16f61b545438eb51c4a351a0fac4d70a7213fa0f7c08d14bd07b635f899a83d31b9c4dd41bf864e34a42db8401151206fc62a41e785fa113a0f1c5751111077e15982db0521076e22b8451080e20d207cc6d706fe30945ae8835089a085400a8a8d033203e20e9c1eb078e11220e8c7510ae62aba0e6c0b3185106f607f808d109e216c2388b1883771afc5cc81370dde31620dcc457089e083c4f941b38dce0e5c535816102c62e120d2c20f08ad064e3a58d6318d9061e44287cf1ba6060202bcd890a02001402b418189a6134462b8da5145d05f655c895f0c3105d611e83d101c20d1c22e84630fe6315c6d9414182e606ac5a18270812f01f400c8a6b072e1ca43188223012e2e3209ec07d00320fc438c8cdf14d6) (ReplayFast.packedGroup 6 0x24c436a800d00620cb425686f9014e104c00a80f504a632b42d6809b0e8100c6018808f014a24740008931060600fc125814d0daa03446a38b1f00e61ad40e5828b16b5034602a8294815b00c404780a5123a000449886d5001a0014198810d05c20b6408d8d47142624641298695042223b4056851d138605fc243846f15722a0c448892f12c61d4457d40ad801a141c052891d000224c401883311a8e084408683010082248c21f8157015e02a2018c08f014a24740008931001a141c0188331021a351c020815102b2034c21f8014811f029448e800112620cbc16d808e8063002c01f80a5123a02b4525825317aa003423885071d52029448e80ad007e241c00a8031124610fc0ad8cbf0ed2037c4764031801a11c42838ea9007e136428e815100621da441540ad807e092c0a6800d0a0e01cc0888d2b002a0544071843e811f0024197825d1496351a034c35d07e6100200ac015042207fc000806914522c7c4984015801a0054000806902b2054418280af124624c458f837b04a6323a034c10d022201cc034887b0299005600a800112621b54182892300da01a4006808f0016043416c815104a602bc64740318a4201b40348301021a051c00580550062024422c82b4802b0054086806d00d2002c047c301011d02a66f38c8f046634b2047c055071e0242032c211008202440ad806503420fe201bc30501c6055a006c037124a023c29c852101ba003405486d7022a147c2d681d702d60cc44e2817504be02b40688001124624c447687330e76174406a8877129603f20b5c925022a1b5c4fb800b124a045436b80370a3e00fc00681d70b5a249404785390a42037405486d7022a27dc0008923126212b458f87330e76174448c8ea711da035443b894b01fa0cdc1928de501721b8467e40fd92462aa448340d58aea07ac4d185e70ea212dc17d816a806f2494047852101ba02a401b86d7022a27dc35d86a50992137c1aa800b04a6097c6f28629000235b4483893111da023425680c903d615d448c84eb109e216442a895d0ffa1f1c4a780ab03220d9c0b2816308be2b143118a7509420882047c925169a003406a89e9124a03f473986d7022a279c0478203015e072406e80a90b5a2ab426e841b0e661cec2648d6d11da213446d875102d73a6c49740fd988e249206ac00d124a04540ac8041188e0d5412f80d481bb00344928115075e311c1aa825f002a035603981d716990056020821102b100364928e69001a0ebc623400d924a2a7c48c81b5022a269c054837b04be39a436b8015006e27dc483800b1246003431488ed03d603542ba80c9011a094c189852108be2aa46e080e1109e216442a88530b5a08e44ae87c7129e21e431183670322179c53a8497098103566238e68815b39cc1d7811509be05ac0568daf039e158424c84ad02fd00de01b80a9814a247201bc6d7022a27dc01b8391076a0edc1d980a9135e037451840a981522c6c06a40a991fa1cbc7174037822a02a401b8001126212b407e8441123500de36b811513ee00dc4808a3113f603760ba8893001500de08a84ad006e0f1c000890a806f1b5c08a8a9f082236f40398041095a27dc06e808d006e05440fd800111e107ee36b811513ee32fa06ec8e5197e39fa054c6d7022a27dc14b83cb079a037451880a91b7a27f465f8e7f00e5037608a832501ba296c000891b082624ca0edc26d0daa0c3c44586850d1a2c7c35a873e82f71b0c618417586620d5426f825f02d5053617a87da82970c3c108838f004e22720a4c6db1a95019603283f882631174328882c81bf213c29140ab862e0a4a052c149046602ac4d381150dae28ac4f2814d13ee246475a815902a214841d780af0056248c77a8cbf18a2002c213890711da303428480a51b5e0f6c203808d062e0eec2ba893100ea09dc2d683470dce151c3f987fb101e26844b883970e6213c40b086690cda3112055c14904660d5c0bd80f5021a044441a80df0a42052c4928ea918f211c4483814312460c14098800b043e090c47d8b7b126216cc0558cad10ba21844428831107a18640e08dd3092a1884324892f0cda315c3b089e305de1f544768919063602dc0b18792826304c40fd89308263052412588fb001a037c119817b01ea14847548925021a050c491830518f2241c238814b022220d4055886510ba205444281c1125e1d844f182ef08aa23b448c83db16460c5c03a8130828711c458c8d9d139d037e0ed80df041e2c8c0bd814305420814109810d029208cc4928c7911da241c1318b2b10d21a9c017850102e9098e238869f1ab2274c490892283b709ac0a441759bce248a06fc50d02b605ec088883516f624a40a4802b015e05ec08680f504660d5c492884d18f2002c4988471120e087c12185b3015623ec2e0885d10c232b44918885107a037c30c8dd30c4223b4316866d02ea0c6c3ea417b93ca3ad40a681590a1a05244f28eb5029a05440158c51181a24c4492843f09f213dc28e80e501be034c476824313ee27b448388fb0d520f6c20383fd07a2064c207817b125e20743b084e0829b0524131804116460dea0a4c14d03b607f40a4414d8eb624c41888761125e053414d825d04be0a641338eb505a2249477a8545197e241c767847285a3045475e850885333ad4168829902a90a6e14d826d0082)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c0158749062214c42b98009000e24bc483825f00660f5401c4033800e24bc01583110ae6238429887491262241c062825f08e61e640a489251192230c11984270f8e214c01980399ae623b2019c5730a620314271818303ca032c07885ad17ae00f46e085088057001c49788e1120e03142868531089e24c43a585730db600261ed837506e60ff448c83bd08e62d3c05d82691249001e48388e1018a0bc41518919000e23ec18b845f00d5001e580865f1786099425f4005808201940038907000a248c00a84910056002401983fd12320c5c17889e308be23b403583bb11f603845e1865f046612fa019c90707fa246418b80328013241c470837b06fa03d436b86d5124a24c429384cb001224643738039125e33241de844f089a1d241068d7511d900e6178844e8057001c0028907002a1244491806500820c4c196891900722c8c015845f00d623ec6f88033925e00cc2b9850c80d70ee4021c23d01c100e6196891918a20c4c6e28b6f11f608cc22f83b901c100ae2b2892309220cb448c8313005624bc019c3bd0dc2117c6558d9901c2133426786470c9a0882015c37b0922314419886bb0d5e0c4c491844d038e00e4015843d03be145420d82df0eae278c10b8b6f04660422015c3e3070a1452002c005125e008e17881ba800b001c483806500820054002802307b62c8c20483fd006610c447d802b0af623b4654820900b206b4358824305c900ae47d8dc500ea00aa019c3fd081223ec5918dc500ea0f6c2b280330056159420489310db60ff448c8b23080e0f6c046834507d60854246804315c222f44d087290cce0c441c78b34808737146288749071e196420282af0bba18fc31d89c5149900ce2b288fb16463714628840900ea0ff420383db09ee13d4279802b068a0c8c1f58307074605fc2468659055e18f431f863b0d7a29341bb89c2805724641de831712621b6c046874b15c222f440789a1013e0e545d5807d0e5218c4492806b138a1f7c756800a8047001447d890711c20dec07a800912320ef4021837d0d4e1aec628824b1b8a09b4019801f004600ac2808521010e10ac6128513011e0954498408f811e23b42d0858f1a16384a047c0bd0121010e483800912320ef4370837b11c21b5c36a8925008624c2043c30707c6115203dc52b0365010e356869f089e11343a481d9038e2ec4021852b0b6626ac2b2842b09fd010e356869f07be0fb427f4009865a371c6e188ac800b241c1e984e3011a23843278005124a1b5c6e38919062e1b840048883111a221c40789830ffa230c70d870b017a0304059854b03de1e843dd8e7d04e620ea004c1af120d001648383d3052e141c2868009000a1d2415e891e80130f6c2048193126100161bd845500720014004825104da022c0214007884201940038c79138a249412488fb17f624c419b801511c201ec34f86a9172223b405f8be701462a3448c86e7005e021c49784c31ab21702043c5270c9e367a03dc01511c201940038c79138a2494293823317f63b04192838101ea050a003c041002a09b4003834b006e0c945ca801f01de271403d8bb2800f01941928041002a001c03dc69f0699001e003826d09de24bc6e380431232021c03d88fb0782023a048c1e51aca32c2047c4ef125e0b4c649833f0e920c44087892280f70cac64986870585019600a88e1123a003c00b839912450106186804080a30d842004041802a238448e8001001e005c4988923120e1b54192804111ba0bea020c25d04c200de76e817a8057314443f802b0e3d00be1e083bf069d00b63fc894f0c2d005e000838d0255005600a8037002e00342838ea911f6029448e891907660004498884d08e200b4129825f1572224444b8885108216bc0178907098e0bec039833f0082248c21f80a9140a273c61f84ec805f2ae444b88411122221444c87fd08e208f418b81af1ba60d1c3288649187e20fc3bb8273044d00b600a8037002e003428388fb014a247448c83b3000224c436a82d9005a0c941978c51120e00fc11e81db005e00ac0328d67087e21fc2b28169125e07043a887b700a1019635a8507109a3aa436a80f502220dbc0a1892310fe0db4147402d814a247400089310daa0b640068507002a00dc42680171d5223ec48c83b31a8e0e041be8075008203d41ed888b046631e40a18907124600b43278169125d00b618b847102fa06bc441880f10b637cc287851105aa1a5c2da8b2f0059014e541807a806f00342838ea9014a247400089310daa38cc01b80531a8e0e04020830f071e03d444580650466148418281431245014e052891d000224c436a86b518a200fc0ed814b163e0dec39f811113e900de129800d0a0e3aa447d80a5123a000449884711572224444b894b110a210401b8d47061e0e3c0328521060a248c2658a0508be2fc44e782290ca219242748c3f003208dc2a48946806f094c0068ab9112222141928c5106e2241c01f8037006308f44e78922802f23ec052891d000224c4006832d095a1be417080a7082600c46a380f504a6097401f830f011e24c420986f90daa38cc1c782110e82005c04880530331023e23885071d52000449886d5109a32b46c287690b5a22f43a087530e9224bc1e68a0680633144052891d000224c41708ee1014d005604780ad001600fc052891d0002) (ReplayFast.packedGroup 6 0x100429f89e9022e081c0a787390d1e0b1417388ed01361914136823308e2132c22f827f13e22ee4416857f01022444081871c81b71bb417b81230ce2036a091c6570ce20bdc1bc82a506f2195c37682f706fe0e3c07d80730d461a7c09140db8cae124a04dc2f70dda0564492403f866a0ccc00580db013600fc48e812f1c3100fe01f809b01b61ad4357800112620744147403f8136036c19a832d007d04be09789f2807f00fc0ad81510a26336a0e8ca53025f0e746c940df811a1b2c47f409b8d2a097c06f8203040e07dc102892f065a0c9c483823d04a60c4c327891d122204bc49a849d03a22abc22c85650135037e06f86a71cb21b92097c6b50d5e1d243a780e71261037e34a82030d5e0a8c4988a53025e1d4c3538695051a080c151893114a608bc06d820703ee122c35782a101be10640fa86b50d72190c1028327065a0c4c157425f80be05fc12f42af833624440e8c91d120e24bc491893503a10a8e1028296854319cc34a40eb81d623b214fc9f30749035611e80d4810b15cc04241858192061214dc4850fbd0a6610388ec852f000448e429585fe115a149c32311d90a4610688ec82371d8417c40338622046c019428b8ea60be2144c01100710a163608b068403038c2808921005206ba041c6a7138d00861e983bd11c224641028251050a32fc100800b00be068c0b98021091a066c0414201866a05c412e81a300b201844f9820109190a161288cbf161e095212cc1930d821c4435a845a81b30f9c1f28315127a0364214423f818a16041ea84f113161112105c64f08be031411e820b1d561a6c4a88d96841708f4327834310a9046e4f98215041500e66d38e030071040622f852f05110356327823e800711c418a808d0e360f1411e804b14c61fcc231895912ba03541b2862104ae09640808002814f117c2928471050a034c08d849f105629bc053847c8513032404f4135817a04d20f1c61103c6190a143c1eb0af625a466042858996117c0698ef084c31bbc1304283895612bc27d428182ae2462078c0f111f5014e14b805284f3235447d42779cca23ea135c2af11f5033e06788fa8183030447d4269897e23ea10dc21b11f503b607688fa84cf09e447d4265947a23ea131c2cb11f506fe14b81be84c3376447d422b845623ea010c02111f5020e04188fa8143028447d4141828223ea0eec1dd11f502d605a88fa84bf382c47d425d86d223ea12acc1d11f5094e14b88f884a30adc47d424f9c5e23ea125ce4311f509265b188fa82f30a5c0bc424796d623ea121cb0111f5089e62488fa844727e447d421f9be223ea10ec39f11f5086658888fa84032d1447d41ff952623ea0fdc9cd11f5016602c88fa80ab015447d41f3850623ea0f7c28911f5078e14388fa83c30a5c332405f80be23ea0efc28511f5076e14b829083af0b0447d41c7857e23ea030c06111f506d633188fa83670aec47d41af858623ea0cdc65911f5066633088fa8327197c47d417f849623ea0bec24311f505ee12388fa82eb093c47d416b860623ea0b4c24911f50566369838682af289447d410587b604144f9414d875e0ffa055cc230e15027e2c084f110b21ff405588531186213c11c8241011a1b8418b89d51306191c326809e82970a0447d4149847209045c64147857223ea0a1c21309fa23ea09dc53d091d04c625c813082571f9c285411b958a034c44141118ea2088a021c45f0085043e71883510e85043650c88fa81fb0d4425240f981f2086409e856901dd03e618a821c81e31bf410683f502e606a428c8059053d03be4a188c30fe6203c4ac83150e961b6c1f883bd15c20ab438c85771815038618e83f114d5037e37c8a530e8d03762b9870481ab1b3c3b440d38d9a11c442d895d189608a2068cb1f0e81032e2bd85ea8183196427340b38af602ca05dc415074d02ce0f589ac815b0b7439f40a990b613444c1854f0891029e25e878b1db1011e3598046814707840f98794813f133c266894681370ccc358887e812f0014048c337011f36dc47040878a6a238203dc005122101ae3608b7280bb15ec4444041891634f201ece3108d900e636e86df107100de190866a80670c441008450805f086404b896e80571d6c12a84b50801001e36189a513c231e476e834a800b019428680091262001c192800504ba019400a802f124a00cc4978265006e248c239802b1752246434f86a107fa36ea017c007000a00bc497803384ca13ba017c009126200cc48c86e7000e0c94032850900ea3b0419b800504ba094c00a88e10e9600e4119824918f223ec049805d005e282432783db117a230c4d0879b110e2f3458487290c3a16c433686690efa26dc233876e80730c942848037124600ac3a585730f32231c43e88c310a622f44d0895d101e14c43738075069602bc21d8b4f12fa078c34d8be500fa2e843114033800e0c94032800504be010400a83fd1ae60174768833f0d421a9407c402b8786066a004cd3300c9001e0328d33002a01040328005000e238448389311246097412f82530a1a008c497874b12460af447d800911da344c358844d07b62c8c1fe805905c62462004c5350e96023405e83d500f615ec0f28cd7196224946b685ad1ab222f446488c70a3e25743c2887d01ea189409d84770bdd001e6998007125e238448380c51262)) (q (ReplayFast.packedGroup 6 0x24446db894c815b0bfc0a340a7898a0ab400a8906808f077c1d64015815a04340bd892f15d623b406080af01ca248c00a891d04c624c40a1874b05fe1604550885510a6253c4618ac515f619141404015815a0434497817b15d623b406080e5124616040578329002a24442128001079e24c40b580c312320c7437080a701a224941d783510906145c35b8113008e34e420e40d188be149445440c38652077c37c815704320eb4322804502ba2b140c787c711190306056817b069502b677a824e814f1b3c370845f0b020f3c3a881eb022214bc65d8c3b14ce22f446386470c9a203c4ae887d107e295c68f8dad02c21de204fc1ad11d90206324863280ff337c460823080e3069c4764021824a0084767406b8b2223b2032c58f11d9007e0ba806b003e0094021c1fb05fe2a640a3403d8d4e1412015c14b096a089a004c395072e09f40b2829a80070cdc48e8935006a0a5c498802b00fe000c01e83af06a212341a4840507f614f425786750d1e27a40874003852e24c400180091221000e0158003091a0d24492807f052e24c448e808d006a004c4978471028a066403288990ffa010c038867504d5019623886210cce05ac34740438a7a06641a4808d006a05ac34786670c42225c42080650086123c20089230a42030a032c3450676248c23088ec800700d414b893101022d241ed8c1706f216b4009892f123a01fc492806512220c5437a86710c56023400180c10336078c1c7837f0756039c03989191bde1b8435186b7013e095c0c3885d0452248c2a284fe813f2ae462e88668103004c4978297123a0f244928065122224c437a86710d56020411c82571caa2ef455c4081862a18ac04680810fe61fe44a781c11ba606040cd89830c861b840f7891881030c5431583c9011a0d0402582410336190c13781ef12321b841ee83951026221c0c087d080570a5c498835d0dee121c01a802b12460fac03f830507fe11e4040853f01c611bc099407f852e24c403f891c81030fac1ae86f7014e277201ac311052e38ca015c45f09c600ac4158035015e124406488ed040e0fd404089250a4a027c20084b71b05027e1fa8561034d02061fb814c806b213c3f9845f002624bc4b78bf11232249401a88e10416003c299891d09e203c44cb403587ee004c497896f12320ebc28b811512220c544a68d9707923b3c078891c8057117c009892f12b200ac470803507ea155c47680c9010202b449882970436246404f85210a4a249428b80f5022a1c6448840ad806a0fd447680c9002600ac470892f1d9e15642ad8483124a034c55186d512210206327823d12a2061201ac02b11c2216c01a89190102084c05681e711d902b6009892f015a16b41fb8229124902b620083ff071e14844f980d5044d020637e8013125e0a5c48e893106ba03f449284cb0a4a034c35686d5117624444768581047500d601588e1011a004c49786e1062e00d414b89310dee03f414e892480a3344447640358056238418680688057203c4ac845f0a8e0234009892f0416003c0628533123a00144888315047e23b410680f1044e0fd448c83db077a1b844b783ef072e219c1ca8a730ff205740b3822503521eec3b78045002200d43ba401385ee00ac37883f30026087c604810b00a223844838923047a0064040891907722fcc3fc894f139d0146009821300a1026e097892480a3004c01583f305ee1c5422b88350d160142040c0330027004c174405b84e609d44a34043860a04ea015c01312620a5c02d8043005623b2034c21308ad010e17b831f1c2900ae0158033123100ae17b805b0cae1bbc11a89070236248c00989310776010c470802b046608f400282ff012224440d98bf304de1fcc40780e080570eec18b802a8087016c32b86ef0236084c17b8295120e0c5c49180c90085016e69e846b091900ae0648108803300146db40138032004c1ae8d3c8027016c00982f700561204091405b80320fcc69e401981b60204009805b0426036c17b806909aa0bdc009801900b600ac1bc883500e61a3c39d8a8680b7004c376828b05ee026c00c84b500b6026c17b8013003212d403480db09a9026e06d8081869202041f9848c8103004c1c78a2d0dda0bdc07d81230d3e0de4159405b80560fe41a8854080330bf45a840138dda0bdc00c808101360ce41a48b05091e03ec05686c10a7a238448e805b002502b633a80ad0d1d026e06d809b0919029e1ff84790a85026e04080190dda0bdc1ae83f307fe11e42a180fa8103006437682f71a7a0d741f9846507f60ffc23c8123124612dc33f853f013614940a7401981b602041ae8b9d0dda02041a8828b0a8202041a8892505ee1bb414589230102049418c80fb0b5a1a7c2e0822910ba22140538019139d020629080db0dda0bdc04084b706920e3c1d180d1022e0c140918923029e1cf433f867501f601cc35281cf0205053e17b869f0e72283404d8645025f11c41ec41238dda1d043a1869f0cfe2832068c6d501a1045e376808107460d2406d848d02a6020417b86ed07460e6c29d86890515040e2b1848c81031bb404082f70e821d0c34f82f701b6139433d8a0c8103247404082f701b6040c00788e104221394200410385ee1bb408140818dda0bdc0408103832e248a040c0db09ca1bb417b891d001e238458f8a530a42) (ReplayFast.packedGroup 6 0x39a01ec64d0c8e023418a893f009e25340af8220807720a43a8882110023374051844308520f7403a89190272051c50f403980221934323809b120e00fc03d893511c205ac3a88039117a23244638959104e1ff43e3887d01ce25341198241047200ec0f581d317de031c06c84bb00f2056201cc64d0c8e00fc03d875119d200e401e8e2d009e08e4063403d807e1d44674877310de208443b8c7119ba2fbc2148dad097614a42e180ca80731d445708919007e33a432686470c8a01ec58b81f3007208cc11081af0126017c00540398ea200fc6748829011a0c54085804f08b22084400887719ba028c221842900ea36b409c85210079004604d8907007e01ec49a87510252025404d890704720904119803f00f624d447087510af6004445e88c912b21ff401d894c802315ec58b8565014e00e448c801103e6024c00581470255025604d890704720904119803f00f624d43a8870d117a23244638959104e1ff43e3887d18e2253401d81eb01662fbc05b80d9002236b425d807910da14a4065818d0aa2170a01dc09b120e01ec49a88e102d60334049809510e20f7448c81f30016017c0a381af01ea04e4344803a8353026c483807b126a06a2051c435014506a62b9803f0ea214bc22f8b751876362c323864d0442042a0acca330319055629789f0829b1b0455280d318120534388414f8e221c4c0a6c06b1a7904ae0d680f5831e04e2062c925120e2444062892281870bfc06140bf8506316a001c12b01ea000c0a68151017e04b425a40bf829a385a055c0bf0b0214cc22f80aa8257000c0a78835029a113c07ac003027605340fd40c38522114a05dc345091d02d61ed812f0c2a2aea04dc01511c1000e03d8003123a0d5c47080cf05d9003636180eb0169000e00680050006070c483400d8026247405d8923036e026c283800d0006241c07a8507001a0ebc061811b1c66078c0ac8157035204b40f6841c81eb1a84608409b800a24bc71989110006241c04d858103ea249204dc9250996193c14c87870a4a03d409581f50aca100425b809a82571b442d683190406246418e86e108e204aa07ac0f502a9080e1a5807102ce31e20dbc1b71239078e10884a8836f248c00788e1000a06da09cc13903c601ca0dbc015036d06a6061811b0aaa05640d4815683eb132c292864f08be321a0f9c555021906b609c81e303ea027a0d4c2eb028601ca0ccc555029206a2086c33303590316062810d1859065e17f86a50d4e091c0d981af03e606640cb817100b2017c03984531666002a0dfc6f3050a06fc77941a5906a069207ec30d01f907e648f818708a207e422b417b82f6018404f41fb842a32420fcc30b027507461ed83e903a104e62aa81430271078e2aa814903c507de0698258827304e41d441f580b201ca013c1c70366009c03141ed875e053c6bd41d18aaa0742026c4b90099079e4a384c10dd634da0cfc19f064a0ac4176419f802e241a0a3c05f01d21aec353817f02d606bc0a388b103360e842468065033d078e0a583a683ab0a4c1f08291036306c404f41d18d8609dc1248edc82b3030c08d8158839f004c49741bd91c2003c48e40fd8522115a07ac0f501f904ee0a0813b00e506de0018906819f033c470400380062442026c6510af2013422e84a2812f1d840dd402d862a0c34009892308be1d840c981b5005a0144248402d832608f4322802d062a2b2c1a383b9012d06d611e80c9154e0f4451040978ec224641638096835b077c07d81730759056e28d81d502b506ae0b3825c835304b40a941838306085a0d3c183086d068e0c1843880c7060c03141a1834623b20cfc1ab11d906760fc88ec80b301644764199833e23b20cbc1a111d9017e02f88ec81d303a44764195841223b20c7c20311d9061e10288ec830b168c47640d781ae23b2030c06111d905ee2d088ec82eb1694476417382e623b20b8c19d11d905b60ca88ec82cf05c447641618e36108a0adc71b0835056639e893082af1d0449841538e7e24c20a8c7431261053e1bc8930829b0bcc4984149882a24c20a1c4171261050620689308277102c49841338ba224c2097c403126104b633a8930824719c4498411d8dea24c208dc6d31261036621780d8822f08f40a440a98d9a02a2059c3cf01650456244827882270d5c0964111879e0a1a087c3bd094d043629381bc821700fc5314109871209c206ac57501a90206374808081971d4406541038d5e047207ec52504fd02b60b480ac81f70ccc13340f193d209a2073c03f1ca9006619b8018819f0ac448e40678d5a1a7c1bf83ab18b501062c1857c807f019c01f80e7078e23b41e483b1078a096c0678041036a12342c880bb123209443588140819f07b405dc923001e238201fc0e7078e23b41d883c5007e01b402c8919017607bc0208265038d02ee03383c507620f1c47680e7007e2464101805908d2373c1e283b1078e23b401f8919019e080c1288254807f0ec448c83c711da00fc07386f3078a03c40b680730176019a078c3c711da00fc0738c7b14a6019a073c3c9125d031e06380b7128d036e75a85390a3a2292017c9a1101e0c5c1de808d005d035605f81e503210156036826500aa05fc0d740a386c60b2405140d38ea624c205dc14b017503460db8b8a81870d444984069861a0c4403440c1920e))) (q (q (ReplayFast.packedGroup 6 0x3744618887000e248c3278ac4801f003c001800d125e0cdc05c8001123a1d840098005061a115c22781bf03920584037818280272e640a786ef1415003e0078013125e0f5c006864f0036008e00389228037000c3a58cba8027049419e800c801f00343c3834b0466003c001874b0db6070c0428922801f2034006c00d0026000c37f8001123a013c034890700060f440074013925e000c000891d003224bc00989070072003200cc097124500360018001123a003400bc291006a0c3422b400d920e003449783d30006003e3a58766801b241c0018001123a0c34002823d00261d84028803e8007003c01189070062006c007800d0006005c0028019017a0f540f2857b1222030448f87f30ff6250c54a8781118604640c5892502ba046c02089190aaa04bc124822703320ea40ab81cb066a04cc039800b1b960152020c0bd03ca0f542bd818b011a1b84058810f02ca01043238773023e04043cf404382da0e9201dc0e9001500c6470800d123e00c200bc00f001a247c00b401b801e006c011c00d123e05a417f824308ae04bc09d80f10112022c05686390085007e360816908b62a1400f8c2e8037006c497800d0ec22a9409b401b925e00ec007800d0036000c49180050aea0bfc3b088e10326087c11580c5007e10f41198b25035e12c40d3401d85fe014200dc00d001e153400bc4251396014a008c3db1671003e006891f0096003c48c812f0389003e0258003001a008c4708017125e01ec48f830d00a6015c49186c3001e0f5c2bd81e50c9e1b8438588c90f8e02c436788bd023e230c44388c500b6007430c804d0c2e08dc22c877100d6006c3338b470022122c0d14011925e0f5c2bd864f0dc21c2c45e81e511921f1c058801d118a013446188870c3208dc00d86670ee2231c43e86cf023e0784246868f0a8e12dc3cf801100b9006e4ae880f063a1b3c040862306b2079a007c00300462384007811d0a6a01d2007c04b0006008c4708017125e01ec006891f061a014c36783d70af6193c370870b117a047c02b89230d86079446487c7016213244618887101e231418e805b00ea1224245862b0246068c007801d0c32013408d8237003501d602580030046238400b892f00f6003448f830d00a61b3c1eb857b0c9e1b8438588bd023e256402b89230d86079446487c70162230c4438785118a007430c804d0c2e08dc22c877100d601d43338b47091a151c2ab879f016a054203ac95d101e0c7436780810c4618840f3847506be04fa035c4c909f6140c21580af0a0e062c0b2879e80b714d4001405787ae193c37080aa80a7113c22b81950275005e006804b0ec22a94029802311c2000c04b80171245014e360814e8097008c025804f920e01ec4978005011e0512025c003001a008c3b08907047a001401fc90703762444016803d0922248c23f80f2807b241c03d808f09222b2a011c003001a008c01d891f03f20b1c49783d70af62464186864f0dc21c2c45e88c312ba221c30c8ac50c2e08cc491845915be1b0c07285390fde0b5c492800b059a2ae201dc00d0ec200c6018844f03fa114201cc23d0aea06d434d81548047241c11e800d0006029403d830d123e0c5402883d1036a248c011892f0c9e07042bd8883110e0aac42d88c3015e1c2c34b86e1123204bc4c08a8700e604b40cc81510d3e1ab408d85ad00ae249429084488047241c0018315001a0c3448f8051036a008a018c141034a04ea00dc15307b6079a00bcdb508be216442a87c7129e273c30b82a9054e0352006c00d123900464ae8ab910b6203c2388131063a02a41ad83590a1e144434b84d30bc60e54416846300b500360088017001a000c01881eb00f6001449787510c9e00e42bd88c91186231c4138785110e21f401d88e1010e033c45f8dad0036186430b801d046e11ec566813e807724bc01d81c3124500ee3278999007100c601888e100f60e2c176403198ca004600b800d000600c4497801100f500c601880238046248a018c07b120e0c540da40178076053448e8907002e23840068907047a247401d8aa501a601ec02587f9129e00c435f8185162e1c3c3228d3d0612014a018c91d00f6012c3fc894f006100ee0068003123a24bc03d80050ea2193c1e68011007606f447080cf1246067c0f880eb0d8600fc48c855506a60b5c1268c7909b6059c453803d0752046c0a18120807f0f743708432807b15540b386bd07520eb40a4864103b500ee001800d125e00ec006891d00f6000c0e1801080772474491892f0ea201ec0088787069608cc01d89190dc2021201dc787069631e41228c110d421a9c0bc816701060eb40a1814903b601cc244818f085a080a008c3cd0ea2241c49a804b062a250c5578823118615dc2b48d3115790036001800d123a004406981f7120e01ec0dd892308c21fec4b88aa8802305ac0698193154a053c38a869f02ea01ac24680050246004434781531292107a008c1f30022002c19a81aa8023017c0bf81fe801f10ac62d400d925e2474008800302d6003c491819f002e241c03d81690d8600341c5816f12320744076807715e2002c0578219008a0442008c92f123a004400140398ea215ec1e7870c802306a449180110c9a191c04d8907007e023403d8315126a1d4401c857b0ad21c0c41c803d007622f446487fd0132) (ReplayFast.packedGroup 5 0x2c5c0c3800d0002000c04d892f1222241c36d874b062a00746e683db004a24641de80270aca01c40d8815d0a7224941cb8b6d1af9009e1de83150002000c3a586db0d8e2b844c688bd1186256440789a1110e0e5c5e68d7d1712374c068809d02ee0daa012cb17030e002c4f9806500b2372c10e81a0803f1afc0c2800d030e2c5c04f80291506140c35981dc802f0064008c4e30013004c000c011124600240018001123a00340138017003e24bc2618090802f009c00480030002247400686db00f6001417f808f0056093c0b480af002e00b42c0891907861c2c45e88c9101e1f1c070826f015a06cc02284b3004a064403181d900de01b40b0844c804f000c0008069123900260018001123a0c44004400b813e01c4030805f02ce05cc2468027001500260018001123a03f4004802d80060004019891c801324640e78581005a241c064896f021e1fcc323864d101e002403d402d8786000c373800d013602ac015c003000224740068645062200aa004c3170776000c373800d07e201fc07082cf0011007e48380b9125e1d84130801e805705a417f824301e2115a004c2250011003e326800e804f1bec07d4023801a13ec05f802903ad008606b803a8037043410c86fd0df60184246401180060a5c03481cf00f600140038907062a23846db80030d960c44006816b0db6138c0088925003604241ea80bd0fe61fec3fc8959101e260c3c0894f1ba6008448c81050a6e00ac0ec83a5049605740c4402187e21c6466f839701ee095c0b2810680230c5400186cb0db6003429680ff08e233ec6d082570022030c1ed8447072620143f98883107a08b43108669030100461ea81350022044a00dc4d707c20c44149829103aa02ec1ff83f900ce329a00ac15b0a29004e00189230026238400a807b00922494002800d087a006c483824f02d2040c1a6869f0d4a329a00dc92308be000c03d86cb002a15cc00988e1000a1d2c36d833709220c545508c33109e2164323864d006e260c3fe84cd044200f200ac92f001a000c000891d0026238400282ff0326087c115876108fe0964062843d007e2c9411981af09622e5c0d3848d032e1c42009c00300260004491800d002a241c03d83150ae6000c3a586db011a2474010852f08be32ec3cc898d1876191c32688c3099e221c11089ce802701ec497800d0006000448e82ff002a241c016821f0ec20bbc08a801d04860a541078a1d004d003e2c1845d0fe21c2a006c00d004600c400180130db6193c00783d70155003e0078017802e006a018c01b11c2003c034401b852e000a009c1cf001f0034001800f0e961b6c32780071246)) (q (ReplayFast.packedGroup 3 0x34000853900161a9c34f86a10142264400a80db0ac2011a005c003052e003417f81b9002e038c28e817d03be002c01188631b95005e0018297001a0bfc6c486870401004e49285291485002e0ef817d036500260018297002e001449789110002000c3a5800d0026002400389070712009417f801b0042002c0ce8195003a01cc4f98dcb029605cc1d2400b85fe002c00f819b03de071c02c8171053d009648c83f1077a03e409e856901de00bc0e688bd0511007e005817b00ca123200ec19d032a088c4f980730296010c0e3401391c202940068011003a004c46f8185043d004e00e8001003e004a00ec8e10012) (ReplayFast.packedGroup 2 0x1400889231222000c14b80110032001c48383150006037c0048011000224bc36d874b0af60f5413d898d117a232446384c9101e26843fe887d02122384005891907e201f4070812703d20e5c3348163022e003c455400b80120004497857b00061d2c36d8297001a0bfc0098003052e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295635 : (runProg 6 (evenMask 217) (s2295635,get4 s2295635 0) p2295635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h60 h84 h92 h94 h116 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2295635 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,Z1582,Z2477⟩,⟨⟨(R u7 Z341 7),Z3764,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,(R (R u36 Z1842 36) u52 52),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨Z509,Z4018,Z509,Z509⟩,(R u84 Z1220 84),Z2167,Z3161⟩,⟨(R Z651 u69 69),(R Z1391 u92 92),Z2348,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z814 1),Z1604,(R (R u51 (R Z2615 u49 49) 51) u52 52)⟩,⟨⟨(R u65 Z415 65),Z3820,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1090,(R u37 Z1915 37),(R u121 Z2931 121)⟩,⟨⟨(R Z544 u67 67),Z4132,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u57 Z1251 57),Z2223,Z3219⟩,⟨Z696,Z1490,Z2373,Z3403⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3675,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u50 Z884 50),Z1628,(R u101 Z2745 101)⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,(R Z1127 u94 94),Z2052,(R u121 Z2979 121)⟩,⟨Z572,(R Z1310 u58 58),(R (R Z2273 u100 100) u124 124),Z3260⟩,⟨(R u7 Z725 7),Z1509,(R Z2407 u39 39),Z3452⟩⟩,⟨⟨⟨Z293,Z3721,Z293,Z293⟩,(R u84 Z997 84),(R u36 Z1727 36),(R u120 Z2795 120)⟩,⟨⟨Z480,(R (R Z3957 u60 60) u124 124),Z480,Z480⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨Z602,Z1362,(R u101 Z2317 101),(R u120 Z3305 120)⟩,⟨Z768,Z1556,Z2439,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1586,Z2484⟩,⟨⟨(R u71 Z362 71),Z3780,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u101 Z1892 101),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R Z519 u3 3),Z4032,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u120 Z1224 120),Z2183,(R Z3181 u58 58)⟩,⟨Z673,Z1397,Z2358,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),Z1608,(R u51 (R Z2620 u49 49) 51)⟩,⟨⟨(R u65 Z428 65),Z3833,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1095,(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,(R u121 Z1270 121),(R u36 Z2228 36),Z3233⟩,⟨(R Z702 u94 94),(R Z1496 u94 94),Z2377,Z3427⟩⟩,⟨⟨⟨Z261,Z3701,Z261,Z261⟩,(R u84 Z901 84),Z1632,(R u50 Z2760 50)⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,(R u7 Z1135 7),Z2064,(R u57 Z3011 57)⟩,⟨Z577,(R Z1314 u58 58),(R u37 Z2278 37),Z3264⟩,⟨(R u71 Z739 71),Z1513,Z2412,Z3467⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3746,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u116 (R u84 Z1006 84) 116),(R u50 Z1732 50),(R u51 Z2817 51)⟩,⟨⟨Z484,Z3964,Z484,Z484⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R u57 Z3123 57)⟩,⟨(R Z625 u5 5),Z1366,Z2332,Z3318⟩,⟨Z773,Z1560,Z2458,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1591,(R u121 Z2532 121)⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u57 Z2919 57)⟩,⟨⟨Z525,(R (R Z4047 u60 60) u124 124),Z525,Z525⟩,(R u120 Z1228 120),Z2195,(R Z3206 u94 94)⟩,⟨Z678,Z1447,Z2365,Z3375⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,Z859,Z1612,(R u37 Z2716 37)⟩,⟨⟨Z441,Z3840,Z441,Z441⟩,Z1101,(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z552,(R (R Z4166 u60 60) u124 124),Z552,Z552⟩,(R u121 Z1277 121),Z2236,Z3237⟩,⟨(R u7 Z710 7),Z1501,Z2385,Z3434⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3708,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z915 u114 114),(R (R Z1655 u92 92) u94 94),(R u50 Z2772 50)⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,(R u7 Z1143 7),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨(R Z593 u92 92),(R Z1338 u92 92),(R u37 Z2291 37),Z3280⟩,⟨(R u71 Z746 71),Z1517,Z2420,Z3483⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R u51 (R u36 Z1773 36) 51),(R u120 Z2834 120)⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,Z1196,(R Z2143 u58 58),(R u121 Z3137 121)⟩,⟨Z631,Z1381,Z2340,Z3323⟩,⟨Z777,Z1566,Z2462,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3609,(R u1 Z43 1),(R u1 Z43 1)⟩,Z807,Z1597,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z396 1),Z3792,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1077,(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z535,(R (R Z4062 u60 60) u124 124),Z535,Z535⟩,(R u57 Z1244 57),Z2219,(R Z3210 u94 94)⟩,⟨Z683,Z1471,Z2369,Z3386⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3665,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u50 Z873 50),Z1616,(R u101 Z2736 101)⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,(R Z1123 u94 94),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨Z567,Z1290,Z2253,Z3255⟩,⟨(R u7 Z719 7),Z1505,Z2394,Z3443⟩⟩,⟨⟨⟨Z287,Z3715,Z287,Z287⟩,(R u51 Z935 51),Z1712,(R u120 Z2783 120)⟩,⟨⟨Z476,Z3942,Z476,Z476⟩,Z1151,(R u121 Z2096 121),Z3105⟩,⟨(R Z597 u92 92),Z1346,(R u101 Z2307 101),(R u120 Z3298 120)⟩,⟨Z758,Z1525,(R Z2432 u103 103),Z3503⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3760,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1038,(R u36 Z1827 36),(R (R Z2858 u103 103) u115 115)⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,(R u84 Z1213 84),Z2159,(R u121 Z3144 121)⟩,⟨Z644,Z1387,Z2344,Z3328⟩,⟨Z787,Z1572,Z2472,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3575,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1583,Z2479⟩,⟨⟨(R u7 Z342 7),Z3775,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1053,(R (R u36 Z1843 36) u52 52),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,(R u120 (R u84 Z1221 84) 120),Z2168,Z3166⟩,⟨Z652,(R Z1392 u92 92),Z2349,Z3338⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z817 1),Z1605,(R (R u51 (R Z2616 u49 49) 51) u52 52)⟩,⟨⟨(R u65 Z418 65),Z3823,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1091,Z1931,(R u121 Z2932 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z4137 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1253 57),Z2224,Z3225⟩,⟨(R Z699 u94 94),Z1493,Z2374,Z3412⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3689,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u84 Z891 84),Z1629,Z2748⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,(R Z1128 u94 94),(R u120 Z2053 120),(R u121 Z2982 121)⟩,⟨Z573,(R Z1311 u58 58),(R (R Z2274 u100 100) u124 124),Z3261⟩,⟨Z728,Z1510,(R Z2408 u39 39),Z3454⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3722,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z999 84),(R u50 (R u36 Z1728 36) 50),Z2799⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,(R u71 Z1169 71),Z2117,(R u57 Z3116 57)⟩,⟨Z605,Z1363,Z2325,(R u120 Z3310 120)⟩,⟨Z770,Z1557,Z2443,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3585,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1588,Z2485⟩,⟨⟨(R u71 Z365 71),Z3782,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1060,(R u101 Z1901 101),(R u120 Z2901 120)⟩,⟨⟨Z520,Z4033,Z520,Z520⟩,(R u84 Z1225 84),Z2191,(R Z3183 u58 58)⟩,⟨Z675,Z1400,Z2359,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),Z1609,Z2700⟩,⟨⟨(R u65 Z430 65),Z3835,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1097,(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨Z549,(R (R Z4150 u60 60) u124 124),Z549,Z549⟩,(R u121 Z1271 121),Z2230,Z3234⟩,⟨(R Z703 u94 94),(R Z1497 u94 94),Z2379,Z3430⟩⟩,⟨⟨⟨Z264,Z3703,Z264,Z264⟩,(R u84 Z902 84),Z1641,Z2762⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,(R u7 Z1137 7),(R u57 Z2067 57),(R u57 Z3012 57)⟩,⟨Z579,(R (R Z1335 u92 92) u94 94),(R u37 Z2281 37),Z3267⟩,⟨(R u71 Z740 71),Z1514,Z2414,Z3469⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3752,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u116 (R u84 Z1012 84) 116),Z1756,Z2821⟩,⟨⟨Z485,Z3973,Z485,Z485⟩,(R u71 Z1175 71),(R Z2140 u58 58),(R u57 Z3124 57)⟩,⟨Z626,Z1367,Z2333,Z3319⟩,⟨Z774,Z1562,Z2459,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1592,(R (R (R Z2537 u97 97) u114 114) u115 115)⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,(R Z1073 u69 69),(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨Z526,Z4048,Z526,Z526⟩,Z1235,Z2203,(R Z3207 u94 94)⟩,⟨Z679,Z1462,Z2366,Z3382⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,Z864,Z1613,(R Z2722 u49 49)⟩,⟨⟨Z443,Z3841,Z443,Z443⟩,Z1103,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,(R u121 Z1279 121),(R u36 Z2238 36),Z3247⟩,⟨(R u7 Z713 7),Z1502,Z2388,Z3436⟩⟩,⟨⟨⟨Z284,Z3710,Z284,Z284⟩,Z917,(R Z1656 u94 94),Z2773⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,(R u7 Z1145 7),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨Z594,(R Z1339 u94 94),(R u37 Z2294 37),(R u120 Z3292 120)⟩,⟨(R u71 Z748 71),Z1518,Z2424,Z3486⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3757,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1028,(R u36 Z1819 36),(R u120 Z2836 120)⟩,⟨⟨Z492,Z3999,Z492,Z492⟩,(R (R Z1205 u20 20) u56 56),Z2144,(R u121 Z3138 121)⟩,⟨Z635,Z1384,Z2341,Z3324⟩,⟨Z778,Z1568,Z2463,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1598,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1079,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,(R u57 Z1245 57),(R Z2220 u99 99),Z3211⟩,⟨Z685,Z1472,Z2370,Z3388⟩⟩,⟨⟨⟨Z178,Z3666,Z178,Z178⟩,Z881,Z1618,(R u101 Z2738 101)⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,(R Z1124 u94 94),(R u36 Z2029 36),(R u121 Z2944 121)⟩,⟨Z568,Z1291,Z2256,Z3257⟩,⟨(R u7 Z720 7),Z1506,Z2401,Z3445⟩⟩,⟨⟨⟨Z288,Z3716,Z288,Z288⟩,(R (R Z938 u3 3) u20 20),(R u36 Z1723 36),Z2788⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨(R Z598 u92 92),Z1349,(R u101 Z2310 101),(R u120 Z3299 120)⟩,⟨Z759,Z1553,(R Z2433 u103 103),Z3505⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3761,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1041,(R u36 Z1831 36),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z499,(R (R Z4014 u60 60) u124 124),Z499,Z499⟩,(R u120 (R u84 Z1215 84) 120),Z2164,(R u121 Z3149 121)⟩,⟨(R Z646 u69 69),(R Z1388 u92 92),Z2345,Z3333⟩,⟨Z788,Z1579,Z2473,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1584,Z2480⟩,⟨⟨(R u7 Z344 7),Z3776,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R Z514 u3 3),Z4026,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1222,Z2169,(R Z3179 u58 58)⟩,⟨Z659,Z1393,Z2351,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z823 1),Z1606,(R (R u51 (R Z2618 u49 49) 51) u52 52)⟩,⟨⟨(R u65 Z422 65),Z3824,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1092,(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨Z546,(R (R Z4144 u60 60) u124 124),Z546,Z546⟩,(R u121 Z1265 121),(R u36 Z2225 36),Z3231⟩,⟨Z700,(R Z1494 u94 94),Z2375,Z3424⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,(R u84 Z892 84),Z1630,Z2753⟩,⟨⟨Z456,Z3877,Z456,Z456⟩,Z1129,(R u120 Z2057 120),Z2999⟩,⟨Z574,(R Z1312 u58 58),(R (R Z2275 u100 100) u124 124),Z3262⟩,⟨(R u71 Z733 71),Z1511,Z2409,Z3456⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3724,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u116 (R u84 Z1000 84) 116),Z1730,(R Z2804 u114 114)⟩,⟨⟨Z482,Z3962,Z482,Z482⟩,(R u71 Z1171 71),Z2122,(R u57 Z3117 57)⟩,⟨Z609,Z1364,Z2329,(R Z3313 u124 124)⟩,⟨Z771,Z1558,Z2456,Z3534⟩⟩⟩,⟨⟨⟨⟨Z35,Z3586,Z35,Z35⟩,Z800,Z1589,Z2486⟩,⟨⟨(R u71 Z368 71),Z3783,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1064,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,(R u120 (R u84 Z1226 84) 120),Z2193,(R Z3184 u58 58)⟩,⟨Z676,Z1406,Z2361,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),Z1610,(R u37 Z2703 37)⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,Z1098,(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,(R u121 Z1274 121),(R u36 Z2232 36),Z3235⟩,⟨(R Z704 u94 94),(R Z1498 u94 94),Z2382,Z3432⟩⟩,⟨⟨⟨Z267,Z3706,Z267,Z267⟩,(R u84 Z904 84),(R (R Z1653 u92 92) u94 94),(R u50 Z2770 50)⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R u57 (R u51 Z3013 51) 57)⟩,⟨Z581,(R (R Z1336 u92 92) u94 94),(R u37 Z2285 37),Z3268⟩,⟨(R u71 Z742 71),Z1515,Z2415,Z3471⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3753,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1017 84) u92 92),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u51 Z2824 51)⟩,⟨⟨Z486,(R (R Z3977 u60 60) u124 124),Z486,Z486⟩,Z1182,(R Z2141 u58 58),(R u121 Z3132 121)⟩,⟨Z628,Z1378,Z2335,Z3321⟩,⟨Z775,Z1563,Z2460,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,Z804,Z1594,(R u50 Z2560 50)⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R u57 Z1239 57),(R Z2217 u99 99),(R Z3208 u94 94)⟩,⟨Z680,Z1469,Z2367,Z3384⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3661,(R u36 Z156 36),(R u36 Z156 36)⟩,Z869,Z1614,(R u101 Z2729 101)⟩,⟨⟨Z444,Z3854,Z444,Z444⟩,Z1109,Z1957,(R u121 Z2941 121)⟩,⟨Z558,(R u121 Z1280 121),(R u36 Z2241 36),Z3251⟩,⟨(R u7 Z714 7),Z1503,Z2389,Z3437⟩⟩,⟨⟨⟨Z285,Z3712,Z285,Z285⟩,(R u51 Z930 51),(R Z1657 u92 92),(R Z2777 u56 56)⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,(R u7 Z1148 7),(R Z2086 u33 33),(R u121 Z3038 121)⟩,⟨(R Z595 u92 92),(R (R Z1340 u92 92) u94 94),Z2299,Z3293⟩,⟨(R u71 Z749 71),Z1519,Z2427,Z3500⟩⟩,⟨⟨⟨Z334,Z3758,Z334,Z334⟩,Z1032,(R u36 Z1822 36),(R u120 Z2841 120)⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,(R u84 Z1209 84),Z2155,(R u121 Z3142 121)⟩,⟨Z637,Z1385,Z2342,Z3325⟩,⟨Z780,Z1569,Z2465,Z3564⟩⟩⟩,⟨⟨⟨⟨Z61,Z3613,Z61,Z61⟩,Z810,Z1600,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u1 Z405 1),Z3806,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1080,(R u37 Z1912 37),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R Z540 u67 67),(R (R Z4076 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1248 57),(R Z2221 u99 99),Z3213⟩,⟨Z687,Z1485,Z2371,Z3390⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3668,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u50 Z882 50),Z1624,(R u101 Z2740 101)⟩,⟨⟨Z452,Z3873,Z452,Z452⟩,Z1125,(R (R Z2035 u39 39) u56 56),(R u121 Z2945 121)⟩,⟨Z569,Z1302,Z2262,Z3258⟩,⟨(R u7 Z722 7),Z1507,(R Z2404 u39 39),Z3446⟩⟩,⟨⟨⟨Z289,Z3718,Z289,Z289⟩,(R u84 Z945 84),(R u50 (R u36 Z1724 36) 50),(R u120 Z2793 120)⟩,⟨⟨Z478,Z3945,Z478,Z478⟩,(R u71 Z1163 71),(R u121 Z2102 121),(R u57 Z3110 57)⟩,⟨Z599,Z1352,(R u101 Z2311 101),Z3300⟩,⟨Z761,Z1554,(R Z2434 u103 103),Z3521⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3762,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R (R u36 Z1839 36) u52 52),(R u120 Z2887 120)⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,(R u120 Z1217 120),Z2165,(R u121 Z3150 121)⟩,⟨(R Z647 u69 69),(R Z1389 u92 92),Z2346,Z3334⟩,⟨Z790,Z1580,Z2474,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1585,Z2482⟩,⟨⟨(R u71 Z361 71),Z3778,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1056,(R u101 Z1891 101),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R Z515 u3 3),(R (R Z4031 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u120 Z1223 120),Z2170,(R Z3180 u58 58)⟩,⟨Z665,Z1395,Z2356,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z833 u49 49),Z1607,(R (R u51 Z2619 51) u52 52)⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1094,(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,(R u121 Z1268 121),Z2227,Z3232⟩,⟨(R Z701 u94 94),(R Z1495 u94 94),Z2376,Z3425⟩⟩,⟨⟨⟨Z259,Z3696,Z259,Z259⟩,Z895,Z1631,(R u50 Z2758 50)⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,(R u7 Z1132 7),(R (R Z2059 u100 100) u103 103),(R u57 (R u51 Z3010 51) 57)⟩,⟨Z576,(R Z1313 u58 58),Z2276,Z3263⟩,⟨(R u71 Z736 71),Z1512,Z2411,Z3458⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3739,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u116 (R u84 Z1003 84) 116),(R u50 Z1731 50),Z2806⟩,⟨⟨Z483,Z3963,Z483,Z483⟩,(R u71 Z1172 71),Z2124,(R u57 Z3118 57)⟩,⟨(R Z621 u5 5),Z1365,Z2330,Z3317⟩,⟨Z772,Z1559,Z2457,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1590,Z2487⟩,⟨⟨(R u71 Z369 71),Z3784,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1067,Z1905,(R u120 Z2909 120)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u120 (R u84 Z1227 84) 120),Z2194,Z3205⟩,⟨Z677,(R (R Z1418 u20 20) u60 60),Z2362,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z856 65),Z1611,(R u37 Z2710 37)⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,Z1100,(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨Z551,(R (R Z4165 u60 60) u124 124),Z551,Z551⟩,(R u121 Z1276 121),(R u36 Z2234 36),Z3236⟩,⟨Z705,Z1499,Z2383,Z3433⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3707,(R Z269 u5 5),(R Z269 u5 5)⟩,Z907,(R (R Z1654 u92 92) u94 94),(R u50 Z2771 50)⟩,⟨⟨Z467,Z3882,Z467,Z467⟩,(R u7 Z1141 7),(R u57 Z2074 57),(R u57 (R u51 Z3014 51) 57)⟩,⟨Z590,(R (R Z1337 u92 92) u94 94),(R u37 Z2290 37),Z3274⟩,⟨(R u71 Z745 71),Z1516,Z2418,Z3477⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R (R (R Z1761 u97 97) u100 100) u114 114),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,Z1184,(R Z2142 u58 58),(R u121 Z3136 121)⟩,⟨Z629,Z1379,Z2339,Z3322⟩,⟨Z776,Z1565,Z2461,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3604,(R u1 Z42 1),(R u1 Z42 1)⟩,Z806,Z1595,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z392 1),Z3791,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,(R u57 Z1242 57),(R Z2218 u99 99),(R Z3209 u94 94)⟩,⟨Z682,Z1470,Z2368,Z3385⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3663,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u50 Z871 50),Z1615,(R u101 Z2732 101)⟩,⟨⟨Z446,Z3861,Z446,Z446⟩,Z1121,Z2011,(R u121 Z2942 121)⟩,⟨Z560,Z1288,Z2250,Z3252⟩,⟨(R u7 Z716 7),Z1504,Z2392,Z3439⟩⟩,⟨⟨⟨Z286,Z3713,Z286,Z286⟩,(R u51 Z932 51),(R (R Z1658 u92 92) u94 94),(R u120 Z2781 120)⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,(R u7 Z1149 7),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨(R Z596 u92 92),Z1341,(R u101 Z2304 101),Z3294⟩,⟨(R u71 Z751 71),Z1520,(R Z2430 u103 103),Z3501⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3759,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1034,(R u36 Z1825 36),Z2847⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,Z1210,Z2156,(R u121 Z3143 121)⟩,⟨Z641,Z1386,Z2343,Z3327⟩,⟨Z785,Z1571,Z2466,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,Z1603,(R u51 Z2613 51)⟩,⟨⟨Z410,Z3816,Z410,Z410⟩,Z1088,(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨(R Z541 u67 67),Z4077,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1250 57),(R Z2222 u99 99),Z3214⟩,⟨Z693,Z1487,Z2372,Z3401⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3670,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u50 Z883 50),Z1627,(R u101 Z2742 101)⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,(R Z1126 u94 94),(R u120 Z2051 120),(R u121 Z2978 121)⟩,⟨Z571,Z1305,(R (R Z2270 u100 100) u124 124),Z3259⟩,⟨(R u7 Z723 7),Z1508,(R Z2406 u39 39),Z3449⟩⟩,⟨⟨⟨Z290,Z3719,Z290,Z290⟩,(R u84 Z948 84),(R u50 (R u36 Z1726 36) 50),(R u120 Z2794 120)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R u71 Z1165 71),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z600,Z1358,(R u101 Z2313 101),(R u120 Z3304 120)⟩,⟨Z764,Z1555,Z2435,Z3524⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3763,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,(R (R u36 Z1841 36) u52 52),(R u120 Z2888 120)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R u84 Z1219 84),Z2166,Z3158⟩,⟨(R Z649 u69 69),(R Z1390 u92 92),Z2347,Z3335⟩,⟨Z791,Z1581,Z2476,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295635 ok2295635)
