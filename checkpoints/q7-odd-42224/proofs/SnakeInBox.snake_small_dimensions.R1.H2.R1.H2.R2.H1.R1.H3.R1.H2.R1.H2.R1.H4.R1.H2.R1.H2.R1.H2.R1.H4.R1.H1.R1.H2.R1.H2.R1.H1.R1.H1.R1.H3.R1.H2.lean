import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s818196 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3825655849) (lf 7315693645) (lf 141839281831940)) (node (lf 46731190542357) (lf 1630279) (lf 138004414546106) (lf 46731190542357)) (node (lf 4228112407) (lf 9003002017000365523092) (lf 3547567) (lf 4228112407)) (node (lf 97318121824421) (lf 6778806307) (lf 3473791) (lf 97318121824421))) (node (node (lf 1122313) (lf 1548349) (lf 16040943847) (lf 1122313)) (node (lf 30238650343447) (lf 8560262138234951729288) (lf 3326211) (lf 30238650343447)) (node (lf 2214797329) (lf 48934106603545) (lf 3490133) (lf 2214797329)) (node (lf 8707709976289488437388) (lf 9003074085041039229124) (lf 1753174) (lf 8707709976289488437388))) (node (node (lf 110512261243017) (lf 4228309023) (lf 811091) (lf 110512261243017)) (node (lf 1253401) (lf 15906480325) (lf 3277079) (lf 1253401)) (node (lf 125905424130211) (lf 12765570287955625000986) (lf 3539297) (lf 125905424130211)) (node (lf 3288702993) (lf 1071983720075411622) (lf 3288702993) (lf 3288702993))) (node (node (lf 9731940489) (lf 1441185969377509408) (lf 958549) (lf 9731940489)) (node (lf 972865490711117960) (lf 14698602707) (lf 3211569) (lf 972865490711117960)) (node (lf 127005338443943) (lf 1826911) (lf 3482023) (lf 127005338443943)) (node (lf 12282388627) (lf 15638241449) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 10872832132) (lf 1531963) (lf 15906726117) (lf 10872832132)) (node (lf 10182981046450943836164) (lf 14362935495) (lf 208914994659388) (lf 10182981046450943836164)) (node (lf 10671579287) (lf 103367511432038939215151126) (lf 3490121) (lf 10671579287)) (node (lf 1044931881915941000) (lf 15772475619) (lf 1277980) (lf 1044931881915941000))) (node (node (lf 40133852274697) (lf 103916399599773) (lf 1958065) (lf 40133852274697)) (node (lf 10256777031044749778962) (lf 181426532859980) (lf 3514795) (lf 10256777031044749778962)) (node (lf 88521290514576) (lf 5973385289) (lf 3424599) (lf 88521290514576)) (node (lf 7449468971) (lf 9003074085041038983332) (lf 117659958689846) (lf 7449468971))) (node (node (lf 95118293049477) (lf 105015575691422) (lf 2007267) (lf 95118293049477)) (node (lf 31337759301641) (lf 5436416017) (lf 3424537) (lf 31337759301641)) (node (lf 125905424130181) (lf 9224371956933029675162) (lf 3457381) (lf 125905424130181)) (node (lf 11879702701) (lf 57731273269289) (lf 11879702701) (lf 11879702701))) (node (node (lf 11879587985) (lf 55531042054213) (lf 16443547861) (lf 11879587985)) (node (lf 102814874558611) (lf 46734814781461) (lf 3424567) (lf 102814874558611)) (node (lf 127005875364007) (lf 778271) (lf 3219847) (lf 127005875364007)) (node (lf 93694038668630720082395158) (lf 1908905) (lf 93694038668630720082395158) (lf 93694038668630720082395158)))) (node (node (node (lf 10000343173) (lf 138001528610971) (lf 15906676909) (lf 10000343173)) (node (lf 117108525703317) (lf 44535120453701) (lf 7449862207) (lf 117108525703317)) (node (lf 14966579351) (lf 999917878962176198) (lf 3342667) (lf 14966579351)) (node (lf 129205167038635) (lf 59930430971941) (lf 117659019165736) (lf 129205167038635))) (node (node (lf 92918464454789) (lf 4228341807) (lf 1712305) (lf 92918464454789)) (node (lf 100615985504407) (lf 1679437) (lf 3244303) (lf 100615985504407)) (node (lf 11476983971) (lf 14564384981) (lf 3359067) (lf 11476983971)) (node (lf 11745452199) (lf 108203214755541699262988326) (lf 117661971955796) (lf 11745452199))) (node (node (lf 1302673) (lf 4228325425) (lf 2056403) (lf 1302673)) (node (lf 84626873552489231146975240) (lf 1728595) (lf 3195163) (lf 84626873552489231146975240)) (node (lf 30239321546787) (lf 6241869909) (lf 3457383) (lf 30239321546787)) (node (lf 11879686289) (lf 128108608659625) (lf 11879686289) (lf 11879686289))) (node (node (lf 1812111379) (lf 125908377215173) (lf 7986798679) (lf 1812111379)) (node (lf 120409073868947) (lf 102762974708232082422267924) (lf 3359035) (lf 120409073868947)) (node (lf 26940786663461) (lf 14967029918) (lf 3441021) (lf 26940786663461)) (node (lf 93696104730989123407757334) (lf 7449976939) (lf 93696104730989123407757334) (lf 93696104730989123407757334)))) (node (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 7449960551) (lf 11074183301)) (node (lf 1237015) (lf 99135754527527676485877768) (lf 3195139) (lf 1237015)) (node (lf 2214830105) (lf 999917328870719638) (lf 3375445) (lf 2214830105)) (node (lf 6936768500368374268044) (lf 107598678058756990325784612) (lf 1490998) (lf 6936768500368374268044))) (node (node (lf 110512261111941) (lf 516143) (lf 958515) (lf 110512261111941)) (node (lf 118209782145171) (lf 7315497029) (lf 3227925) (lf 118209782145171)) (node (lf 55528357404707) (lf 14564368585) (lf 3440993) (lf 55528357404707)) (node (lf 16040583343) (lf 1071984270166999238) (lf 16040583343) (lf 16040583343))) (node (node (lf 5435957257) (lf 3825606689) (lf 1728691) (lf 5435957257)) (node (lf 7969714099905612644488) (lf 6107619411) (lf 3457321) (lf 7969714099905612644488)) (node (lf 56628540153895) (lf 761933) (lf 3211631) (lf 56628540153895)) (node (lf 3691405347) (lf 15638257833) (lf 3691405347) (lf 3691405347))) (node (node (lf 7748434236364146507923) (lf 125908377182341) (lf 1908953) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 9003002018649834406084) (lf 3408193) (lf 8117414157133615939732)) (node (lf 89464347826477860678582308) (lf 1585318751787155488) (lf 3359103) (lf 89464347826477860678582308)) (node (lf 104465887019158) (lf 9224444023324234498218) (lf 104465887019158) (lf 104465887019158))))) (node (node (node (node (lf 1204357) (lf 3825655833) (lf 7315693613) (lf 1204357)) (node (lf 46730922074117) (lf 56630687899719) (lf 7315628093) (lf 46730922074117)) (node (lf 10805829783) (lf 9003002018649834291348) (lf 3227975) (lf 10805829783)) (node (lf 1044931881915957412) (lf 15504023779) (lf 3506559) (lf 1044931881915957412))) (node (node (lf 22541666164741) (lf 499771) (lf 16040911023) (lf 22541666164741)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 3350935) (lf 47830836387863)) (node (lf 270361) (lf 5973401673) (lf 3539285) (lf 270361)) (node (lf 1433647) (lf 9003074085041039229092) (lf 1867876) (lf 1433647))) (node (node (lf 900803498022609028) (lf 105015911309487) (lf 811059) (lf 900803498022609028)) (node (lf 13745439023113) (lf 15906611405) (lf 3326231) (lf 13745439023113)) (node (lf 125905692565667) (lf 14967087323) (lf 3375461) (lf 125905692565667)) (node (lf 3288670225) (lf 1908841) (lf 3288670225) (lf 3288670225))) (node (node (lf 10805715085) (lf 1441184869865881632) (lf 7852564565) (lf 10805715085)) (node (lf 10404224882845128286226) (lf 14430134419) (lf 3309873) (lf 10404224882845128286226)) (node (lf 127005875314855) (lf 6376087639) (lf 3252619) (lf 127005875314855)) (node (lf 12550824099) (lf 15638241481) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 1089541) (lf 11584834534455804051498) (lf 15906726061) (lf 1089541)) (node (lf 86321931657363) (lf 15436677319) (lf 208914457788476) (lf 86321931657363)) (node (lf 12819095707) (lf 103367511405016791359471638) (lf 3195211) (lf 12819095707)) (node (lf 10994736874783114616866) (lf 15504007331) (lf 1376296) (lf 10994736874783114616866))) (node (node (lf 40134926016521) (lf 12684984476) (lf 1941681) (lf 40134926016521)) (node (lf 10256777044239291965458) (lf 1794253) (lf 3547567) (lf 10256777044239291965458)) (node (lf 88521290481808) (lf 5973385241) (lf 3473751) (lf 88521290481808)) (node (lf 7449468967) (lf 1892455) (lf 126456051843126) (lf 7449468967))) (node (node (lf 112711552966797) (lf 4228358201) (lf 2007251) (lf 112711552966797)) (node (lf 31338296188949) (lf 1513254010118275088) (lf 3473689) (lf 31338296188949)) (node (lf 125905692565637) (lf 1810525) (lf 3506533) (lf 125905692565637)) (node (lf 11879702697) (lf 57731139051561) (lf 11879702697) (lf 11879702697))) (node (node (lf 14027071633) (lf 55530236715013) (lf 974951) (lf 14027071633)) (node (lf 120409073885339) (lf 102762974726248130400632900) (lf 3473719) (lf 120409073885339)) (node (lf 819750800968704162) (lf 6376087639) (lf 3375485) (lf 819750800968704162)) (node (lf 93696104730989123407855654) (lf 15638012073) (lf 93696104730989123407855654) (lf 93696104730989123407855654)))) (node (node (node (lf 11074084997) (lf 138001260044443) (lf 15906480301) (lf 11074084997)) (node (lf 117108257235077) (lf 44535120437257) (lf 210014640652382) (lf 117108257235077)) (node (lf 14966841503) (lf 999917878962176150) (lf 3178833) (lf 14966841503)) (node (lf 1053937981860438178) (lf 59930162274341) (lf 1409068) (lf 1053937981860438178))) (node (node (lf 110510650499205) (lf 516155) (lf 1071986469257216176) (lf 110510650499205)) (node (lf 118208171548823) (lf 5436448837) (lf 3260687) (lf 118208171548823)) (node (lf 8338730055520019054755) (lf 119311441764505) (lf 3318163) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 128108608413863) (lf 125358553464916) (lf 12819226795))) (node (node (lf 11678236816) (lf 4228325409) (lf 2056371) (lf 11678236816)) (node (lf 84628054252200188107210772) (lf 5839167571) (lf 3375401) (lf 84628054252200188107210772)) (node (lf 56627600613411) (lf 6241869853) (lf 3506535) (lf 56627600613411)) (node (lf 11879653521) (lf 1908967) (lf 11879653521) (lf 11879653521))) (node (node (lf 1812127763) (lf 125907571875973) (lf 7986798647) (lf 1812127763)) (node (lf 1286173) (lf 102762974726248130400518164) (lf 3522875) (lf 1286173)) (node (lf 22542605918217) (lf 6376071201) (lf 3473789) (lf 22542605918217)) (node (lf 93696104730988573316399126) (lf 7449960491) (lf 93696104730988573316399126) (lf 93696104730988573316399126)))) (node (node (node (lf 13221666949) (lf 9224227824150619963546) (lf 7449960495) (lf 13221666949)) (node (lf 17044108140563) (lf 99135754527527676485861384) (lf 3227907) (lf 17044108140563)) (node (lf 2214830105) (lf 1777753) (lf 3391829) (lf 2214830105)) (node (lf 8707709976289488486564) (lf 107598678076771388835266596) (lf 1523770) (lf 8707709976289488486564))) (node (node (lf 92919001391241) (lf 516127) (lf 974947) (lf 92919001391241)) (node (lf 118209782210711) (lf 7315628109) (lf 3277077) (lf 118209782210711)) (node (lf 55528357437477) (lf 14564368537) (lf 3473761) (lf 55528357437477)) (node (lf 1450033) (lf 1071984270166999206) (lf 1450033) (lf 1450033))) (node (node (lf 3288604689) (lf 1441185969646010416) (lf 1126034062429536434) (lf 3288604689)) (node (lf 972865490711134356) (lf 14430150867) (lf 3506473) (lf 972865490711134356)) (node (lf 100616656707747) (lf 761885) (lf 3285391) (lf 100616656707747)) (node (lf 3691405331) (lf 128108608430249) (lf 3691405331) (lf 3691405331))) (node (node (lf 1220629) (lf 954875284611965060) (lf 16376463576) (lf 1220629)) (node (lf 8117414157133615939724) (lf 8117540287063797563540) (lf 3440961) (lf 8117414157133615939724)) (node (lf 89464347826474012186542088) (lf 1585317652275527712) (lf 3383707) (lf 89464347826474012186542088)) (node (lf 100617260679318) (lf 1941613) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1335429) (lf 31339772715033) (lf 7315497005) (lf 1335429)) (node (lf 46731190509573) (lf 179226167279687) (lf 208914994790492) (lf 46731190509573)) (node (lf 12819112095) (lf 1761367) (lf 3424585) (lf 12819112095)) (node (lf 1044928033423917192) (lf 15772459235) (lf 3539327) (lf 1044928033423917192))) (node (node (lf 40133852209157) (lf 499757) (lf 131407344877742) (lf 40133852209157)) (node (lf 47832447000599) (lf 8560262142083443753096) (lf 3449251) (lf 47832447000599)) (node (lf 270353) (lf 5973401625) (lf 3359063) (lf 270353)) (node (lf 3288719399) (lf 8707908163813707907236) (lf 1884262) (lf 3288719399))) (node (node (lf 900812294115631236) (lf 105015911309471) (lf 679987) (lf 900812294115631236)) (node (lf 31337759301653) (lf 1712209) (lf 3375385) (lf 31337759301653)) (node (lf 95119098552453) (lf 14832853147) (lf 3391845) (lf 95119098552453)) (node (lf 11215841098488869093392) (lf 57731273498697) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 10805715081) (lf 1613893) (lf 2007269) (lf 10805715081)) (node (lf 10404368998033204142098) (lf 14698569875) (lf 3359031) (lf 10404368998033204142098)) (node (lf 127005338427555) (lf 778331) (lf 3449251) (lf 127005338427555)) (node (lf 12550824083) (lf 15638241449) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 2483200005) (lf 11584834534455804051482) (lf 130307900350637) (lf 2483200005)) (node (lf 117108525670547) (lf 15436792007) (lf 1711431637323710524) (lf 117108525670547)) (node (lf 14966579355) (lf 103367511432038939215052822) (lf 3244363) (lf 14966579355)) (node (lf 102816082665643) (lf 15772442787) (lf 100066832859176) (lf 102816082665643))) (node (node (lf 40134926082057) (lf 1564735) (lf 1908945) (lf 40134926082057)) (node (lf 100615582834835) (lf 1925325) (lf 3162383) (lf 100615582834835)) (node (lf 11208532131) (lf 48933972287513) (lf 3490135) (lf 11208532131)) (node (lf 7449600047) (lf 108203214782563847118798918) (lf 116561655005256) (lf 7449600047))) (node (node (lf 385041) (lf 4228358193) (lf 2007219) (lf 385041)) (node (lf 31337759285257) (lf 14027399313) (lf 3490073) (lf 31337759285257)) (node (lf 1026915284114751620) (lf 6241869909) (lf 3359079) (lf 1026915284114751620)) (node (lf 97318390276241) (lf 15638257893) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 55531042021381) (lf 974935) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 102762089264516544363790356) (lf 3506487) (lf 102815008776339)) (node (lf 1035923583082487970) (lf 6376054815) (lf 3391869) (lf 1035923583082487970)) (node (lf 93696104730989123407855638) (lf 15638012073) (lf 93696104730989123407855638) (lf 93696104730989123407855638)))) (node (node (node (lf 13221568645) (lf 7010609527555859234970) (lf 130307497500845) (lf 13221568645)) (node (lf 117108525670533) (lf 99135164195684672269221896) (lf 210014640652350) (lf 117108525670533)) (node (lf 1318945) (lf 972895731106496662) (lf 3211601) (lf 1318945)) (node (lf 1417261) (lf 107598678076773038304280644) (lf 116559775957036) (lf 1417261))) (node (node (lf 92919001325701) (lf 4228309023) (lf 974965) (lf 92919001325701)) (node (lf 118209782161559) (lf 6241787981) (lf 3293455) (lf 118209782161559)) (node (lf 1351717) (lf 14564384969) (lf 3375457) (lf 1351717)) (node (lf 12819226791) (lf 131407143526599) (lf 125358687682646) (lf 12819226791))) (node (node (lf 1187857) (lf 4094107697) (lf 1859795) (lf 1187857)) (node (lf 84628054252200188107210760) (lf 6107603027) (lf 3408169) (lf 84628054252200188107210760)) (node (lf 30239724216359) (lf 761941) (lf 3539303) (lf 30239724216359)) (node (lf 1466419) (lf 15638257833) (lf 1466419) (lf 1466419))) (node (node (lf 10134659219) (lf 125908377247941) (lf 7986667575) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 121510599237829) (lf 3350935) (lf 6936696433977169445004)) (node (lf 26940786647049) (lf 1585318752055656528) (lf 3506557) (lf 26940786647049)) (node (lf 855784546461073558) (lf 15906726115) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 13221798021) (lf 9224218816401005428890) (lf 7449927727) (lf 13221798021)) (node (lf 30238247673875) (lf 119310502125705) (lf 3252619) (lf 30238247673875)) (node (lf 270365) (lf 5973401685) (lf 3424597) (lf 270365)) (node (lf 8707709976289488486540) (lf 130307497681093) (lf 1638472) (lf 8707709976289488486540))) (node (node (lf 110511187435657) (lf 4228341815) (lf 974931) (lf 110511187435657)) (node (lf 819742003801809042) (lf 14027432133) (lf 3211543) (lf 819742003801809042)) (node (lf 55528088969221) (lf 14564270233) (lf 3490145) (lf 55528088969221)) (node (lf 3288719401) (lf 1044962122311188646) (lf 3288719401) (lf 3288719401))) (node (node (lf 5436088337) (lf 1441185969646010400) (lf 2007157) (lf 5436088337)) (node (lf 972861642219094152) (lf 14698586323) (lf 3522857) (lf 972861642219094152)) (node (lf 127004935774371) (lf 121510733455517) (lf 3309935) (lf 127004935774371)) (node (lf 12550856883) (lf 1908965) (lf 12550856883) (lf 12550856883))) (node (node (lf 46730922074131) (lf 1026932878649892996) (lf 16846250171) (lf 46730922074131)) (node (lf 8117414155484147122316) (lf 9003002018649834406036) (lf 3506497) (lf 8117414155484147122316)) (node (lf 89464347826477860678582280) (lf 6913040483) (lf 3408255) (lf 89464347826477860678582280)) (node (lf 104465886920854) (lf 7315742821) (lf 104465886920854) (lf 104465886920854))))) (node (node (node (node (lf 1335443) (lf 3825541145) (lf 13429720636300764741676) (lf 1335443)) (node (lf 10182728842672787832836) (lf 127008023060679) (lf 208914994790460) (lf 10182728842672787832836)) (node (lf 14966595743) (lf 103367511432038939215151174) (lf 3457353) (lf 14966595743)) (node (lf 1044931881915957384) (lf 15369789603) (lf 1245208) (lf 1044931881915957384))) (node (node (lf 22541666230281) (lf 499741) (lf 1958125) (lf 22541666230281)) (node (lf 47832446984211) (lf 876635) (lf 3482023) (lf 47832446984211)) (node (lf 88521223381137) (lf 48934106505241) (lf 3408215) (lf 88521223381137)) (node (lf 7449485359) (lf 9003056068993060733092) (lf 109963377180726) (lf 7449485359))) (node (node (lf 95118293082253) (lf 105015844126878) (lf 2056437) (lf 95118293082253)) (node (lf 31338296188951) (lf 5436448841) (lf 3408153) (lf 31338296188951)) (node (lf 125905692598437) (lf 16846119067) (lf 3424613) (lf 125905692598437)) (node (lf 97318524526761) (lf 57731273498665) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 11879456905) (lf 46734412161093) (lf 2007253) (lf 11879456905)) (node (lf 102815008792731) (lf 1744981) (lf 3408183) (lf 102815008792731)) (node (lf 127005875298467) (lf 778327) (lf 3187075) (lf 127005875298467)) (node (lf 1499191) (lf 1908937) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4630683653) (lf 105015911211163) (lf 15906676941) (lf 4630683653)) (node (lf 86321931657349) (lf 1646665) (lf 7986733119) (lf 86321931657349)) (node (lf 12819095703) (lf 119311441649815) (lf 3293515) (lf 12819095703)) (node (lf 102815948431523) (lf 1053968771944571042) (lf 109962437656616) (lf 102815948431523))) (node (node (lf 84122371432581) (lf 4228341815) (lf 1908913) (lf 84122371432581)) (node (lf 118207768879251) (lf 15705260236) (lf 3211535) (lf 118207768879251)) (node (lf 15235063971) (lf 5973286937) (lf 3539287) (lf 15235063971)) (node (lf 12819243183) (lf 108203214782563847118798886) (lf 117661166649416) (lf 12819243183))) (node (node (lf 148437157003280) (lf 4228358177) (lf 2056419) (lf 148437157003280)) (node (lf 31338296188937) (lf 114912656949392) (lf 3522841) (lf 31338296188937)) (node (lf 1368103) (lf 761947) (lf 3424615) (lf 1368103)) (node (lf 11879686313) (lf 15638257893) (lf 11879686313) (lf 11879686313))) (node (node (lf 1543675923) (lf 125907840344261) (lf 974903) (lf 1543675923)) (node (lf 120407194820755) (lf 102762974726248130400632852) (lf 3522871) (lf 120407194820755)) (node (lf 1384489) (lf 14967062686) (lf 3416479) (lf 1384489)) (node (lf 93696104703966975552176150) (lf 1925227) (lf 93696104703966975552176150) (lf 93696104703966975552176150)))) (node (node (node (lf 13221601413) (lf 9224227824150620029098) (lf 1957999) (lf 13221601413)) (node (lf 954848892909928580) (lf 99135754527523827993837576) (lf 210014640521278) (lf 954848892909928580)) (node (lf 270367) (lf 999917878962077846) (lf 3342673) (lf 270367)) (node (lf 130303739076749) (lf 107598678076773038304280612) (lf 117659287601196) (lf 130303739076749))) (node (node (lf 110511187370117) (lf 516151) (lf 958547) (lf 110511187370117)) (node (lf 100615985488019) (lf 7315529805) (lf 3326223) (lf 100615985488019)) (node (lf 55528088969251) (lf 14564384921) (lf 3408225) (lf 55528088969251)) (node (lf 16040452263) (lf 131407143297191) (lf 126458199326806) (lf 16040452263))) (node (node (lf 3288473609) (lf 4094107681) (lf 1859763) (lf 3288473609)) (node (lf 84628054252200188107194376) (lf 5704933395) (lf 3424553) (lf 84628054252200188107194376)) (node (lf 56628003282983) (lf 6241820701) (lf 3309933) (lf 56628003282983)) (node (lf 3959873587) (lf 15638257865) (lf 3959873587) (lf 3959873587))) (node (node (lf 10403111059) (lf 117111747289221) (lf 2007257) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 119311307415701) (lf 3375425) (lf 8117288054694580748428)) (node (lf 89462576903014139050622984) (lf 1585318752055656480) (lf 3539325) (lf 89462576903014139050622984)) (node (lf 104465887019174) (lf 16040943787) (lf 104465887019174) (lf 104465887019174)))) (node (node (node (lf 7231862348606289805445) (lf 9224227823600260169882) (lf 1648378493627318318) (lf 7231862348606289805445)) (node (lf 47830433718291) (lf 8560262142083443769540) (lf 3260675) (lf 47830433718291)) (node (lf 2214797329) (lf 48934106603593) (lf 3473749) (lf 2214797329)) (node (lf 8707709974640019669132) (lf 130307497435301) (lf 1736788) (lf 8707709974640019669132))) (node (node (lf 110512261177481) (lf 4228309039) (lf 974899) (lf 110512261177481)) (node (lf 963857191877664914) (lf 14832738501) (lf 3227927) (lf 963857191877664914)) (node (lf 95119098552483) (lf 977398781112287384) (lf 3514795) (lf 95119098552483)) (node (lf 3288703017) (lf 1071984270166769830) (lf 3288703017) (lf 3288703017))) (node (node (lf 5436219409) (lf 1441185969645944864) (lf 958565) (lf 5436219409)) (node (lf 972865490711134344) (lf 14295916691) (lf 3195179) (lf 972865490711134344)) (node (lf 100617059377319) (lf 121510330736797) (lf 3342703) (lf 100617059377319)) (node (lf 12282388643) (lf 15638241481) (lf 12282388643) (lf 12282388643))) (node (node (lf 46731190509587) (lf 1026937276964839556) (lf 16846119099) (lf 46731190509587)) (node (lf 2080595991) (lf 9002984002601856041108) (lf 3522881) (lf 2080595991)) (node (lf 89464347826477860678565896) (lf 7181475939) (lf 3441023) (lf 89464347826477860678565896)) (node (lf 855784546461073558) (lf 7315742765) (lf 855784546461073558) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p818196 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe5422082ea85ab118416a83510d4a1222305c0b905c6182a353c46106560d5435384848d1312c428f432186421a222e9c46106aa174a354c5cb09111a9e2b8851d05d91a962b8851d05d517ce0df85f282f306ac0d381788d47069c28546a188820ec234fc1bd0472096a2abc1d70cad101e20382a90aad1a7626880e48d37106c24a46998386047c131438187021a622b1c1eb0ac607b21c3c3870011007e024801e83ff07fc0be42418246097211fc241047e12ba34cc137072d0d361a683768d2f0ad415982ec85730ae41764231837a08c412d434185aa0d341b283408c830b4c16b864101550f8e1f183350c190f7e16a834d05dd09be13783de83ff053c04c81fe8c6f18dc18a4695847208ec24f469384661762322c13b072d18de05d836f062118d60da816c899b0e0c266462d8926178c183462b84d20e62311c2c9058e159a2ecc46d0c4515ee0ac856986fa0ec22b3c36506d217da2b2c2d705dd158e0aa815101411586016859c8ab711bc0f544b7845212da0e3c1cd038d15460c785d9055d14fe0738245042914ce0f1821c8a63113422c830081e303c4004452d833a143e20582ae89eb08a431544a189ea1282261c4f509850aa629982a8809f14cc02740018ab6000225fc563097d12e62b184b88a07158c28145018ad218b224cc569093112b62b384ac89bb140426e45058aca1412284c53f0a59141e29f8508896b15842a844b18ac2141a1a0c57b0a620d02154c50f0551013e25a804e895b12b4027449f8962013a000c49f00011286250800085230c8c148462b83ba18d21f5c3eb0c89187e0ee862a8c33077430f412980d604a21f0c1d70c6d0f561f0861882c30f540b0421b8436013a320c0010c8212f224cc499000113ce28084f289e315ec278460380d2180a0e4c1d10392014a2ecc47d042d156601e85d88a170aa420f850b0ad21562348c0bb03f112ce0ee847d0322085a1b6c41107490dae1b6836b0bed0ba617482ea85230dd4148830688a70a1c18b421b8ab612ca10ac21b08a60852347c3fb0909176616685d88d1b09fc152454d8af61532174c44105d20e62345c0af06251a2616982ee8d0f0a0414f43a98032025a14fc265053d0e961d4844907490f7e1ef83a08d0b0264189468381320d84189468187060e142124423827e063c0cc415d889a112409f815d031e04ca0b0c44902c2108c1dd464583a600fc0c343638892191216cc2d906c60c1a2b7c5710909146e2b782650a360baa294c33d07da010415244a586ee1294294467f862a0c5c170836e8cfb0d6c24445118a220aa233dc3e708f519e606a865b04c519a61be83c70ca619a41cb467785920a62082c1fb03f206d4082467588960c4c14e83188c7319c431c8488860714e41bd42fb85f6112c1814673867a0fb402082a08ce311841aa82ee8143028404e849c8ccf09a4333460782b617d22e0c0a508ea07b22a4c4850c0e1522267c41107ba0e8a264c565099112ae25584ce895f12bc02744db8602099414b44d98096067a253c4a709b105fe2e0817e89af159426b44cd879a0e8a254c14f099a05f425484da8b83170426b466f8b821412336c0b903f5143628682a88cd713642b084ca8cd3151426a466786fa0e52069c32b0246034a332c3570cc70ca413482ec8cc30cb401680d68cbf056c0fb465d8096068232dc5c10991196605a81fa8caf11cc0ac81ea8cab11b4230836706aa125c30e84888c13117c3044653878e05640bc45f3824617cc24345258af61492328c275055d193e234814904f20e9a326c42107120ee2325c23704b519262e1856a8c8f072c029464582c60ef2321c09305fd19062b4849887b70a341ed82888c7f0b4c184463d887e125a31dc44708f518e62b8851d8aca1472094c103025118de237823d03d918d631580530c67039c12282188c570634315463184e20e82317c0e90bf518b628582a88c57090c10b462988a20c4a313c18f043918960ee824503f1188e1b38496838f071c02946218486014a30fc15f03eb090c0fa461d8af215aa30dc187025a062230cc1cf028e062230bc1e503c6002230ac59f08c6168a309c383074118461fd84328c1f073c0c4460d88ca11ea305c2870629182620184868c0f15842b9460582b6077c0fd4603835e041608280528a8b15bc2a246018312061c096814c8bff0a8c15082bd04fd129625285388bfb12f4268c56909a117be2f7851a89bf15a426f45fb85be01e22a3c5650a8d17e62bc853489cb13942bd84c48bef013c15484af0ad2142a2fac1f703f6043c05f45f38b9a098a29ec53f0a7917c619d847a8adb0ddc2b685ef8ade14da2f6c2db0629153e2b2854e89df12ac27745798af615e22f5c20704c115362a683ae8bd30b7c22d45e7821201dc05e45e58afe13a62b284e88bc715fc2f0c5650a51177e16e845a8bbb0b6c18844b7808e0682251c04f094612da2edc35b06ed1766023806c8baf0f7423285d588220e8a290c4a90a41174e09185ce8ba3173412e45cf84ba12242e6c4f90b9715bc2b645c98a86171e2bd854c8b8b07ac27b85c38af613922e0c56509f51276000804f093215a4257449b8002127424d45bf8ac2152227fc4ab09fd16f62b7851a8b770004154849b0ac61432107c229041e0672179c3d502c6061a176c2ed086e0bca2dcc2030b0d) (ReplayFast.packedGroup 6 0x4941bd46218d020e82246c22901d203f214dc45f0e160aea066c1fb021e07da065c59d0b4616942cf826906aa0f14065837b0a6e14e42de85050cc6033414d40cb84d2033c065848c8c3316742d185a50b3e09a41aa83c506a1181e05c8008891b1a243314351891a15c428e854706a117d62318666807f193c13c803f070a0b361af835d055d0afe17f82fd057e09f2128c1df0c0d07360e68031028a062205fc1df0cbd00fe327809508aa0c0201cc5b90b0e094436d859f007200fc2d083350db2112c0e980bf0176044c189403f8b0e1b6c2cf832b018900e61f686db065617d42cd80c50b420cd41f186d9089600fc01c8189030e00740af82a5059a014c12280be807f077430c80b90176002430d815b007e18840fb461983ba186418981f9048a014c1b7803f059a0aac34645f588c20d5411184890aee13fc119812304bd02fe36c844d0d2101de03b80be873717d40fb436388d608e420e849484ab04741ab8638818b11b41b382d3018a032c06382550ce10c86129856c84b3089430440c5864a11841aa83770a6a14dc29285bd0c7e031419042518b0e09441b142558d7a18fa128c6db026a06ec1f6859f06560d54230825104aa096436e84890ada16842b585710aea0d841b28369066a0f8c36c85790a8e14f42d1844b06f60c44162805f050e0e6c2d2467588be168a184c367064a176437c857d0b06031c2e58509090a10dc184465587fa100428846498a6a149431f423f88de08fc2578369092d0e6e235837d092a105c0d38419086617dc1fd82b3073518e635f837686c719241f681bb0312060c1b186550896113401c85b902b6057c0048053016e07e4089810b048a19d403c859b0b4201ec111845d0c721a9a32ac6d90db6195236ec46d08c20d9c1aa85d90df215f406585bd0641195612882550b4219542cf46db88ce1b8a324c3ed06361924353847a8b7316e42cc46a788ce167a324c32b0b0d0ea61f6804103110d8e1f6803f0311042609182070e1902fe08480be853b075c11186570c921222104c1df02ce07ea0aec3d902c60a74224844d08ce0d8c1dd81fb03ee06e408780530412057405680b500760a240c3833d0c060ea407042098306019c0c2415d853a11341ec844902c611941b181f7077606e40fd810f00a6119c104859b0d4e07340ae8183030e004c01f800901720a22353c3eb0b12164c2d1859f0b0e1674201826901021a9a104c20902c60a7422681f707b211241dd85f583f6043c36d429d8e2a1c741ec847b0bea058c1da83bd053a1c621dac16307b20ed438887188beb058c1ec86dd07760a2422b833d0be91c760b181e103ee07ec087871507b211ec18d81d305e60a741de83830b12168c2d0811d08be0d9c38dc22706b615b238ac1630e2a19b60f0866c8e2b0f6423d830f02c61c5438cc429030d0c3e0b183d90dba0eec187845703f51c5e0a4814100111c561ec847b02c61c4418781fb08ae077c1dd800900261c4e21481828e23058c1ec86dd077a115c1c581fb03ee002408781b90062014a14ec29d05111c3e00e80088c5b0f641b1847a875b0a0c236832306ce0eb4220862c8e1b00b419780d6826706cc0da81328e170ff42434333816a0ccc2f6435386a61222350c1cf0cb918c6234863088871a8418343af8cae056422183ae8c3b187424a4709866211ea383c1bb030d1c1623382db06620bf21ffc3ff090d098e09182628e070f641f6828a8ceb19d436c46b1883217da0f7c473014a0c9c14187030616111422081ef0d620ec2381c4730a5e14ac27784b503de110c1d8470182461bfe195835506ed1bf632284ae8df7048c2ec80d50956161237cc4970bf20dda37bc2db0662119c2ef85ed0d9e044417e86f586860dba2ddc3fd026e16ea379c07d010612622f8c4670be11bc616c86e909111bbe1f2860c8577122424382bb069e1432376c3cf0c191bae0e1812504c51ba62e585268dcf01ec07046e5847208ec2fb46e387da0ce619c847a8c730b4c1aa86388adb15b424446e18af2125a32dc25d0cb60352298c0030dbe1b8429885f48dc3004400c81848dbf005400e81848bb7023404a80088237046c2ed46dd87b20efa36dc1b9048d1a26344829a8d7f1afc29b46d9866a0fb423d46d78a7a0a4417546d583f606d412346d3892e178c18646d1890e08dc2e843f7844a096a0cdc1cf0da210cc0cd815f02c60fdc21246d1839e060a35dc6bb06191b3e18a8311022201d405e46cd89d215fc2ec46cb862e0c5433f845902261a42364c28d066a0a2a363c30f07791b1616983068127024c17f801501b9170605283250b82111418446c388820e6a360c24109ee15e42ec4173878a0df40b946bf8b7a0bba2f5c1230bd505ce293852b0a8a12c425a8399052e05cc1d843ad875a153c2bf86ac8d7b16f429346bb8a12154a29dc4b10a751ae60a186b78296002235ac383077905fe0bf8262846b08d4359c11704b9191e111859a812f049c04b45cd8b9a121a2efc3310bb9064e0d881928a07119c2ef41938262064a0e9c1d30c8d0a1614285030a191ac625a84ea8d5f006c13e449d83be028e0f08008813f028c04f849c8c8b07640ed84988ae7191420185bf0ae6121a356c46d06ce124a1efc32905da0f7c13385f68c8b100c32241b7877a0ee40b5c1b702d51aae13483cb06a3)) (q (ReplayFast.packedGroup 6 0x8a40f1804b008e0abc1c682ad08fa042c27a8249026606e40cb83f88487063c00280eb04520bd429f824300a6011c17942f5831e0014075822905e6012c157838d055a11f4205810b07f206e412442f3833a104c29642f1882a0aba160c1c9033900ae0158676847b08f42ad40eb845203ac23f86170c4d0afe03e85648577126c15d42bd80920682090c121004e035210fc5cb043d0ab623e8532853b11fc0758218852b0b8c345429184361304055428584821b8427b427d8302121c2448401069e17da13ac047033909be1ad811d06ce0c8c37c425187ce00fa123c37d08de05641e383b10aaa153c277857f045f18f432b422b859a0bf205ec0d509ca07c2001c2db0bba1b3c08882bf000602f20d6c191081610841fc410187b20c3a02ec35508c212242b585790d5a0c7429282d308da0d9c2b8851d05d615d429e82910bb206b431f810106ee0dd402e82b3095a144c1654205840a158a077c47101dd033e10080ce843f118424241ef88ea17020f0c473075d077e23186aa839b117c2b941b388c21aa20cdc1e30aa1064e20986a0830b081c34c40cb840a032a0c0c45f0e1505761e285f482b703042dc414d881e09ba0a0c465099904c6098816c81ef0354335817681e306cc12440ef863e0a0c169846306fa0f1413483990a86152c29285070a420c2c14b82f10132008403d80dc81db064410e40cf845e0a72065c159079207ba063c163018d03261b383650509031e1e886b4818b07740af824303ed02360ee859a80c31a2417540438bb2168201fc467067100e601881888027177c31b82ab06861c1435782f8802316e42c383e90072032c2d0859d05120cbc23680c506ce167c233847b01de004c17b803f0012006404a8011031210ac1d286750b120d6c0638185039a169201fc0c50b3e0d9c0f0808d00ea07e411685d90b0614f408d85888027032c07785870072167419785a1018a167c233836708da0a241f4803f002616941418043029e057c0c080610012078416f80c9060e0c3421b8099018e17ec0fc835b0216091c074858881930a0c19780c50b3e0d9c236852b0a4a178425884b50a6a15fc35684170192168c06783010696048c1bb40cf865e09941cf8433058a0de4067829481930f142b440618086053c01c85870b3a032c2d08289065e03142cf846701de00fc00985a505060d9c23683e9029219d42d180c9078a0df41a583b1018e1aea021c0390b0e167406585a105120cbc062859f01de00fc00985a505060d9c23683e9008607840ee80090b36052429882230cea0d2c06384890dd20c32021c36708da07ec0fb8099045a1b4a009c3e902ba058c1df83bd0852115c1c182f3076a0504009804300c20194074814d045203d201fc0cb01de00e414483e901da00fc2d240ef800e0942076c1630e260efa01fc587007e002401c859d065e032c2d080c50b3e119c1b3846d07d20eac14180ef0cea168c1e283ad082e077c16f81e1060209f416082bd055610cc0cd81d3016e03b42fd40ef8b0e00e42ce832f01961684062859f007e002416f81e108ce0fa40c9830104ea03bc22d83a3085610240ad8189055e0d6c021806100ca0d1c07b858881df0b7c0f0844f070a0abc10f85fb03f203bc07886d4843f01dc05b83710691056e062859f04ea0b7c0f0846706ce11b41fd8409073a0c24157845b045a11fc0ad81f8832707841f480c50b3e119c23d836708da0d2c17a83a7074a0db4227838507f610ac207830903060abc1168193068a07e410f815b8132166c18682230a4e172c245403f8b0e00e42ce832f01961684062859f08ce11b41f482ad063200fc13c864f074a0db4115844f08aa115c1c283fb081e0c04157819306960d1410e815b06110c662c383e9019600e4144859d065e1684062859f08ce000c0c285a506ce11b433a85a30192077e1a581de855b161c1f480cb00720a242ce832f0b4203142cf8003030a16941b3846d0a621b7c0c1834b08560e9433a81df818e07320c2c1630e2206120e6c36708da0a0c18685270bc2172c2bf848904961762063c0c70df2092c2b640c98b4214c40a781630b4a0a0c1e2837d0762154c2838509060e0c3416880c909b5066e0cd81cd090217a400441cd855a002413e82df0601066e22a838f06020ab413e414182c60e6c1df40cb87d211242cf83e90892161c01c80cb045a02fc0cd81f90282181a0cdc1dd02b708cc2cd41418b3a0cbc116846103ee1a440b1815f03a6014c01881cd031205242d185930806092c30c40cb807216742c3832d08c20d54065857d0b06172c29e8489090a0fec111859b03ba08841aa83e902461c04112837b06c2164c16281cf033610cc0a2813f00120b8c05c865f03f60c4c1db86c881970d541f480390c12105c18780cb05c602e4145831906c2125c23585a481970fa41aa8609082e0c3c2c3844900721694235841d0832125c06581df02b60334196846103a6060c0a0813f0b46164c13483c5080608941a840cb86aa0cb423083e90012048c31180cb06f6052429b85cb0912121411283fb0b260e9400a83d48c13161c1f4849508d6182418785a48cbf0b8c05c83188c1311ac21485a5087a0fa40b182f30306004c336832d08c2002438b813f0b46164c13482250d4a1822224c4670e110c3e0b1830f0776112423d46398592) (q (ReplayFast.packedGroup 6 0xca401e838e80d30fa42f84051800a0c643778051051a01a41f686730bfe0a8c00e8431075101a62cf85a1063a1bbc2d185a50b3a0e3c07783e901ba04d4058839a80a31bbc05a83af01be1c0c145847b089a112c082831300a201a4035836f031214a4155801d04fd00f618c8005007a028c04c80ad0162014c062859b02be1bbc1f481cb0306036c12c813f0011036e2db85b50b6216bc004813f0216100c2cb40a38c0a08f406d80a3020901b61f4806c81bb0374302823c812f0db42c4403d873e022c01e406d83a6061a01ec0b5073e181417c402f87a611ea003c525035e07f2002c319000a17c41e983dd04a210bc216858b05160ccc2f883c308ce16942d085a30b3a0df433a836706460eb4141819d083210742c9836d0b1202440038647074e06c42c1834b0a120bf41688306800f119c04881f5037200f400484f5005e0124003403d88a211f4115402f89ea00bc0044007824e01b2002c59f000e0c64002803d07ae18ec2d0805d0c8e0d1411383090b1100f6376861505ee168c2ce85a104d20d541b382d306060bac2f78376800f0c6400286ed016a0ebc14383d308f61134225806503f20c4c11683610b3e01ec2d1859d06aa125c33185210b0500162c58319000a00f42cf847b0c1a001c31d85a100ba08843238345044e04c430f8589048a0dc2003c45d05ee001a01ec3e70632001417b83dd0c2a001e2d2859f0b4616740b985a0800b02d41cf83af05160ecc23d844d089619640fc8313036a044c01e816d00a6037c0038005012d0ece1d783e705150ebe05a86ca874f166c34985a0873f02d4365806501ba0a2c01b849c80cb02d406e80db00ca04121cec05f06f10d361b2834c86ef0d9c1bb438f8b4216742cf858906ce0e3a1cdc1d3031107f62bc85250b8e0c1c220849703fa0ec21cbc49506c610642b3438f850604741ab84a506910dde02e835506ed0e3620881c903410e2e0ee81e30c6a07e20d8c367091215b43788575022e049429e85f7058e0dd2098c1dd042e07dc0d8813086ef125c127837686e30bec029436d823a1c6a07cc36702c61764249822d082e07dc22b80f886a308ec359434986ce1b121a3c49f0d2a06f41304345844a164a174c2690a8a16f417486628673045c1bb425986ce1a4c2be85830b96142431f859504b216ca022c05100890c6619b8318863f0154029431986760cf418d85a10b3a167c1b3805d08c20d54323830303ba1764116824f03f20ddc04c864886070b4c2be85830b7a142436b423d81160be20fac1dd015a18ba0b4c16903e9059e21a823c821b048c21a832b06aa174c247856c802b10f421a8265002a0bac151851d058a0c0a083c38b02cd03d633f8317021a041c07a430f840e1642185c0e900f109e6234827886130bec27a427984f2190a180c0af01b9007e047801e85f70744093855885f3023c004416782ce0ef217bc2f7063a0ca42d742f78b620c8c2d6403d807a014a17ac43d086a09a419482ea82c311bc23685a88257058c15a844d0cb103360b182b50c5a11340b08289019a0fac0294103887610d41e5862a812702d4233844905b60ccc04983b3093a196207fc46b08da16da07cc3c107b60eea039c0ff00e5018e07c80fd0206018c095409586be0252178c09901a903ee07d818883fb053c11681fc85830d2c17d400385b6000c18a42bd828e0e0c2ea4277886a19f20fdc383082218c204ac09504ee0bea00dc2f900360bf2080c1630cda04041ec81dd076a07ea15ac3d908f506b61c4847d035907ee36381fa80e701cc07285fd01550ab62ed8704847b15b4244848f0ba108561bb82b506f1084625f80aa83e312ac27f81fb03ee026411680d504c2008438341e383ba07ea0e6c3670c7d05ce13482d306ce0a0c0b98306835f0264186419d844a07320cbc2370509063e09284a282bb05640f44143828a0af2097c1d7047903ae0df8225040208dc075864b08721712085c45f06aa15240ae40fb80421bbc18d80d5013207e2075c5cd0c9500fe224803f0511039e02381f1082604ba023c229031e0bc40f88229031e011c07580fb0216180c0a1813f032e067c07381ae828703ac2c5410b8846162a07dc0eb0452063c023821501ce0bd2075c18f04520674075821501ce0722075c1f10452063c02380eb0826067a075c603037608b40f882b1037208a400280eb031e011c0a18135038e078c10880fb01ea0d2c03d816f021616942cc859f0b460ff4235837d078e056432984d309aa171c2bc85bd0762125c33180c883e308a400280eb031e011c15782ad01ce07c416042f5832e162a0f8c00501d6143a0f4c1f1087e07a2097c047031e08a40cf812d025d0bc629f81c9033b08a400280eb031e011c179412f8452063c023812f03390b0e23685a08493151c1cb41c784021662097c12f07a610a41dd41af858603ea0cdc683092d011e00280eb0452012c023819a832f071c21141438286065c0cf410b8cea168c2cc858b0cd21692033c10b0c0606bc029806701c1078e0f1818f0452085c10e810b008e001407582488373063c00280eb045206e40cd82150096039c124c1c905e5090e11b8598808713dc2bc80428373090c02386030372042c0e44133826609820dcc18f000a03ac11480fb055a0d7c1574197881a0bc2099c1230b0d011e0c7800501d6) (ReplayFast.packedGroup 6 0x5140458008801b001400f80a90dde162400085a3060a11841aa816d046e0304006859d0b36191c13481d7091200dc0d982d50ad615c40b985370afa13c428e8369092a082c10681a907e6167431c83df047e01c434e400d81b6039c0048035028a0142000c01f0dde0c14230835502da08dc0608593044a122401b856b0ae205cc2e1851d06c2000402086d90896168c1898099016601b40a781f303b60252000c5930dde11841aa80c1068a12242b8835508c214742ce85a304d2198c20182eb015e0b5c0068139000100de1aa8461091215d429e80910ae2147411b856b0af212542bb84ff0b86192c03381a7006e12bc22286450ce2003c175408b81160c02057c5470a3a1b0c17540a9867a0cdc18d8599046e03742d040a78b421b642ce403783d600dc0f64095888a076417782eb04da0002048c3690671023e130837b034e05aa033c12504c2017c1bd4037811e0bbc0338036811f01bc05480678982086c0d58494808b087408780f0807b160c2c08509096a00f2021c4670e0a0bfc138828b0bbe0c5408886f4807b0c8c1e482830885007e2c58005038e007c0778005007a166411b8067008608dc0224067800a166411b82db008a13dc2e18579092e0d84189809903da10e40238588808b023c2c4403d800a166411b803d008603bc002801f0b3208dc01e80f3016201142cd82230462096c1a881c303ae08dc2d083a706ce12bc2c2812f09a2137c27784f302a20f84105820d014e02ba022c4670b42164c2ec81b90b0a15f427785cb008a10e433a86570b4a0f3c1c181b703f60a22022c1b90452024402282fd05fe0d2c1af835d059a121423e819107f603b40048049003a067a022c1b90452024422c845105ba0b7c0648009012a01241578191043a019c107819907f600741608484807b0014077801f0b3208dc048846705b61c141af835d055e011427b85c30af200f424b85a506c20e24096808708b6075c23e859a808b0244382835d06be0abc1f7834b08ce0b6c17f82370162164c06f825b04ba1a7c0dd81150216102c2af80e50b36033c33a827907ba09c402240cf846e033c244841f0c39039606d82290372064400480490a59037e04882db05fe08dc110864701b606e423e8191001209e4024801d0cea067c1fd83f5090a116c2b581d5010d036622f827c819306e4114845908a20b7416f8009042e02540c882ae815f0394153818a808b0e141d186b9015e0a5406c804506dd00f62e1803d0d060572047c11d044e0972043c5c30af2066c0f64047823a0d6c089401f803e162a01bc2d305ae02a200fc01f02da167c10082370255007e2c4859f02da00dc1b385a101de007c002823704020d8414a835508c2032406085a5008e168c1e98087011e1672043c46106aa080411b8329010e139c29b863901be12142b8851d0a8e077a06fc36706d20d941fe84010ace14440aa84c303d607a40ed80a8819311942d2804708221ae42664047868a164c0828488803f0d9c1b4836506c2080411b80c106aa118406f828f003e168c1e3815f09ce13ac2e584b5090a15ec1fe84010191007e067859b052a0304232804709ce172c244834501ce007c004404782b20eac10082370cae05740ed809901520c4c25e845505c219140a6800b055e00241f780470a02164c20280ea81bf0eac1b08201046e16741458329062e0c4404c82d102ba139c27684e90b7a14f42bf82eb0c72099c1cb408f850e0bec22983110166115402981b702ca0ef201bc16d046e03bc01b808f06aa118424b857d0b0616f4284853d0b4a16841e9831d05a6037c1ba82eb06920b14343408f840208dc1d5803d051a146429a85a106aa118418e82d301be0dd417583e7058a0a7a01bc16d040208dc07780c1011e03d41aa8461092e16142be84ff0b9602c424484850442088c1fd859b01b616942d1859307a6039c0048049010e16741438037027e0a8c21881a0810f0ca41e5808681eb080411b846506aa118424b85850afa13fc2e580b1091212142d285930c8e0fec07380db0d6e1332047c201046e056401e84f70ad6063c097859b01b6168c30a8355092e02c424482470b0a164c110828109de039c0ae80090132023c02480f4825f04bc2f28496831f080411b803d0ad613dc1d5835508c2125c06780b1091216142cd822109de036c0ae85930132039c004808f0092007c14580f481bf0c7406f40ed83ca03a407682ae82e705cc125832082e7125c37c857d04ae1aa20b6c0050b3105ae02f804f809e138c0e2406b846e0f1c1be865703c21074329806b03861bf20afc37d078e0564182865702ba076c04c80a9062e12f4140864507621724035413f8bfe0074150406b827a01aa096c1d508b21a140f6401f806e007a06dc08b01b504ae08e812786ae045e2308113844e173a085c117031d03be19d8005067a0cdc18d80ef0b3104162bb84ff016103be2d0859f01bf08dc06ec59d0147118405140db83ca02bc01d40cd83ca00ea043c2690b7a0ba433182eb026e04f416b8001800212ec04340b1837e0fda056c3bd077204b40b540a386ce0d5418185d880b7016c1ce406b84da0e6201ec5c30af208ba01dc2e30615007e139814b003d001618c8005007a00ea028c3e90c1d00f609580cc8077001418c85a500d2167c028803500760104145859d075e)))) (q (q (ReplayFast.packedGroup 6 0xd54230813700a21bcc2578121004e131c26585cb094e12141c8817c80a30cac1aa805080d305bc11b85990466166c11684cf089e0e0c09840218042161a027c4850aee15c427f851d009e0d1a02bc32b02460d54230805d091215dc2b884ff095614740c28263057e05d414880d480a3034c26385bd043e0e4c176404f857e126a026c0110b22163c024c3350cf500c6091832b0a6a15042e1857909fe12ac2f5801f0061008e19584f709f6008c264801e8063070c0de808a803f020c00f40238af2170c102808b03b6076424a849b004500160008587000a008610380110b15001602682330b3608dc2cc81dd047208ec116846106aa00042c38123065601241f481f9018a02fc04c80050a8214dc25585cb01a60354244808100420d1402883d5028a168c004806d016e0c7a002c12306561c041b385a10d2202e40e98053001201540188005031205242d140498466166c11b859903ba08e411d822d02460cac2c581f90132012429a85410a4a12ac09080d301aa0204016806d0b3a168c1f181cd0b410126119859b046e16640ee822d03ee053c0fc80990b1608e411d846106aa048c195870106ce168402484890aee13fc25586eb01aa001401685a307c61672024c70106ce16841b0858b046e1664119859b047208ec091832b049a012419a859d005a03da024c0a904420d14113858901ce025400481c90092013c2d1800500aa13d4029847f031a0bca027c14b07190136000858706560d5409186f906ce168408b85890ba6191c110808f0b260da41b28461009a05bc1f481cf00b2166401d8477066a029c00e85350a8214dc2bc84ff0b9612540998485082e069c1fd83f1009e10cc02a82cf0562142c20383c505d100762c3832b06aa048c37c8369011e11841bd8639058a028c099801d009e16142be81a3034a13bc2de85cb03d6121422283fb05d610cc13282690c42168a01dc593039e05bc073858702461be41b385a106d20d8403585350a8214dc2e1857909fe12ac2e5812d092a04cc24281a707f6013c02b80d701aa01ec04c803b00d101ae0e7816f0df20da41b0837b058a028c0998067003a013c2c2857d034a13bc2e581e9090a02641fd831305c601a60a1800880b30fa40b781230df20da406280590a6a15042bc84ff092a04cc0d3804f00aa014c05d862480b303140ee81cf02de048c1bd82c5014600742c2857d03e2172c0b1848507f610cc212847d032209d427a404d8b0e174c323832b06aa048c37c836906ca11842c58059009a14d42a085370b8615e427f85bd0b9612540998485038606f41f8808b0bee020c15c404d8b0e0cac1aa81230df20da41b2808f08c20dec03484f709f213ec2e185c70af215142e584d7092a12141f882b70552101c2ae806b0d46107c026808500e101a62c3832b02460d541bd82c50df20d9c2d0808f0b260da40998067037606f425780050b460f741f184110866167420b84950b0a12ac2778109010601fa02cc58b0b0e0cac1aa81230df20d9c2d085d304460da408b846100b2150429b84ff095616f409982bf038606f41a3806d097e168c05583e30ac2035202cc58b0b32161c195835502461be41b385a106d20d941b0808f08c20dec04884f709f213ec2bc85bd0b96132426b8495057e12141f882b7080e01640268179079601a2048c5870656048c1aa837b058a162c0478593022e1624073813300ce02440dd81bd0012001433680b90cbe02a42d1838b08f210441db843281530b8c05c8312814713dc27c85790b96125424284170c2102560ee8633017618a2048c587011e164c0918355022e162402485d304420cac0998067037606f400285a30822052c0d0405986560d541a6837b000a10041fe80590a1a084406a406d88c20d5419584af09a2001429a85370b7a172c15f848501c610041fe83410bed0016251851708c20d541a6837b00da17dc16583fd04d20014242406d88c21004036856e811f08942e9401d81220072045c07f047d01c6195837b069a13dc27c84fb0af216f4264832b01ae0bb434b8070810b05540bb80c303d101fe322820480e30a4c034406d85660adc05740698596145428985010d3612b202fc46500830f7420883a3006f113c01ac4f503a212da011c41b0a19007e01180d6803b023c24a401984420862000c00100d2007a006c3e908910006000859e800b02bc2b84001803e0014054816d046e000418e83290b420d54230800d01e60474113867d0ad615dc2bc84ff092e097c1b081bb052a00642ce804107da0ea430d814500110066377859d00820fb436c83a90c02112c00c801d062603840948528801b007c2d08589001a00d42ce400d8b421bbc11b8593068a12242b585770b8615e427f8497092a0d841b4837304be06ec0d381c10b3a029c1f484af0082112c0c386010626053c00580990c8a07ca000c005003e02a40b6823702de0d542308001023a089c1b6867d06d215ac2bb85710aea15e427f853d0dde125412f837b0376017c0d382c507d200340ca816a801b003402083a9054a0074300400d86aa118428e85930b3a168c11f866504d2100c03f8085015e04e424c4001803e0d5400280a902da08dc00085a106ce0b4c05185d90df215f408a85bd0b3a19c402086e68003007c2c4800501520004006803580820fb40e780510c36) (q (ReplayFast.packedGroup 6 0x106420e8379042a140416484e10dca07141304003803e119c00080c10026000c103859d0b42166401680688027007c233801d066200bc009401d8032088c2cd80010b42167401683cb064a0d9c091846d03ba081c22f801d0bb21be402985850afa120c04c84ff09ba15140f182610702053c0de81c302f604f404f401d840e08b412681f90132007201cc2d9069e129201bc3790a760a62013c3ab08da001c1c584c505e1006600f84670002030400c80030032009a018c1610b2216341b38203032d009e000815b0b42166411b86c08033006400f8031004e1672018c467066200c42d282b50b1500c61d5828b0025009e00c80010182009c2d285a10586162c1b3801102c60114142402788be0004060846b078a0cbc2d0828306ce0eb4091802100a215b4003828508320d6427b85350dca016c13140198b3a0064000801f08ce0304013803100070cc4001802f805e0a2a01ac2850d06196a018c02d040e0cbc018813d026e00d40348598806300b41e58055006100d60b080370b5100c60b080390b51009e1e58001005a0064103845f003e009c01885890b4a012c09d859300260a041978035048213e427d85cb0a0a0184243404b8b120f2c000802d040e0b9c0098281065e048c033817f0b2606f40e180350482196c27c84fb0b96132428280d90536042414b809b097209ac04440358466166c0d680e7059a0ab2018c33105b600b422f80f3065e025c3418062804f006400f803100021684193846d05120f2c01682070b12169402a8135027604f409b859307a61934166812306ce0a1411682330472166c0ee8229053a0abc209804b09b2197401a8213037603f433c807b004e027a02ac32708da0f2c016820708be048c1b3817f050a15b40de81c304760d641a780d90dca15c41fe837f049100c600080f308be16841938367012d0066000820708be007c06083ab08d60a2c02a80030062169c2d78237014a057427385c309d2172c27b857f090e06040c2869f0032125a001c4670662000a018c031000101562ce801f07560a2c009805480c70464103845f0cb619e406a81c3098e172c031848680ab0004235820708be0cbc2d0836700aa0a12009c46706620b6c009406383020d4c20086e480c30e4c14b401f8002030400f86150b3e168c2ce8005065a09a41aa8123004210f4235846f02ce0bac1f485a50b32191c291816303ba07c200fc00100ca10d421d843d00b2167c2d1859d0b1600b4196826907960d5409182f500c2148c28f851d058e12ac2df85390212007c0818395069a01f42dd4037846e048c22f865b050a1b4404e8365006d00e611b8123040e117c03182850da205fc24a8365007101a611b80a500a5019e103845f044a100c2f94065800a167a02ec383079a13341d081070e1d01161168233011a07da000c05d0b0e0004235846f05861694022859880bb01742cf405584720f2414183ad00ca10641ac805480cb0a0c1d6805108321b94015866f0dd5018e2c2857d09fe172c37582350d3e036202ec00508de11ac21e84350b0e166416185a5016a0cdc1e9820908f60ebc226844b050e0194189859d00f608f41b0832904aa162202cc2070b15015e05c80cc80ab0c8c23681b080a70c9437d4051869e1bc2027c46d04dd00f6238803c808b0cdc0494041844e09da01dc3cd057900e620083fd0d4500de25086548063166406585a0804f047c0c2802709f6132426b81ff01a1008e08c8126803b08b412781f70952035200cc40106d5005e0748063091a01e4025845105ca03b2002c0010b0e0cac091835508c2008400c80470ba6023c37c85890442191c1a283670b42008c2c5800507d201642cc84770075001617380230b160d54000858702460cac00c86f906ce168401085d3068a191c1108461008e16240478005026a029c36c83e9039e01640c180170b32053c2d1801d04d214d429b85c30b7a07ac22282ea80470d54000858702460cac00c86f906ce16841b483610042174c3238221000a00dc2cc802300920cd4226844708960c4c2f380450431008e1aa800105ce161c1958123004200c41bd84610df20d942e983450442011c2c48005026a16740168639058e008c09981bb037a05c405e80170b4604f409b80a0802f10441ee83a50cba068400b827a806f174c1a2864708c2011c2c4832b02460d5409a8037088e119427a80350b4601541fd813d026e013a01bc5d30c8e07740f3816f068a1184023858901ce0cac1aa81350092167401680410b4604f409b8269006e0264320838b0c4a0bac0b481c90a3a014c2b8868f096d00de09b813d0656048c1aa80d500a2132403e84fb0a72126c0338346803300040108587000a04d41168233046e166c2cc81dd03f2015c2c580c5017e00dc22383e90072168403b801900b900e634880b903a6014c01c8008806f08cc2cd82370b32077411681f7000a00042c3802100ae162c0b185a503f202640a7832b024604d401b85a300a202042c48069068a08840ee84b303260a74157406986fa0d54230805d091215b4053856b09220f142a6403783ba048c0348345044e104426780370b1101a61f2835508c2017424485a10aee1a4425581d301f5015e119859b046e16640ee822d03f202640fb814f047608e409a805704420d14126806b0b461194034406b8656) (ReplayFast.packedGroup 5 0x5c00ec02f0ded005e0078289002e006e1e78383077202b42138140802f005c0ad801d0b41005e0228161046e08ec11c858d0b4e16a42d5802d0246005a007c46503ba003c16d801b079e0e0c22d847d08fe1944309840f055d006e16d81dd08ca0a2c02185ed0bbe18dc03a834308fe006c1c3845a801f0a24015800f0b1500ae0ee8465079e0e0c1dc84270842184c328847f0a05003e1038123008a01042d083670bb216742d285850b0600b414183c9007a12ac2838053052e00ac0ab81530e1a003c04f4045865e0c942d74041847208ec09180ff0b4216742d2802d002d002e011800300020cc400580270b3500de0b082230466090414284f706ce170c2d485570b6d009e2c58223040e08cc00cc24109ee15e41d3400b8016090c0ad8019003b0d9c2ec85850b0613bc28481ef0b31006619885a0802f0d9c14183c9007200dc1d682c705921ac2005c1dd06620a2418d8465018200641e78383020e0ee420b800b003a048c2c480590b3a0b0c2c585a1092a0d9c2c282850df212ac110834506960424208807b002e017200ec119044e009c12e84f709f215e42e580410929002e0ee833106360b9c00e81230b1201642ce858b0b4200b41b386ad0b0a160c255853d021203541bc807b00de0264164869509720224005862f001100762d083670d5a17e408d4019866203fc00c804500b216742c585a10b4a048c01683c906ce0a1400e8344808b0064198831b02461624113802704ba13dc27c84fd0b9614f407f8579092a125c113835b0bb2122c1bd85b70b5e0fc41b18622804f081c187804f0b1d006618d833101fe048c2ce858b0b42169401683c906ce0a0c1d68039006e106416380188047000c00080230b3e009c3238005018200440864027800a11bc2cc800508d60f9423280c108f60cfc08085a48047000c00080230b3608cc111859f00b2174a011c0270b3e00142378599000a11b4235843d08c2119402c802307ba0d5419581230ba616942d0859d0b160d142c483830822039c2eb86130296099400482eb00ae148c03d84ab0cc1009e2cf8465000a11b4247802708d610f423083dd006a093c2d2859d068a0cb41aa86ff082214dc28d8612806b0434002402788c20304103824b04a6013419683550ad9007e2cf82c3000900760738367065e0a0c013401985921b92001c0030b45001e09180348007007c00080190446166c0018007001a162a003c0c10b42001c2cc85b9002708dc1b385d90d9a178c0f74007818216842ce83270b160b0c11281dd0246008400385a502c60f6407c81f10b09001e2d083670586167414183c50072001c1d684f70a6a))) (q (ReplayFast.packedGroup 3 0xa2c01d8345005616642ce8593046e11bc120800709ee13e401280870b9610e40ec81db07fe0aea009c00f02b6166400985a0801f0f9423280c108f6003401f831b0022031c07f800f018200442d0859d06ce013c1428589068a051c02f400f82460774116823b047207e404c80ff0b4216742d28367050600e4186852f0a4a178425585350afe035410a86ad00521ac2005c0230006119400080c10016003c2cd8017003a056c11182890062006c01b4017801e079c013801700570cbc2ce401785b6016418282230466162c2ce802d02460904003865b09ee10d421f816709e2011c106834f00e5003e23280c1001e) (q (ReplayFast.packedGroup 2 0x119c024400180060cd4000859f000a11ac23783e7000e16942cc812306aa0cac3238227068a0a1c305858901ce002400a82a1006618ec27a400b8006094400f4007800e00d42cf400781820082001c0030002008c00580070b3608cc0038647018200340088018800f1194060800f02b6004c19882db0dee) (ReplayFast.packedGroup 0 0x1800b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok818196 : (runProg 5 (evenMask 217) (s818196,get4 s818196 0) p818196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h26 h60 h61 h64 h90 h92 h120 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R Z4019 u26 26) u90 90) u96 96)
  have u48 := (R (R (R Z4027 u26 26) u90 90) u112 112)
  have u62 := (R (R (R Z4032 u26 26) u90 90) u126 126)
  have u63 := (R (R (R Z4033 u26 26) u90 90) u127 127)
  have good : Claims4 f s818196 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u32 Z1399 32),(R u62 Z2770 62),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z453,Z1765,(R (R Z3155 u126 126) u127 127),Z453⟩,⟨(R u7 Z722 7),Z2168,Z3620,(R u7 Z722 7)⟩,⟨Z997,(R u57 Z2497 57),Z3884,Z997⟩⟩,⟨⟨Z141,Z1500,(R u120 Z2833 120),Z141⟩,⟨Z499,Z1868,Z3327,Z499⟩,⟨(R u48 Z776 48),Z2227,Z3713,(R u48 Z776 48)⟩,⟨Z1128,Z2588,(R (R Z4026 u26 26) u90 90),Z1128⟩⟩,⟨⟨Z187,(R u63 Z1572 63),(R u57 Z2926 57),Z187⟩,⟨Z546,(R u101 Z1937 101),Z3427,Z546⟩,⟨Z894,(R Z2299 u61 61),Z3764,Z894⟩,⟨(R u32 Z1196 32),(R Z2646 u123 123),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u71 Z361 71),(R (R u32 Z1631 32) u64 64),(R u62 (R u57 Z2952 57) 62),(R u71 Z361 71)⟩,⟨(R Z598 u92 92),(R u121 Z2102 121),Z3546,(R Z598 u92 92)⟩,⟨Z950,Z2382,Z3830,Z950⟩,⟨(R u121 Z1277 121),(R u120 Z2686 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1447,(R u120 Z2780 120),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z465 u26 26),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z465 u26 26)⟩,⟨(R u71 Z742 71),Z2193,Z3658,(R u71 Z742 71)⟩,⟨(R Z1022 u92 92),(R u121 Z2525 121),(R (R Z3962 u26 26) u90 90),(R Z1022 u92 92)⟩⟩,⟨⟨Z159,Z1534,(R u128 (R u120 Z2894 120) 128),Z159⟩,⟨(R Z515 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3337,(R Z515 u3 3)⟩,⟨(R (R Z808 u96 96) u112 112),(R u48 Z2234 48),Z3719,(R (R Z808 u96 96) u112 112)⟩,⟨(R u7 Z1145 7),Z2593,Z4042,(R u7 Z1145 7)⟩⟩,⟨⟨Z290,(R (R Z1604 u96 96) u127 127),(R u121 Z2932 121),Z290⟩,⟨Z554,(R u48 Z2029 48),Z3434,Z554⟩,⟨Z906,Z2325,Z3780,Z906⟩,⟨(R u120 Z1212 120),Z2657,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1726,(R u121 Z2980 121),(R u71 Z368 71)⟩,⟨Z631,Z2126,Z3575,Z631⟩,⟨Z961,(R u63 (R u48 Z2392 48) 63),Z3868,Z961⟩,⟨Z1362,(R u124 (R u120 Z2691 120) 124),Z1362,Z1362⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1489,(R u120 Z2792 120),(R u65 Z63 65)⟩,⟨Z479,Z1819,(R u63 Z3231 63),Z479⟩,⟨(R u71 Z749 71),(R Z2217 u123 123),Z3670,(R u71 Z749 71)⟩,⟨Z1058,Z2554,Z3991,Z1058⟩⟩,⟨⟨Z179,(R u32 Z1555 32),(R u128 (R u120 Z2905 120) 128),Z179⟩,⟨Z525,Z1905,Z3385,Z525⟩,⟨(R u65 Z849 65),(R u124 Z2252 124),Z3733,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2618,Z4132,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 Z1611 32),(R u121 Z2940 121),(R u71 Z320 71)⟩,⟨Z567,Z2064,Z3443,Z567⟩,⟨Z919,(R u62 Z2335 62),Z3789,Z919⟩,⟨(R u120 Z1224 120),Z2677,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z392 1),Z1752,(R u57 Z3013 57),(R u1 Z392 1)⟩,⟨Z644,Z2141,Z3589,Z644⟩,⟨Z971,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3876,Z971⟩,⟨Z1366,(R u37 Z2703 37),Z1366,Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1496,(R u63 Z2817 63),(R u65 Z69 65)⟩,⟨Z493,Z1843,Z3319,Z493⟩,⟨(R u32 Z770 32),(R Z2222 u123 123),Z3707,(R u32 Z770 32)⟩,⟨Z1123,Z2565,(R (R Z4017 u26 26) u90 90),Z1123⟩⟩,⟨⟨Z183,(R u63 (R u32 Z1562 32) 63),(R u57 Z2918 57),Z183⟩,⟨Z535,(R u37 Z1911 37),Z3415,Z535⟩,⟨Z871,(R u124 Z2263 124),Z3760,Z871⟩,⟨(R u71 Z1175 71),(R Z2641 u123 123),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u32 Z1623 32),(R u121 Z2944 121),(R u7 Z341 7)⟩,⟨Z594,(R u57 Z2076 57),Z3512,Z594⟩,⟨Z926,(R u62 (R u48 Z2343 48) 62),Z3820,Z926⟩,⟨(R u57 Z1250 57),(R u124 Z2682 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨Z436,Z1758,(R u128 (R u124 Z3095 124) 128),Z436⟩,⟨Z701,Z2164,Z3615,Z701⟩,⟨Z992,(R (R u48 Z2460 48) u64 64),Z3880,Z992⟩,⟨(R (R Z1390 u92 92) u123 123),Z2748,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1400 32),(R u62 Z2771 62),(R u65 Z21 65)⟩,⟨Z455,Z1773,(R u62 Z3178 62),Z455⟩,⟨(R u71 Z736 71),Z2169,Z3645,(R u71 Z736 71)⟩,⟨(R Z1018 u92 92),(R u121 Z2516 121),Z3885,(R Z1018 u92 92)⟩⟩,⟨⟨Z155,(R u62 (R u32 Z1504 32) 62),(R u120 Z2839 120),Z155⟩,⟨Z500,Z1869,Z3328,Z500⟩,⟨(R u48 (R u32 Z777 32) 48),(R u48 Z2228 48),Z3715,(R u48 (R u32 Z777 32) 48)⟩,⟨Z1129,Z2589,(R (R Z4028 u26 26) u90 90),Z1129⟩⟩,⟨⟨(R Z189 u67 67),Z1590,(R u57 Z2927 57),(R Z189 u67 67)⟩,⟨Z548,(R u101 Z1939 101),Z3430,Z548⟩,⟨Z897,(R u101 Z2304 101),Z3775,Z897⟩,⟨(R u32 Z1199 32),Z2647,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u71 Z362 71),(R (R u32 Z1632 32) u64 64),(R u57 Z2954 57),(R u71 Z362 71)⟩,⟨(R Z620 u5 5),(R u121 Z2106 121),Z3550,(R Z620 u5 5)⟩,⟨Z952,(R u48 Z2383 48),Z3854,Z952⟩,⟨(R u121 Z1279 121),(R u124 Z2687 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1469 u61 61),(R u120 Z2783 120),Z35⟩,⟨Z467,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z467⟩,⟨(R u71 Z745 71),Z2194,Z3663,(R u71 Z745 71)⟩,⟨(R Z1046 u5 5),(R u121 Z2529 121),(R (R Z3981 u26 26) u90 90),(R Z1046 u5 5)⟩⟩,⟨⟨Z160,(R (R (R Z1552 u90 90) u96 96) u126 126),(R u128 (R u120 Z2900 120) 128),Z160⟩,⟨(R Z519 u3 3),(R u101 Z1891 101),Z3339,(R Z519 u3 3)⟩,⟨(R (R Z809 u96 96) u112 112),(R u48 Z2236 48),Z3721,(R (R Z809 u96 96) u112 112)⟩,⟨(R u7 Z1148 7),Z2594,Z4045,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,(R u32 Z1607 32),(R u121 Z2933 121),Z293⟩,⟨Z558,(R (R Z2034 u39 39) u56 56),Z3436,Z558⟩,⟨Z909,Z2329,Z3782,Z909⟩,⟨(R u120 Z1215 120),Z2663,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1728,(R u63 (R u57 Z3010 57) 63),(R u71 Z369 71)⟩,⟨Z635,Z2138,Z3577,Z635⟩,⟨(R Z964 u67 67),(R u63 Z2394 63),Z3873,(R Z964 u67 67)⟩,⟨Z1363,(R u120 Z2692 120),Z1363,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1493,(R u120 Z2795 120),(R u65 Z64 65)⟩,⟨Z481,Z1831,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z481⟩,⟨(R u71 Z751 71),(R Z2219 u123 123),Z3689,(R u71 Z751 71)⟩,⟨(R Z1072 u69 69),Z2560,(R (R Z3999 u26 26) u90 90),(R Z1072 u69 69)⟩⟩,⟨⟨Z180,(R u63 (R u32 Z1557 32) 63),(R u120 Z2908 120),Z180⟩,⟨Z526,(R u37 Z1906 37),Z3386,Z526⟩,⟨Z859,Z2253,Z3756,Z859⟩,⟨(R u71 Z1169 71),Z2630,Z4134,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u32 Z1612 32),(R u121 Z2941 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z569,(R u57 Z2067 57),Z3508,Z569⟩,⟨Z921,(R u62 Z2339 62),Z3791,Z921⟩,⟨(R u120 Z1227 120),(R u124 (R u120 Z2678 120) 124),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u1 Z398 1),Z1754,(R u57 Z3014 57),(R u1 Z398 1)⟩,⟨Z652,Z2143,Z3596,Z652⟩,⟨Z973,(R u48 Z2442 48),Z3877,Z973⟩,⟨Z1367,(R u37 Z2716 37),Z1367,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1497,(R u63 Z2821 63),(R u65 Z70 65)⟩,⟨Z494,Z1844,Z3321,Z494⟩,⟨(R u48 Z771 48),Z2223,Z3708,(R u48 Z771 48)⟩,⟨Z1124,Z2566,(R (R Z4018 u26 26) u90 90),Z1124⟩⟩,⟨⟨Z184,(R u63 (R u32 Z1563 32) 63),(R u57 Z2920 57),Z184⟩,⟨Z538,(R u37 Z1913 37),Z3417,Z538⟩,⟨Z877,(R u124 Z2265 124),Z3761,Z877⟩,⟨Z1182,(R Z2642 u123 123),Z1182,Z1182⟩⟩,⟨⟨(R u7 Z342 7),(R (R u32 Z1628 32) u64 64),(R (R u121 Z2945 121) u123 123),(R u7 Z342 7)⟩,⟨(R Z595 u92 92),(R u121 Z2093 121),Z3514,(R Z595 u92 92)⟩,⟨Z945,(R u62 (R u48 Z2345 48) 62),Z3823,Z945⟩,⟨(R u57 Z1251 57),Z2683,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z440,(R Z1760 u97 97),(R u124 (R (R Z3102 u92 92) u123 123) 124),Z440⟩,⟨Z702,Z2165,Z3616,Z702⟩,⟨Z994,(R (R u48 Z2461 48) u64 64),Z3881,Z994⟩,⟨(R (R Z1391 u92 92) u123 123),Z2753,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1402,(R u62 Z2773 62),(R u65 Z22 65)⟩,⟨Z458,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R u62 (R Z3179 u61 61) 62) u64 64),Z458⟩,⟨(R u71 Z739 71),Z2170,Z3654,(R u71 Z739 71)⟩,⟨(R Z1020 u92 92),(R u121 Z2519 121),Z3886,(R Z1020 u92 92)⟩⟩,⟨⟨Z156,(R u62 (R u32 Z1515 32) 62),(R (R Z2858 u103 103) u127 127),Z156⟩,⟨Z503,Z1870,Z3333,Z503⟩,⟨(R u48 (R u32 Z778 32) 48),(R u48 Z2230 48),Z3716,(R u48 (R u32 Z778 32) 48)⟩,⟨(R u7 Z1135 7),Z2590,(R (R Z4029 u26 26) u90 90),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z190 u67 67),Z1591,(R u57 Z2928 57),(R Z190 u67 67)⟩,⟨Z549,Z2011,Z3432,Z549⟩,⟨Z902,(R u101 Z2311 101),Z3776,Z902⟩,⟨(R Z1205 u56 56),Z2650,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z1712,(R u124 (R u121 Z2974 121) 124),(R u71 Z365 71)⟩,⟨(R Z621 u5 5),(R u121 Z2109 121),Z3572,(R Z621 u5 5)⟩,⟨Z956,(R u63 (R u48 Z2385 48) 63),Z3861,Z956⟩,⟨(R u121 Z1280 121),(R u124 Z2688 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1470 u61 61),Z2786,(R u1 Z43 1)⟩,⟨Z473,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u62 (R Z3183 u61 61) 62),Z473⟩,⟨(R u71 Z746 71),Z2195,Z3665,(R u71 Z746 71)⟩,⟨Z1051,(R u121 Z2532 121),Z3982,Z1051⟩⟩,⟨⟨Z161,Z1553,(R u128 (R u120 Z2902 120) 128),Z161⟩,⟨Z522,(R u101 Z1892 101),Z3382,Z522⟩,⟨(R u65 Z840 65),Z2238,Z3722,(R u65 Z840 65)⟩,⟨(R u7 Z1149 7),Z2615,Z4105,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1608 32),(R u121 Z2934 121),(R u7 Z305 7)⟩,⟨Z560,(R u120 Z2056 120),Z3437,Z560⟩,⟨(R Z915 u90 90),(R u48 Z2330 48),Z3784,(R Z915 u90 90)⟩,⟨Z1220,(R u120 Z2674 120),Z1220,Z1220⟩⟩,⟨⟨Z386,Z1732,(R u63 (R u57 Z3011 57) 63),Z386⟩,⟨Z637,Z2139,Z3578,Z637⟩,⟨(R Z966 u67 67),(R u63 Z2401 63),Z3874,(R Z966 u67 67)⟩,⟨Z1364,(R u124 Z2693 124),Z1364,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1494,Z2798,(R u65 Z65 65)⟩,⟨Z484,Z1840,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z484⟩,⟨Z758,(R Z2220 u123 123),Z3690,Z758⟩,⟨Z1076,Z2562,Z4008,Z1076⟩⟩,⟨⟨Z181,(R u32 Z1559 32),(R u57 Z2914 57),Z181⟩,⟨Z529,(R u37 Z1907 37),Z3388,Z529⟩,⟨Z864,(R u124 Z2257 124),Z3758,Z864⟩,⟨(R u71 Z1172 71),Z2632,Z4141,(R u71 Z1172 71)⟩⟩,⟨⟨Z334,(R u32 Z1617 32),(R u121 Z2942 121),Z334⟩,⟨Z571,(R u57 Z2070 57),Z3509,Z571⟩,⟨Z922,(R u62 (R u48 Z2341 48) 62),Z3792,Z922⟩,⟨Z1235,(R u120 Z2680 120),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z415 65),Z1755,(R u57 Z3015 57),(R u65 Z415 65)⟩,⟨Z699,Z2154,Z3613,Z699⟩,⟨Z982,(R (R u48 Z2456 48) u64 64),Z3878,Z982⟩,⟨(R Z1388 u92 92),(R u101 Z2732 101),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1498,(R u63 Z2824 63),(R u65 Z71 65)⟩,⟨Z496,Z1853,Z3322,Z496⟩,⟨(R u48 (R u32 Z774 32) 48),(R u48 Z2224 48),Z3710,(R u48 (R u32 Z774 32) 48)⟩,⟨Z1126,Z2573,(R (R Z4022 u26 26) u90 90),Z1126⟩⟩,⟨⟨Z185,(R u63 Z1566 63),(R u57 Z2921 57),Z185⟩,⟨(R Z540 u67 67),(R u101 Z1932 101),Z3424,(R Z540 u67 67)⟩,⟨Z880,(R u124 Z2269 124),Z3762,Z880⟩,⟨(R u32 Z1187 32),(R Z2644 u123 123),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 Z343 7),(R (R u32 Z1629 32) u64 64),Z2946,(R u7 Z343 7)⟩,⟨(R Z596 u92 92),(R u121 Z2096 121),Z3515,(R Z596 u92 92)⟩,⟨Z947,Z2362,Z3824,Z947⟩,⟨(R u121 Z1274 121),(R u124 (R u120 Z2684 120) 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z444,(R Z1761 u97 97),(R u121 Z3149 121),Z444⟩,⟨Z703,Z2166,Z3618,Z703⟩,⟨Z995,(R u57 Z2490 57),Z3882,Z995⟩,⟨(R (R Z1392 u92 92) u123 123),(R u62 Z2758 62),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1411 32),(R Z2776 u56 56),(R u65 Z31 65)⟩,⟨(R Z461 u26 26),Z1799,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z461 u26 26)⟩,⟨(R u71 Z740 71),Z2191,Z3656,(R u71 Z740 71)⟩,⟨(R Z1021 u92 92),(R u121 Z2523 121),(R (R Z3942 u26 26) u90 90),(R Z1021 u92 92)⟩⟩,⟨⟨Z158,(R u62 (R u32 Z1516 32) 62),(R u128 (R u120 Z2887 120) 128),Z158⟩,⟨Z509,(R u37 Z1885 37),Z3335,Z509⟩,⟨Z795,Z2232,Z3718,Z795⟩,⟨(R u7 Z1139 7),Z2591,Z4038,(R u7 Z1139 7)⟩⟩,⟨⟨Z287,(R (R Z1603 u96 96) u127 127),(R u121 Z2931 121),Z287⟩,⟨Z552,(R u48 Z2022 48),Z3433,Z552⟩,⟨Z903,(R u101 Z2322 101),Z3778,Z903⟩,⟨Z1209,Z2651,Z1209,Z1209⟩⟩,⟨⟨(R u71 Z366 71),Z1723,(R u124 (R u121 Z2975 121) 124),(R u71 Z366 71)⟩,⟨Z628,Z2117,Z3574,Z628⟩,⟨Z958,(R u63 (R u48 Z2388 48) 63),Z3866,Z958⟩,⟨Z1341,(R u124 (R u120 Z2690 120) 124),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1487,(R u120 Z2791 120),(R u1 Z44 1)⟩,⟨Z477,Z1818,(R u63 Z3230 63),Z477⟩,⟨(R u71 Z748 71),Z2205,Z3668,(R u71 Z748 71)⟩,⟨Z1054,(R Z2537 u97 97),Z3987,Z1054⟩⟩,⟨⟨Z178,(R u32 Z1554 32),(R u128 (R u120 Z2903 120) 128),Z178⟩,⟨Z523,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3384,Z523⟩,⟨(R u65 Z847 65),(R u48 Z2241 48),Z3724,(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),Z2616,Z4106,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1609 32),(R u121 Z2939 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z563,(R (R Z2059 u103 103) u112 112),Z3439,Z563⟩,⟨Z917,(R u62 (R u48 Z2332 48) 62),Z3787,Z917⟩,⟨(R u120 Z1221 120),(R u124 Z2675 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u1 Z389 1),Z1750,(R u63 (R u57 Z3012 57) 63),(R u1 Z389 1)⟩,⟨Z638,Z2140,Z3579,Z638⟩,⟨Z970,(R (R (R Z2432 u103 103) u112 112) u127 127),Z3875,Z970⟩,⟨Z1365,Z2700,Z1365,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1495,Z2806,(R u65 Z68 65)⟩,⟨(R Z491 u90 90),Z1842,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z491 u90 90)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z2221 u123 123),Z3696,(R u48 (R u32 Z768 32) 48)⟩,⟨Z1121,Z2563,Z4009,Z1121⟩⟩,⟨⟨Z182,(R u63 (R u32 Z1560 32) 63),(R u57 Z2917 57),Z182⟩,⟨Z531,(R u37 Z1908 37),Z3390,Z531⟩,⟨Z868,(R u124 Z2259 124),Z3759,Z868⟩,⟨(R u71 Z1174 71),Z2639,Z4142,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u32 Z1618 32),(R u121 Z2943 121),(R u7 Z340 7)⟩,⟨Z572,(R u57 Z2074 57),Z3510,Z572⟩,⟨Z924,(R u48 Z2342 48),Z3816,Z924⟩,⟨(R u57 Z1248 57),(R u124 Z2681 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z424 65),Z1756,(R u128 (R u124 Z3090 124) 128),(R u65 Z424 65)⟩,⟨Z700,Z2158,Z3614,Z700⟩,⟨Z991,(R (R u48 Z2458 48) u64 64),Z3879,Z991⟩,⟨(R (R Z1389 u92 92) u123 123),(R u101 Z2742 101),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z87,Z1499,(R (R Z2829 u39 39) u56 56),Z87⟩,⟨Z497,Z1865,Z3323,Z497⟩,⟨(R u32 Z775 32),Z2225,Z3712,(R u32 Z775 32)⟩,⟨Z1127,Z2586,(R (R Z4025 u26 26) u90 90),Z1127⟩⟩,⟨⟨Z186,(R u63 Z1571 63),(R u57 Z2922 57),Z186⟩,⟨(R Z541 u67 67),(R u101 Z1936 101),Z3425,(R Z541 u67 67)⟩,⟨Z891,(R Z2271 u112 112),Z3763,Z891⟩,⟨(R u32 Z1193 32),(R Z2645 u123 123),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u32 Z1630 32) u64 64),(R u62 (R u57 Z2951 57) 62),(R u7 Z344 7)⟩,⟨(R Z597 u92 92),(R u121 Z2100 121),Z3519,(R Z597 u92 92)⟩,⟨Z948,Z2373,Z3825,Z948⟩,⟨(R u121 Z1276 121),(R u120 Z2685 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z447,(R Z1763 u97 97),(R u121 Z3150 121),Z447⟩,⟨(R u7 Z716 7),Z2167,Z3619,(R u7 Z716 7)⟩,⟨Z996,(R u57 Z2493 57),Z3883,Z996⟩,⟨(R Z1393 u123 123),(R u62 Z2762 62),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p818196 ok818196)
