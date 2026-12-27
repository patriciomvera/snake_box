import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737953558553) (lf 57731273498697) (lf 3408241)) (node (lf 1253523) (lf 35738222010417) (lf 8855504637150434525356) (lf 10201194520)) (node (lf 87650737709102135901454371) (lf 14832771277) (lf 14020088513050675347516) (lf 116560447045686)) (node (lf 33538393350181) (lf 123709890977949) (lf 3359011) (lf 139651399532616))) (node (node (lf 1613957) (lf 1423172670715281452) (lf 136904835899561) (lf 3441021)) (node (lf 7896026205551422750854) (lf 581699) (lf 1974385) (lf 1278019)) (node (lf 11342749829) (lf 62128917192781) (lf 1153061708313116862) (lf 125356808634426)) (node (lf 16040468655) (lf 9298154428528259072156) (lf 3424567) (lf 16913129596))) (node (node (lf 6198790635083801870468) (lf 12684992669) (lf 16040943787) (lf 12483354682)) (node (lf 8117414157133615939724) (lf 8412634141899923931268) (lf 9445818464106941382832) (lf 102265856147496)) (node (lf 100616656707747) (lf 1744981) (lf 141304224555201) (lf 16644571200)) (node (lf 62125695639569) (lf 123710025212065) (lf 3227975) (lf 138552827412566))) (node (node (lf 1433759) (lf 69823216705583) (lf 110016382146554406048989228) (lf 16107044871)) (node (lf 1318945) (lf 876635) (lf 2089191) (lf 13087637548)) (node (lf 1044931881915941000) (lf 5704851481) (lf 3178765) (lf 16107044931)) (node (lf 3959873587) (lf 107598678076773038304034852) (lf 3424613) (lf 16644964464)))) (node (node (node (lf 1597573) (lf 94905178124558541550665754) (lf 57731273269289) (lf 3539313)) (node (lf 14295474329) (lf 11806208975238779568160) (lf 62129856929895) (lf 123155503644696)) (node (lf 24741763391523) (lf 15906611405) (lf 14020088509751603462204) (lf 126456051843126)) (node (lf 130303739125925) (lf 139103322218709) (lf 3408169) (lf 14362992726))) (node (node (lf 581639) (lf 139101174472891) (lf 132506789159081) (lf 3383707)) (node (lf 2214797321) (lf 1630403) (lf 13577312605488510992432) (lf 1695900)) (node (lf 15369281669) (lf 62128917192721) (lf 141304359002305) (lf 138550948364346)) (node (lf 16040583343) (lf 69825498701911) (lf 3391803) (lf 123159530176596))) (node (node (lf 1207006482650996740) (lf 9298023808194401632412) (lf 68726792478821) (lf 13422878792)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 958515) (lf 13892911144)) (node (lf 89462576903014139050622984) (lf 14765695172) (lf 141303419248833) (lf 13423370312)) (node (lf 106114751783081) (lf 9445746397716005126304) (lf 3260747) (lf 131956428636256))) (node (node (lf 5435957261) (lf 106115691405487) (lf 139104127639781) (lf 16912449543)) (node (lf 10625756950164884619280) (lf 1794253) (lf 1892535) (lf 117659287601196)) (node (lf 58827831877675) (lf 6376087579) (lf 3244303) (lf 16913031292)) (node (lf 3959840787) (lf 129757943210148) (lf 3408231) (lf 17047683198)))) (node (node (node (lf 1597587) (lf 104466222637210) (lf 136905372803303) (lf 3539315)) (node (lf 1745053) (lf 141300197728433) (lf 69826572574767) (lf 16644243480)) (node (lf 55528357437477) (lf 647239) (lf 139104060407996) (lf 139650191573046)) (node (lf 8707709976289488486564) (lf 139103053717709) (lf 3195179) (lf 15302516836))) (node (node (lf 1630343) (lf 103916399599773) (lf 9150666052579047833768) (lf 3539327)) (node (lf 32437673615379) (lf 55531042021381) (lf 132507057856689) (lf 15302099044)) (node (lf 56627600613411) (lf 132506252353737) (lf 141304358904033) (lf 12885549120)) (node (lf 62126769446959) (lf 105784551419033653416149022) (lf 3375425) (lf 16644735060))) (node (node (lf 647215) (lf 69823350956091) (lf 62129722662989) (lf 14362001415)) (node (lf 12819112095) (lf 1044949476249747652) (lf 13651140117477859147826) (lf 125355600674856)) (node (lf 89464347826477860678565896) (lf 6510272597) (lf 3227907) (lf 14362001475)) (node (lf 106114751766673) (lf 7181475939) (lf 3424597) (lf 126459138850916))) (node (node (lf 14026940553) (lf 106115691372703) (lf 132507057823917) (lf 92369177608216)) (node (lf 106113677893785) (lf 1794243) (lf 8523849851) (lf 131952938975276)) (node (lf 102816082649251) (lf 122060556427418) (lf 3457297) (lf 116561655005256)) (node (lf 34638441930791) (lf 13208364209916567371846) (lf 3359083) (lf 34638441930791)))) (node (node (node (lf 4630618117) (lf 35738222026797) (lf 136905372803301) (lf 3219847)) (node (lf 30238650343447) (lf 9445602264933595480224) (lf 132507192058031) (lf 11544002604)) (node (lf 125905424130211) (lf 1695943) (lf 1720444884832075870) (lf 13893058618)) (node (lf 4228243495) (lf 9298167940976811344076) (lf 3522861) (lf 16107823216))) (node (node (lf 40134926082057) (lf 12953559197) (lf 7449960491) (lf 1278087)) (node (lf 120409073868947) (lf 125908377215173) (lf 132506789224625) (lf 16912711804)) (node (lf 56628540137507) (lf 8855446076609906966672) (lf 141304224751841) (lf 123158187999296)) (node (lf 62126769446957) (lf 9371954918371161129118) (lf 3522881) (lf 125358687682646))) (node (node (lf 1433745) (lf 69823350956063) (lf 68726792429645) (lf 15301640199)) (node (lf 14966579355) (lf 1044949476249731208) (lf 2089209) (lf 138549740404776)) (node (lf 792726454291169416) (lf 6510272537) (lf 3326211) (lf 15301640259)) (node (lf 132504104607889) (lf 107598678076773038304280644) (lf 3318163) (lf 139653278580836))) (node (node (lf 10109185075051814371347) (lf 9371806279240076607646) (lf 139104127590605) (lf 105563317338136)) (node (lf 123708011454617) (lf 5436448837) (lf 8523833435) (lf 105565330604086)) (node (lf 1417261) (lf 68725718556749) (lf 3195163) (lf 126457259802696)) (node (lf 11437260579666835849238) (lf 13208364209366475784230) (lf 3260783) (lf 11437260579666835849238))))) (node (node (node (node (lf 1106053) (lf 31339772715033) (lf 57731273498665) (lf 3441009)) (node (lf 1286291) (lf 35737953509409) (lf 9298240007368015970476) (lf 13892780056)) (node (lf 11476967587) (lf 15906513101) (lf 14020088513050675216444) (lf 117659958689846)) (node (lf 59927477723173) (lf 139103053766869) (lf 3211559) (lf 14227767375))) (node (node (lf 13221798021) (lf 12953559227) (lf 128108474212521) (lf 3473789)) (node (lf 1253401) (lf 680003) (lf 62129856716849) (lf 1597596)) (node (lf 15369314469) (lf 62127843418129) (lf 141304359002361) (lf 126456320278586)) (node (lf 12819226795) (lf 9298167940976408625308) (lf 3473719) (lf 17046683727))) (node (node (lf 7379382255801213173892) (lf 16980091053) (lf 130857723322538) (lf 12886007872)) (node (lf 2214846491) (lf 8412670172895966150788) (lf 9445818463007429755056) (lf 105564391079976)) (node (lf 8486322024707295297670) (lf 6241820755) (lf 141303956250849) (lf 138551351017536)) (node (lf 62126769446929) (lf 123709890896033) (lf 3342663) (lf 139652339056726))) (node (node (lf 1695903) (lf 69823216705567) (lf 132507057873125) (lf 16107233392)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 2089175) (lf 109962706092076)) (node (lf 1400875) (lf 6510157849) (lf 3195149) (lf 16107724912)) (node (lf 3691405347) (lf 130307766132933) (lf 3457381) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 94905178124558541550600218) (lf 62129454227497) (lf 3359091)) (node (lf 1253509) (lf 11806208975238779502624) (lf 69826572574827) (lf 125354526933016)) (node (lf 55528088969251) (lf 14832738445) (lf 140754468831452) (lf 131953610063926)) (node (lf 97318390243469) (lf 123709890928797) (lf 3424553) (lf 15033172047))) (node (node (lf 1122439) (lf 12685107373) (lf 136904835670185) (lf 3408255)) (node (lf 10805780617) (lf 1613893) (lf 111225344864161882050265136) (lf 14228357204)) (node (lf 8412490009117514285188) (lf 101553310987325458780586000) (lf 141304358969585) (lf 139650460008506)) (node (lf 1450033) (lf 69825498701855) (lf 3522875) (lf 125358553464916))) (node (node (lf 918820095555379332) (lf 1564735) (lf 59930565189677) (lf 1105999)) (node (lf 6375596055) (lf 1646665) (lf 1007715) (lf 116559507521576)) (node (lf 89464347826477860678582308) (lf 1761367) (lf 9482770506747171700960) (lf 1597519)) (node (lf 132504104607919) (lf 1153045214564843680) (lf 3293515) (lf 16644833376))) (node (node (lf 82209907429036952849055752) (lf 106115691405471) (lf 139104127639725) (lf 16912539772)) (node (lf 106113677910173) (lf 1925325) (lf 1761463) (lf 123156845821996)) (node (lf 10994736874783114616866) (lf 14967087323) (lf 3260687) (lf 17047249022)) (node (lf 1548453) (lf 127558718357668) (lf 3424615) (lf 139654889193596)))) (node (node (node (lf 1597603) (lf 855787295844155546) (lf 132506789404873) (lf 3252619)) (node (lf 1745029) (lf 869299194305052832) (lf 69826438324327) (lf 138548666662936)) (node (lf 55528088969221) (lf 778319) (lf 1153060608667254972) (lf 105565599039546)) (node (lf 8707709976289488486540) (lf 121510330736797) (lf 3309867) (lf 15435874383))) (node (node (lf 1122313) (lf 139100906021037) (lf 7449976939) (lf 10200743943)) (node (lf 1270064574955216914) (lf 97926090784102505085681668) (lf 141303419347153) (lf 15436316774)) (node (lf 30239724216359) (lf 123709085524113) (lf 141304358904001) (lf 13893107776)) (node (lf 35737416605737) (lf 123710025195735) (lf 3408193) (lf 138552693194836))) (node (node (lf 9961593105864873607174) (lf 35738356211759) (lf 62129722662957) (lf 14362402902)) (node (lf 14966595743) (lf 936859236700815496) (lf 8389566565) (lf 126455112319016)) (node (lf 97318121824421) (lf 5839167561) (lf 3252619) (lf 14362894422)) (node (lf 132504104607917) (lf 6778806307) (lf 3277149) (lf 131956697071716))) (node (node (lf 11879587985) (lf 140200686117039) (lf 139104396091597) (lf 94568200896536)) (node (lf 106113677893777) (lf 1925315) (lf 8389615723) (lf 16644407340)) (node (lf 129205167055019) (lf 1810525) (lf 3391763) (lf 117661166649416)) (node (lf 11437260579666835947558) (lf 13208364209916567371814) (lf 3457387) (lf 11437260579666835947558)))) (node (node (node (lf 1122437) (lf 68723839311931) (lf 132506789388489) (lf 3375485)) (node (lf 47832447000599) (lf 1153027620231053472) (lf 9372026984762365821102) (lf 12215091254)) (node (lf 11611185315) (lf 1827023) (lf 1720444884832075838) (lf 116560715481146)) (node (lf 7449600047) (lf 8265136760400524181660) (lf 3178801) (lf 2031695))) (node (node (lf 110511187370117) (lf 16980123837) (lf 109412288176133265261609002) (lf 11275395112)) (node (lf 981871590655615122) (lf 117111478853765) (lf 9445818464107210014928) (lf 17046929534)) (node (lf 56628540203047) (lf 5839167571) (lf 141304224751809) (lf 125357211287616)) (node (lf 62125695672337) (lf 9371950412022486253726) (lf 3547567) (lf 126458199326806))) (node (node (lf 1695889) (lf 34638576148527) (lf 68726792429613) (lf 15301927012)) (node (lf 12819095703) (lf 647245) (lf 2040039) (lf 100067101294636)) (node (lf 1044931881915957412) (lf 5839069209) (lf 3350935) (lf 15302418532)) (node (lf 7084346957107568115856) (lf 107598678076773038304280612) (lf 3342687) (lf 131956831289446))) (node (node (lf 1237139) (lf 1581121) (lf 139104127590573) (lf 10201096216)) (node (lf 123708011454609) (lf 5436448781) (lf 8523833403) (lf 13087719478)) (node (lf 26941055131685) (lf 12839366271999406669900) (lf 3277083) (lf 131954818023496)) (node (lf 11437260579116744491030) (lf 1071984270166769830) (lf 3285391) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204357) (lf 35737953443865) (lf 62129454243913) (lf 3457393)) (node (lf 1745043) (lf 96716463925156082222497824) (lf 9298226494919463764140) (lf 116558433779736)) (node (lf 93469629776035) (lf 14832738501) (lf 14020088513050138345532) (lf 123157516910646)) (node (lf 90673421238059478307651620) (lf 139103053766813) (lf 3227943) (lf 14228774996))) (node (node (lf 188423) (lf 106115557187757) (lf 136905372803273) (lf 3539325)) (node (lf 2214797335) (lf 811075) (lf 62129722499121) (lf 13423050824)) (node (lf 11611185285) (lf 62128917192777) (lf 141304359002353) (lf 131953878499386)) (node (lf 16040452267) (lf 1826911) (lf 3522871) (lf 17047347326))) (node (node (lf 7379454313395251101828) (lf 16980091037) (lf 1941613) (lf 1597575)) (node (lf 6375612447) (lf 56630687899719) (lf 1007733) (lf 13087604776)) (node (lf 1384489) (lf 6241820741) (lf 141303956250817) (lf 139650862661696)) (node (lf 91882494582086001678942224) (lf 1153045214564942032) (lf 3195211) (lf 125359358771296))) (node (node (lf 1695919) (lf 69823216672815) (lf 139104396091627) (lf 2031623)) (node (lf 35736342700049) (lf 1695949) (lf 2089143) (lf 13892943916)) (node (lf 32438747504683) (lf 1794139) (lf 3162383) (lf 2031683)) (node (lf 3691405331) (lf 130307766132901) (lf 3539301) (lf 139654083887216)))) (node (node (node (lf 1335431) (lf 94905178124557991190806554) (lf 57731139051561) (lf 3391859)) (node (lf 1745049) (lf 11806208975238511067168) (lf 69826572574823) (lf 126454038577176)) (node (lf 55528357404707) (lf 15906480269) (lf 140754468831420) (lf 16644489270)) (node (lf 130304812916909) (lf 139103322218701) (lf 3457321) (lf 15034081376))) (node (node (lf 1237127) (lf 12685107357) (lf 9150666052579048063144) (lf 3441023)) (node (lf 87971199107208) (lf 55531042054213) (lf 13577312605488242360368) (lf 14362574934)) (node (lf 1368103) (lf 132505178579145) (lf 141304358969569) (lf 13087801408)) (node (lf 35737416622125) (lf 69825364451415) (lf 3326269) (lf 126458065109076))) (node (node (lf 647185) (lf 35738356244535) (lf 68726792478765) (lf 1695879)) (node (lf 6375858207) (lf 44535120453701) (lf 1007667) (lf 117659019165736)) (node (lf 89464347826474012186542088) (lf 52232641372183) (lf 9482770506746634698944) (lf 1695939)) (node (lf 106114751766697) (lf 1153045214430625952) (lf 3342667) (lf 138553498501216))) (node (node (lf 10805715081) (lf 140200686117051) (lf 139104396091621) (lf 17046757502)) (node (lf 106113677910169) (lf 1794255) (lf 17249018089) (lf 125355869110316)) (node (lf 102816082665643) (lf 14832853147) (lf 3293455) (lf 13422420040)) (node (lf 1540260) (lf 1062977070777794724) (lf 3457383) (lf 1540260)))) (node (node (node (lf 873787397950718084) (lf 103366643761306) (lf 136904835915977) (lf 3449251)) (node (lf 954848893111255172) (lf 1153027620231151792) (lf 69826438291503) (lf 139648178307096)) (node (lf 55528357404677) (lf 909391) (lf 2089087) (lf 13087752250)) (node (lf 3288719403) (lf 139103053717661) (lf 3391789) (lf 15436734566))) (node (node (lf 22541666164741) (lf 139100906021021) (lf 7315742819) (lf 10201653272)) (node (lf 102815008792731) (lf 117111747322053) (lf 141303419347121) (lf 16107405424)) (node (lf 56628003282983) (lf 132505178546321) (lf 141304358772929) (lf 116561118134336)) (node (lf 26941055115281) (lf 140202833862875) (lf 3440961) (lf 139652204838996))) (node (node (lf 1187975) (lf 69823350956087) (lf 68727060930637) (lf 15033171975)) (node (lf 10671579287) (lf 1044945627757707400) (lf 8389566549) (lf 131952670539816)) (node (lf 97318121824393) (lf 5839167513) (lf 3285391) (lf 15033172035)) (node (lf 106114751733905) (lf 6913024035) (lf 3211615) (lf 16644866148))) (node (node (lf 14027202705) (lf 140200686117023) (lf 139104396091565) (lf 100065759117336)) (node (lf 123708011454621) (lf 1925339) (lf 8389615707) (lf 138550008840236)) (node (lf 129205167022243) (lf 68725718605909) (lf 3211543) (lf 123158724870216)) (node (lf 11437260579666835947542) (lf 13208337187768711561254) (lf 3309933) (lf 11437260579666835947542)))) (node (node (node (lf 13221568645) (lf 68723570860077) (lf 132506789388457) (lf 3391869)) (node (lf 84023517438318590189256710) (lf 1153027620096835744) (lf 9372026984762097385646) (lf 12483526714)) (node (lf 15369281699) (lf 1958095) (lf 1720444884831944766) (lf 117660227125306)) (node (lf 11879702695) (lf 9298167940976811344028) (lf 3359031) (lf 2031823))) (node (node (lf 110512261177481) (lf 139101174472877) (lf 16040960235) (lf 11543830572)) (node (lf 14832345243) (lf 125908377182341) (lf 8892402629997261095088) (lf 94569274638376)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 141304224686305) (lf 126456722931776)) (node (lf 35737416572945) (lf 1843297) (lf 3227973) (lf 131955757547606))) (node (node (lf 1302663) (lf 34638576148511) (lf 59930162339885) (lf 15435874311)) (node (lf 14966579351) (lf 745551) (lf 2040023) (lf 102266124582956)) (node (lf 1044928033423917192) (lf 6510256201) (lf 3482023) (lf 15435874371)) (node (lf 8855234388183685070992) (lf 107598382910851810972958756) (lf 3375461) (lf 16644882534))) (node (node (lf 1269907) (lf 35738356260921) (lf 139104127393965) (lf 13087473688)) (node (lf 2617548835) (lf 5167947789) (lf 2072701) (lf 109963377180726)) (node (lf 59926672416811) (lf 123709890978005) (lf 3326235) (lf 16644636744)) (node (lf 104465886920854) (lf 1908841) (lf 3342703) (lf 104465886920854))))) (node (node (node (node (lf 1335429) (lf 94905178124558541550665770) (lf 62129454243881) (lf 3482023)) (node (lf 1286297) (lf 11806208975238779568176) (lf 1957999) (lf 117657945423896)) (node (lf 1351717) (lf 15906480325) (lf 114852565098911132447113276) (lf 125356540198966)) (node (lf 90673421238059478307602444) (lf 123709890928845) (lf 3375401) (lf 14362001487))) (node (node (lf 319495) (lf 106115557187741) (lf 136905372803241) (lf 3359103)) (node (lf 1677910025) (lf 1614019) (lf 13577312605488510992464) (lf 1278031)) (node (lf 15369347237) (lf 62127843385361) (lf 141304359002337) (lf 16644522042)) (node (lf 12819226791) (lf 69825498701915) (lf 3359035) (lf 117661971955796))) (node (node (lf 1155085) (lf 139100905906333) (lf 68727060930667) (lf 13422362631)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 958563) (lf 109962437656616)) (node (lf 26940786663461) (lf 12544308438262509879364) (lf 141303956119745) (lf 13422362691)) (node (lf 106114751783085) (lf 1153045214564941984) (lf 3244363) (lf 126458870415456))) (node (node (lf 927837191354318982) (lf 69823216672799) (lf 132507057873069) (lf 2031751)) (node (lf 53330676293657) (lf 1679555) (lf 1892567) (lf 116559775957036)) (node (lf 32438613270563) (lf 6241869851) (lf 3211535) (lf 2031811)) (node (lf 3959840803) (lf 129757943210180) (lf 3359079) (lf 16913465468)))) (node (node (node (lf 1335443) (lf 104466222637226) (lf 62129453998121) (lf 3424627)) (node (lf 1286277) (lf 11806208974138999439392) (lf 62129856897071) (lf 131951596797976)) (node (lf 24741763391493) (lf 663631) (lf 140754468700348) (lf 138550679928886)) (node (lf 6936768500368374268044) (lf 139103322218653) (lf 3522857) (lf 15301640271))) (node (node (lf 1368199) (lf 16980091067) (lf 8855486620552901755048) (lf 3473791)) (node (lf 1269787) (lf 55531042086981) (lf 13577312604388730732592) (lf 15033663584)) (node (lf 30239321546787) (lf 132506252353741) (lf 141304358969537) (lf 109964048269376)) (node (lf 35737416622121) (lf 69825364418591) (lf 3350935) (lf 131955623329876))) (node (node (lf 647199) (lf 35738356244511) (lf 68727060930661) (lf 14228185172)) (node (lf 10805829787) (lf 128107132035209) (lf 811059) (lf 123156577386536)) (node (lf 89464347826477860678582280) (lf 122060220711062) (lf 3195139) (lf 14228676692)) (node (lf 132503030833321) (lf 6913040483) (lf 3244369) (lf 139653010145376))) (node (node (lf 11879456905) (lf 106115691372719) (lf 132507057823949) (lf 10470227992)) (node (lf 123708011454623) (lf 1925327) (lf 17181909224) (lf 126455380754476)) (node (lf 102815948431523) (lf 14967070875) (lf 3326223) (lf 13893173320)) (node (lf 1499191) (lf 1892455) (lf 3539303) (lf 1499191)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 136904835915945) (lf 3187075)) (node (lf 30238247673875) (lf 1153027620231151776) (lf 110620845065368920025317422) (lf 11275567144)) (node (lf 11342749859) (lf 1712335) (lf 69827243663455) (lf 109963645616186)) (node (lf 7449468971) (lf 139103053652125) (lf 3457325) (lf 16107044943))) (node (node (lf 22541666230281) (lf 12953559213) (lf 7315742763) (lf 1277959)) (node (lf 120409073885339) (lf 125907840344261) (lf 132507057660081) (lf 2031772)) (node (lf 56628540153895) (lf 132506252353681) (lf 141304224751857) (lf 117660629778496)) (node (lf 62125695672361) (lf 8265145767599913156766) (lf 3473729) (lf 123159664394326))) (node (node (lf 1302673) (lf 69823350956079) (lf 68727060930605) (lf 15033491552)) (node (lf 12819095707) (lf 1044949476249747592) (lf 7852564565) (lf 16644374568)) (node (lf 128104984289445) (lf 6510272585) (lf 3293443) (lf 15033983072)) (node (lf 132504104607913) (lf 1876069) (lf 3277151) (lf 138553766936676))) (node (node (lf 1812127763) (lf 9371810785588483047582) (lf 132507057627309) (lf 102264782405656)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 8389615675) (lf 102266795671606)) (node (lf 1053937981860438178) (lf 68725987057749) (lf 3277079) (lf 125357748158536)) (node (lf 11437233557518980268054) (lf 13208364209916567142438) (lf 3211631) (lf 11437233557518980268054)))) (node (node (node (lf 1351813) (lf 68723839311917) (lf 136904835899593) (lf 3416479)) (node (lf 7895918115861830975622) (lf 565315) (lf 9372022478413690945710) (lf 12886179904)) (node (lf 11611218085) (lf 1712209) (lf 1720444884026638398) (lf 123157785346106)) (node (lf 12819243183) (lf 9298167940976811278492) (lf 3408183) (lf 16912449615))) (node (node (lf 110512261243017) (lf 139101174472861) (lf 15906726059) (lf 12214919222)) (node (lf 14832378013) (lf 7822338331541218279556) (lf 9445818464107209818288) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 141304224686273) (lf 131954281152576)) (node (lf 62126769446953) (lf 6510338081) (lf 3211591) (lf 16644751446))) (node (node (lf 1433735) (lf 69823216705591) (lf 68726792233005) (lf 15436144742)) (node (lf 14966841503) (lf 876623) (lf 2039991) (lf 105564659515436)) (node (lf 1044931881915957384) (lf 6510256153) (lf 3547567) (lf 15436636262)) (node (lf 8855301943827497320592) (lf 107598678058756990325784612) (lf 3391845) (lf 138553901154406))) (node (node (lf 10403111059) (lf 35738356228145) (lf 9298240007368016167116) (lf 109961363914776)) (node (lf 2885984291) (lf 14027432133) (lf 14020088513050675347548) (lf 13893025846)) (node (lf 59926403964965) (lf 139103322218715) (lf 3178785) (lf 138551887888456)) (node (lf 35737953558569) (lf 62129454243941) (lf 3375473) (lf 35737953558569))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x402268c61109a115b630784d08ad31834268443b8be210ea2b2c5f308750b8e2e582e28203160408040798ae601e2035c57100d5014e2b680528aaf1594029430d8ad2014a000c557000106460c8830c8aa7237c4704025804a154a435c0571155171618a85c4819f018c067484d83222132402c40310090aa6154886a868f13541a3449783c22232211c03f084504fe013813e827b009c09e43b1862a125a159c31307610a7e14f82b2858f00a4163432b861e0caa04ec0250139217e2a188ce893f0aa442f42bf854e0afa022c02b008901060158040808700ac0214339862e0ce204fc02d013d028601680a0828700bc0a143b986360ee2160c2a70581126e18e849a893b0c7424e43bb86360eea1dbc31b076d0b2615482c888830c7424f41a5834a110246bc02b11ad02ae01580aa913f02f444f48f5891a23ce1e783f28ad715ac029483387620b8c41985d48a9f153c0004857826e05322d5c5bb0b55169e31485a680e701cc42b481d8c5220722fbc16f041d171617184970b8a18642fb430b86120c2c0c948db8e32236a180c301061212fa478c47107d923be1d783ad106915fe02985650c2e15fa02cc05900ae09e2476c31b062e0f2a475c137091a0fda474c4f10a0515ae2fd856a91cb1c7c39583a90e39238647088e485870a9c16148e7825a056a472c4c109860c2421e82f691c703c407c839c84df09c4137806691c30a9c15482d0839307540e4459b85d6166a46fc31d062e130246ec325095d0e8e20d83e6873b0e8c174839c91b719040334441888205da46cc4f10a3916f630985bc815701b400d80ab0081235e036801b0156010a46ac8010c35234e213853709dd17362e682e29113132444448d1879e100c451858907b51ff6215803f05a90a16100824d03c20a143fe88c8919f109427745538132025c2a948b3855a22ca466c13107e9232e2808831095d232604d81f4918f0b141fa485d83a2071c03345e390ba178a462c23703d9230e26988c1889e14022b3c56700a522fe16288bd879e0fc245dc7b501221aea2c6c5b50b4222b22aec55d0b19162e30a858a9173048c0f645c78b8e0b8a45bc695116b021c35d45898bbe1622459c3cf07b122c608781508ba7086414345c98ba6155617185550b9122be099825b03e522b609b81f290e321c428048ab80b2074413c829a9153204414348a7804a009c0fb48a589aa13c41d483770a3a21bc281486189a62182451c403026e052a412c4cd1049228609b84090299202e073880b0a01227e03e836d0175227611181ec9137095414348998b3a186a01dc03b05760b5244bc1d90396019a44ac48d0752147a449c4f10a011fc612a848d080e1fc2448c4fb040d223e266851c8ba318542e8488d84be07d2445c53d109d22262668502910f021c34b488585720f9a1a3c33d06ea0d1a441c48d094d220626b81230d1521fe342887d812219ba43dc5c505c52166134885890db0ea428e40cf819e084410a80d110d921e611a850e90ef10ac27748758d2e021c3384873872a08fc28748718a3a21be415861a907309cc13a80668bcf20e42f3486d8346019a435c03110bd21a608d886490cf111425e4305860e0c142854865848607b2431c85505aa0b5c15b833890c313c422d85009007200c1fa485f89b61374164430d861a21322cbc1870b2e140242ec6070c45216e15c83ea861b0b5c16a82b50671064615382a905a9063e0c78191061a012a42cc26b00cd215e0cf80d100cd215618b831905ad165e31186070b2d07260e4806690a718042efc61f0bbd214608b81ec909f11d4286484d85ae0b5417f82c28af318642bc45958c3e1652425c47b0a19164630c85908e9f1d3c00a48498a7213ba423c53b09dd2116327878500cd210e19883cc8bc318542f047158e2a190400a484181f202b241fc7d509ba1ee20afc1d702bd108e211812302b920f60eb84c0904b209414347ef884213ba3bac8090ee213543bf88070eea20243b884d70eee1d243b784d50efe143428784690fdd20ee2ce8586907318a42ff483784be147241ac05305c6159c419c6190b89202e408828e8eeb1dd43bf84d5101520c630e8600905f12a428c8821905617fa3bac7750e5e14ec3be47758eea1e04291877c8eeb1df4406867f0a7220843ba48258bd6146a410c4dd09be1dcc37e83a91049189e14685eb9042189a2d2c6150bd5157e2af85a4905b10841f4482b8c52189a414c2050519209626484c51049209e2f586150c5920961008255013614740fa88238c5a168630a85a08957111418f84aa904318a42d8460b89a2140c30586290c35207e0838160903b182c268481b87e6133c0fb481986e613fa2b7c5c30ab7014c2ad856e902f11c409383e89027039c409481590220a22409c2890a0620462d9861d8c3e1872407c67f101b021c352480b8ee2202604886a4900f09143524805879e044409b83db07e6200e2ee88018c52179a3ffc1f30ffb16c42cec6290b391fee002800f0255154e00080530a9e18642b345518002154c2a847f98c0e178a2dcc55f0b711fbe3f786a48fef000417185510c26171a3fac23b0a19166e17a83a08ab300042ad8558838b014c0e285650c2e166a3f9c10302ee0bce17980148fe304dc0ff83f3099e07ca3f7c385072e0bda247c13b091e0fca3f6c2b90691) (ReplayFast.packedGroup 6 0x3fc37982190a4e114c08885b30b6a16dc2ca85df0b1615cc0c3818507b60f840a584af05f601a40b38165079e0ac409f85830ac6012248ec821095111ee348872708f62474379492386c21df2490c3550f7d247e2348510923b08140df821909ca13a43f489010fb9246e12286b6923302bc35b4527843208142e9828f04a2039c3f485270f9511ee121847b0a21189e0238627122f137c3804915853a0a5c138885c8d471ccc351476380121d8a486c5b11056147a12cc25704b20c32313c627008e137c486491389f60944436491182220f6a487c0e70d5d243628782450d3519a637f8013001200443074627808e23fc29c85370c4e0d7c3e446278a72011c47f86270cd1242e122869c8cd30d7c38f4627808e23fc31386689213214c254490781061832313c5230a7223fc0df820509b6137c38487050e22039c12886271205241600780070129240e27d886891f31abc04788f8920313ec12882870bd621a247fc4df0ce923f61a8868691f709143374869891a146a023c0470f661a4c2bc87e690c704dc20185928ed304dc2c9c3cf07e915e626e857887ab00244314047808e0f543a088690e9915ee004876880a7014c2b585930af605ac059820c90d31ec434887410a82193a33ec3a7075620d22eac039081e05421eac0470cfa1752080c16707aa04020a6c03502991d4e00885f88cfb19f428782450ea51a8e00980110012183233ec53b0e6a19a61af87668bab191433c40a9847a143a023c0a90e4e1a443d887e70dc2175437986b7049a174c2d8882b0b4e16742db82450a1e011c3f485270c9f0d7c3e545d581521f9c07fc6b710d202be04780830c2102a637080af0e5202a437a86a30d2502a63d980a9049a078434986e10cfa03fc26c87ea8af30d543e040ff8b4218b412684fb01fe14743e683a5078d0efe08d81ec815305e437080a9049a0784456824789b61f7a054c24d0d2616742d880a90fd614b429587cd11f61f8a054c5a10c5a16742d885a30aba167c2c0824d0d261e7c33484fb0a36147407f87cd0a8602a43f140ff86be1a4a057c6e10af2193c12380ff0cee143c29c85230a6e1c7c395872501ce09540df80ae81ff03fc123850f0a6e1a3c0df85230d2a13ec29c8689049a1b842ea859d0b4216c4316828d077e14722eac24d03c2175207fc2470dc203fc28748f990d2020c30b48a78106186207fc5370a4614e40bc88f9049a167c2d1859d0b4216042ae85b10c5a229c07f87cf11f61f9207fc24d09f6146c28e835f01fd23de041801481ff0c5427d824d0caa1f24054c1bf0922122c14680e301ca014c2b585930bae02a41aa82b2815307841b4820d02d604bc07f80a90291229e3d488fb0f5d1dae1908834800300042c9816a8c9f1dac2bc463986c21a922bcc5790c9d011e126863903c222b446484fb092e229c28d851d012e026402345798dc215e447b46a38366086435148f78ce619dc0d9821903c2093414385b10b3a175645685c189b61a322bcc6e1111a14e4291853711fa1b7438f872b0e4a06cc0738255015f0a342d8859d10021fc4035c4db0e45011e18a84fb0366086447b8891015e0da40b480c10166011c2bd85790b8215ac2ea83b1006e03940358329056523f612688fd0b62167447c48fd8ba61bac37888fb81ce06fc14648f9849a078433e48f78366086414382090b0216ca470c59d1159174e0d985d2915720ac28d488d848a143a327c1ef0c9d21ee456883b02951dae35586b70ed619ba431c01300221c523b5c6b90486143c29c835f0d5d1d8e00980110bf51d5e09987628c9f193c3ab47698026004430847678a7614e439c4763825e00923afc4d70eb7114c40247578d6e1d4e34f86450d711d3e38986450e511d3611d850e8e9706dc2574749895e1cb62c586028df704bc084814c8c9f1a6c32786e183fe080433846c58d32086434e46a383c2093414385b10b3a19f646488ad0caf136c26e87ba8c9f1a6434e86b70d2e06cc0f08219049a0a1c2d8859d115a136c359464b87d60fa418382be8c8b08ec29d850e8c7b015c0ee463983c204cc0f9461f8c3e0842314c6d1089e1b5230fc0b905e105be0b6816f0b96019a0c8c8630321033e02e80ce85530c6415440158cc6005230bc6570c2d185633586148c2718d430946118cce1842307c63f0c1d1836321860c8c33193c3a746078ca6181a302c65f0c0917ee31c85fa8bf3196c2fc45f38cda17ca2f8c63b0be117b631e85ec8bb319242ec42f78c9a0bda2d7c64b0b5d127e18c849e85930c6416445cb8c9a172a163c31105420b1a17bc64505ed004e00982f68013002417b401180220bda00ac7630029185e3ab80148c2b1da400a46138cfa0052308c7670029183e37d80148c1b1cb400a46078ea60052302c75f002917ee35180148bf31d6c00a45f38ed600522f8c6c5002917b637080148bb31d2400a45cb8e9a00522d7c74b00290bc6178801485cf0b9c00a42a7854e00522d6c5af0b5915f62d7857c85c7176417140538bb2014a000c5d9000117062fd85f88b0b184c2c245bb8c2617022d4c61910f5153e30c854e8ac718642b145578c2e155a2c7c5bb0b1d16662dd85988adb18542b645698c3e15a203cc61f00f1160630f85a88acb181c2b2406b8c0e01aa2b9c6070c0915c630385ec887718a421d41018c52)) (q (ReplayFast.packedGroup 6 0x258620c84ee8ffb12343fe482584aa07fc4bd848d037e209247ac353130520e641c8712917f0f6426584fe917b111c2798500904320ac46c481f8076258439448158c3a224a3fec869104e0fda3b5c44f09f21c5646a88928c830ddc4c1456187fe123445e455787fe23d227cc48d117d0f9e01d872907ce1c7c1bb897e87cf151c14a824b0a350f56449825510290afe246895e8153087c14340498aae1584024403b81521c5438982bf0a6e148c01d42ab89f2146203ac3290ed500ee39587250e3e0fb438c864109be136c26e849f09da1bdc391871d04aa2254318862b0c5e157c2ef85710fe21b041ac867706a20d5c38d87170ffa00fc01d82ab05720b5c0c8872100ea0ffc1e7881f07bd068626184bb0342110215fc3d50e4a0afc4678716857f02a438f84dd12e5008e1f383e9060a008c15f43d587aa1b0438a8713104206e436e8865823e2192410c0a90e3e1c5438989710e2e0c9426d8723080a136426f84dd0e561bdc38e848d04aa12b4410889492e30f5443b86c092170c9420784ac87ab242c1ea48f788a612a21f1c0890d390f5626f86f70e2a1c4c1ea871b12e214341f1872112ea0e0c28743e38dba07fc1f688f687ab1a7428687150e26137c37b81ff01521c7c1f683e30e4225f41ea86dd12ca0d4432b43d58e32143c23e83d492fb1c5438984df0dee07fc1f6846b0dba23de4b2806a9053041c0f6475b81ce20a238ac0a90e3e137438e871506b219da3a7c5e707e11c5629d80a9108e1c7c11d81ed0e9a14340458087011a02041f283090e361c541ae839b02361c5c17a842509010f8e287838512ea14321eac38507a902a61f188470a720f8c05486dd11ee1c841f684df0dee136426d872b0e461d3c215885f0d821c94246875a81531c64054823d071a0dfc4c3850c8e9f1d3c38d84dd13021c723a7c3e309fa09ec1c4874e87c721244c287130a721c6426e871d07c61c6c48584db0e460d4c38b897d0a1e0e341c7837f130e1b121f1c9850e2614e41c484db0a1e0d24391821707c60c1c010897d0581261e23583d481a7034c1dd49858a72242c286498186a61c5a4bec42b084a1b0439281bf09b2137c39586f704aa12340ff882512f706fc12a858d113523de29c890b12f50fb64be88f70d390af615e801f07d925f64c0897d0e36135c4c249718a1a143c2358970930b1c8408e890b03d9260e046871a92e31c641c1897093031ca426a897f8e3625f6048869c92f7143c286837f12e925e61c485390a1d25de48e86fa92eb1c64234847907a925ce1ab871c92e30e441ea495d84362572145c1b908ae0a2c4088500920f1a7c48386de92df047c11581ec92db0a342b885b68adf0b1c2dd85c6826b0fcc1f881350ade0b1a4b5c5710b4525a601082c092cf133428d4965822206dc22988d092c7078c0f2854e91c3044445188d10b0e1324470496188ae113c36e84610e41043e101810e929b13c41fe841f082a1c84391844f079e13fc30d86210c4620042f08573129a0f6a4afc893106212a24aec217043e1b7434e81ed023623da4adc24103da046c45349598a8a255a450c95508b61fe63fc86230a011bee1d48518836b140441884a6821f00e4204813711421bec0fb814f021e06d4012495783a608dc14e495588b62442478c12711e1210e2a188428afb082403b80b3840e082421b80b30afa17324a9c41f09dd232e22b81b71195093e11b824e8c0b1acc047860492a3023c2ec49078482241a4a7c203040a1be2483c1ed003e046c483494d891a12a40a383f2902713541bb88129297078412f88ad04bb208c481425b84ba096c1864949810617ca405c1b31015181635980830c0920e611c869c849f0a5c14e81d11071030e12780c30511251e11c86aa914f023c453494583d20cfc2b440c3818608224a1c3d107b122be0f088ae9263078404c8930918b1b74120869c851f039c14745f5835e095c14345918b22159a230c12711890b8e23082e30be925060de80e5051d24fe35a82410de1172635782410dd50dee2e4837a927b08e411b8698818f031c104493b8d5e24e6041808f0c2d24de1bc845509fd24d60948127023a246e2f680830d310f4e1e9891a916306e435e448989120fc2138c29d04e20a5a01ac9350aa200d44584935821204bc0a5475783e61d5c0fa4151806a044c0a84933811e1852498c25d03e924be3d080130012004430a492d81ce0a223a9c9290ea524ae0da8150925311b423c87990026002400880148ea71f4c3c88473002600243a9492783560a62492c1b7037e1b7a48dc10b07b523de041808f0e29005e0a58017029d20be041808f0c25189e12885d28b2b007c47b4583849621a22b6c0e3049e0a222b1c5630e8a149439f45638a5214fc3f2426189f60984248851a808f011c36586d90dae158c446869685f71b2417d45638a721b3c1af86708a4f0f3c07f847b8ada18b21d1c08f0be10bee0048013002217c207fc2511205011e02380ff0e1e137c3f3427184e2225a10cc6f504821ae207fc0470c4e03fa0c2c48d0a3104fe15b83a281ff03fc48d850e81ff1c34393813f0e8208ec29485410a7e1fa43e587e109f603fc37981b70a22111427584e90f7e1f741d48165880e1234417413f8d221ec409f87e10a7a193a09fc691040a1c3439387b1037e11ec3ea84d70816) (ReplayFast.packedGroup 6 0x26bc04280910bf526be45386aa933f10ac39a84db0e7a267c08b8121010a18324cfc48d10b607b439d8217132f0ffc4c14991929a265c21584dd1321265e26e842b0f821d0c27786c106b226ba4bfc42b129a13741a08984929b08044a6897e9307134c227895e8dbb134c36e495b8d56256c373494d86aa25324c0c5f901061ac2473c22f04210a2e215828b09dd2216417866e88f7078423d4823822e04844cf428b89ba10ac4c0828b0a8a265c33c428b930222044d18885130613c427e851505161a3c2a689bf113a00ec21584df0e1607b4411829111cd26fe08b8121002a0d5404289a0937b1f3429b87c893030a2c4c089bd040226fc4e0c4df0e0926fe2a184df0e1526f6347885f0d1126061a8898092ff137c4bf49bb843e2182145c4dd129a0a2a13fc4df04fd26ce39e81b90ddd269639d81b90dd91b7622786dd1351260e4c185450a761f8a4c1c73f0a6e1d0a442c9a50e8a14ac39f48818a86151c39f428b8e6e15143de428388560ae444287ed05aa0b44184803d130509fe4408283023e09fc100828b10be1c141ac894c84ff09fc1418121022e21dc4d9888093731cd429d87b2936726cc2a3860d010a1cd24d9c4dd13660d643d380850c0d26de3068545002926d61a48085054d26ce3d480850c2d09fe141811f10ee2204215834109ba261414082010516217c29b827f0e1d26be3b387cc935b1ce44d5c2390d5d0a2e100828a8e231d141008710914b068c0bb427f89b209fc100894d0e021c144528710910322044d3c4d90d292206141842b10ee26b434984f109b613743468687110218ac4d386890d82150c4d549a790da1bec13f848d0cf21514347488191021a1426d868d085618d424f828310ee26b434981070bbe18744d386790a8a1a3c4d4868b0572221416882d5060601c44c149a989a6113c4d849a78502048c08f868b10c219ca440c28310ee26b434988810d1e217c2a286890cf209fc14088a51299220614189a7050621dc26f8675135a1a4c4d486790a8e1a241bb888109e2115c27f861b105626ba4d8c3cf07fe0f6a4d7c5150856048c26d84dd0d1a262c0f88868935b14ec29b89ab8cf21a3c4d4c1b9134f047c339483f889e13c441f49a58a5e15143f249a38e7215143e449a18e6a15143d7499f8c32264e04186aa9047026c12f8993104621b246ac8d509fd20fe41f84fe933b08e435d499b8e6a2666048869e931b1f1c3e2848d03da262410b823b046e17a43e686eb0c3a21824c3c70306aa1c0241fc48d0c3620044c44283835610ac0ad812d09de0a0c4c384d909b6137442d898b131a265c38a873b107e1b041ac87c4932f265c39b873f06b2150c39c49978d8215143e4899586b21ef24c6c7c30e8a0d6436087ce8e2b13744c884db0e2a1b044c6861b1002155c26d865706b21f1a4c9c1e104be07ea38ac7430e7a134c227848d03da262410b8714932313bc4238767131f0d6439b498d931e0d644c687cc931f1f044c6c1ed09a6113c10b8892931713bc33c86950d0e1a3434586c10a8a211c344868f0d26123427886fb104e26261e783ff07e5261e21584dd130b23f436087350cf20d5439b48fd91fa26143d483590f4d26161af83550f6d23f634288fd0d11260e36085450671007617283170632007416842838506260626f887f040225fe380897d81221a6a145c6db03721c2a141c42b04fe0a0414184ef129a0d441aa86890a8614e4347869303720a2c339896f0075253626f84dd0e060804343428b89ee1354277835106aa1a242a1868f051619cc0f682410cdd128e0598892887710ac01f816080eb01d4251843a81ab08bc11d872704a21d0204fc0d5013d22660f0821b115a2264281491d808a02b247ac01b015922ae278848d1126257c30d827f1155007600e82c282bb056c037815c8ec71aa43b148e58f3a11a423c857a91071e7423984650af5210e08e81ec903f13cc22485008e570e5c23985108e4303cc07580668e3b22b409b84cf07e51c4e1ff806a8dbb178c449403b910625fc1aa803a8bd717ac49646c18a8e13ba320c96b07e9154e09b864110d101b62a1833105a20b5c00e804100da01bc42183cb06d6154a320c82303f10fb648e851a87cf18ac2ef83d887c70dd441a406b90d2123448e403b80d600ec39483e70e26136439584df0dee190436088f50e2e19dc4ae84dd104a0f8c42f872487cf0f9c26c872a87cf190436088f50e2e137c37b803b0e520fb427886dd07fa109420f84150e4a1c84391844f026e12341e7894d07e617a440085a50c3a17fc31685010952085c0d583e68dbb13bc32086c109b61c8c26f86f7026e15143928407091a137438e85470e3e00ec39484f10df618bc2b883f3079e1c8428a88e5103e11840b281b70db9190633b88f50e2e00ec39483ed10ee260438f864109b2136c26e872b0e461c7427883e312fa151427f87250c36123441586fa87c71c74395871f09be1bdc01d87290e26257412a83e3114a1c6a320c9810e3e190433b498191ea1c5c43b852d0e56137c37b85470e26095401d872912ba13c442f872508560fb426d89810e46140443788689303111422b844f0dba1c8408f83e892fb207c392897b884e25d62a284ee8c8300ec320872892e704b4083815a91eb19dc47a888389ba1c72418c4f109fe20c444149718a86))) (q (q (ReplayFast.packedGroup 6 0x1e2425e886d035618c42dc889a8b27136c3ce42bb85da0bbc172871505761d8a238c9f30dfe1b24401879d000e1e6418b831d097610443ca8137138a1e34238859292db0d6c3c445938f321e7418e8317000e12ec212876f08221e5425f81ab0b961e4418d84dd0f120f2c16280e112da164a4e2c7990f3a0c7418b800711bf12ec212876f09ba0d5c3c441db8f3a001c3cc806500b60c5c18e8537097e076c121850c90070bbc17682e50f321e7440184270d9208144f34855843e2282401c79d0f320c7418b8007097614ac3d285430f1a14dc3d084bd0b961e4440186c9039e1b944dd861b105627ac278886d04aa1ffa401c1ff0fff137c37f45cb80b6001c3cc8317063a1e7420c84bd00ca12ec2a285cb102e076a2e5c7990f3a001c20c812307d112d612a857e890b021c124447186360c7412582550f4a14c429042bb8236049415d41f9826e07e2237c1e11389001e003879c82c30e241e2401d8d0603e44764007800e11143cc82ed05de00743c8875308e211bc37284df0dfe13643d2841909b61e5409b816112ea1cca15dc0830b9505860d9821f03fe0954408889b09921ffa0a9c5df080100760038799003a136c3ca401d8806137c26e86ff0f1204dc00e81530ede0d6c4f84153828a10940468152803b13743c483d7088a1e140b0801d0edd05861e782c51006100200ec4250039054e18c805b062e0b4442a82bb0081001e364800702a6055617682ef05ca09043b14153823e07b2003c6c9000e1e72021c03f10a9001e25a8799084e001c3d0853711be054c4f781ec800f0bbc17284fd090a136c032812309be050c003804302c21fba021c4dd0f12048c213805b062e0c740aa84c10a861e341a8878510b6023402144b58f3227d417782e5090a1e7409184b493eb1e64469879c93e7137c3ce49f1811a1a0a4f7c2e505da0bbc122876293db08bc0f649eb89ba1e2225ac41902b612d43f748119136204444949e983ca025c0fb49e78d06021c3b149bf810e1a0a416c539137d046608c882c93cb087c054881110c1278e1b086c693c3021c34749df89aa134c3d54909921226c24eec7bd06b61dea4edc3530e05276641d88a2846308c41df49d786be1a424e4c40b09a6044c15889c893ab026c15949d3891a260a4e8c7d50fc2113c3f342d985b20b4c20a820c939f1b3c0df87c8939b13c443649cb939627343e884070fa52736201840b0fb5272e36886d507fe1b4a4e4c44f07c1271e28683090a1d271612f81f29213123448449bf871e143a4d1c1750429165e269845b0222165a134c4650a2505ce1348173041d261e04880870cea1c3426e8986931b118c1f44955816e0842497c43f041d24b6232850c90431f6412a87068aff24b441085b088df11bc231892e81d315fc074494181062144499493786a61dfa494c7c111df0d6c3bf48a7879e04dc20183f50bde16942af862d0eaf223c4564371816e0dc22b7c2a10add003e005800e80eb0c3c03a4035840600d220ec2030ead058620e8160913307fc44c4313862623ba450c4d3114119f6189867c832321540c8456f862615ba148c4d3052120fe269883e83cf14bc1274047828a011a008c1e7002113e61ff84f880db1094036488189a62552417c4d5126d207e10289408203079c08045e789a6207a200c4010bcd007600e88548a0b028c282413f88de04fa067c057019d1c9e44089a28af702444534559810e20ba244c46912510b263ce857a841b00c4164416780761c9a008c4f702ce0832004c7a50012004219fc33d067e15642e185cd058e1222268c8c90abe134245bc4d9131a1ed426e87c306aa22da03dc07b0159267e01f884c933b163c0a548b789b222da40ec81d0bb92646045884c90b7107c42d498d8122262e26c86ba914b11ac286489989ee093444c45e38bc6141a30fc4270a8613ba252c0a1015900463d28013002217ca03ac4a500e905de1e7840107b502e61348215020605da007c0b9001e001417a861f114a085203fc4eb00fd15be1d483a70add2616234850c90df1694316890287d700841f5474f90de240a282c1f10a0a13741ad874e8b2710042c948c788020f3c463416182c212d41f4497f884e13ba4bbc4f10a312536358808f130123ee04985fa8a13085c116850891672144041808f0b951fe614e829504e61c823a7c73704021c0a320c70504021ce20fdc64103f51c4e04280930c251c463a784a68bcf135c45945098e221402282c72f04021bf20aec15b02ba077a262c0910d690a4622787f913510a2e28484c50a090a0e2f384a8813f115c449407f80fe027a13fc3ff091a25da12bc257092a146a0f8c29103e21a4c47d8851110907c614884d90d2a0a2c13f842b09e207c434486c109be19e433a84db04aa1a34434862b0c3a127c345812307d20a0c0f684450d0a085c26a8892893f13c422787128507048c42d41f18522136434a84f109fa137434386350516128413f842b077a0d4434284ef09be127c26d854d0cea0a0c346827b0d1612341ff898b089e07c41f64715842e07b2388c4f700750a4626f8291129a1374215898509b21c444ce81ed010a045c09085f2852326444a6828b09ba09fc215897f133e26fc4e189c509de136c42d81ed0522056c096898d06b21c543dc49c58d5608e40f649c388561b024dfc121022e) (ReplayFast.packedGroup 6 0x8b4357494192821ae24fac2050d2127ce10f821b138127c61168940927324e41f0835f06a227be26e868693d708ac09381ec93cf085c10f895d03da0e8c00f891b92de214448d49bf937e1ad22e9c66f043e174c4ae486789e216c42d9882b0c3a146c27f848710cd24b649686f29267020c499492d925a1ada4e0c6b70de624b40b349698ba619ba49cc3e113ad24b611880ae8ba719cc1188558814f279c4b4892d0d5e09140a482350d9e0814053423590a224e20a4c2551381029e4b489e7125a0f844f584df0e0a1b3c0d986af11fa029c2e9803b046a131c4f740a78b6216d42c589f1014e052409b84db0f8d27c62ce81f913df139c3e34479872e11e24f5c8f90dd5279e4b487ca93b3214449d49d3846224ea4e2c5050d7d1fce36a86970a6e1fca4dfc6f1137b08c44b6c083011e00521d1c6970d7a08c404183a292d30d7c4964371870a0dc2395c66f048a1caa496c92d07c2137447e495f898e1a32496c3e10d2106660cc83f288f311e4288423589fa26f411a472b8a6e13b6395850f0a1a0e1423284ec922b2764456490d88b60f52326c2450d5d08d611a850f11e6271c32648f389fa1f244de892c8f2b1e5435648ed8e060d5c37e48df84821ada38cc8510e3121b604580810c291fc604386988a3f02042fd44cb89a607fc0df844f1021131e0ff82550fe2147a1f0c4cb0dc90f761ee84c707c102ee10780bb04291ca606586270e51132e046886c81af123426540bb81ae02ea463c20f03da020404581030c1d22ce0df848d121a0a3244bc3a9104f137435647f18fe2209c26688ac90db021c35588530b1121760f680810116216608d85fa90a713741a886ac906314dc4674827891a101c43487f1104e1c723f8c5a10c5a168c2b88137080e145c434451f84aa123428f86310c5e157c2b887f0900704dc47947ff826e11ba3fcc96703e51e9608987a48aef047409486108aeb021c34d4495826e231a1f2c1b313c9032e0d980a8813b0f9428640179002167412a8137115a1d5c0fc871d03c607940658495013a15d42bb80170a9d1fce28789c70a1a0e1423282fa8f4b0ac41ef47578b3a20ac3ab47a1825204742f846f784aa094437b40178ad606f400b44cb900220ac1f984cb03091e7605e82148f33137c2c4479586ae1a920b1c1bf120104160b181048f230f3c20188808f1b0ae420d82d08f130d443df4785822e0484306476f822e048430c40d581aa1f9a399c0870d651c86040808b0c311c66040808b0c0d145e265851707e51bfe043869e8dcb021c35746c9810e1aaa354c0870d711a0e04386ac8c9b0e141c84009872e00222e5c6b3058a1a922c9c1250c2d164604585fa82d716440b54589810e1ada2bec081011618422b2c0910f6114ae08b81210c21031e063857c88ef214423b81ec89db092400984ec88ef007c30844678de611dc23382c88907120c35b44ed80b6184a129c25303620a1a25ec24900b6004c2fc42338466143225dc4bb06a20d743b944bb8f4e0d5c3b84483870a0e5c1644471870a143a1c8c05b0492004c30b438385ee016c00982a686f7004c2ec43238f520e3c355431d8efe213c37142e38efe212c37141c9886e0b8a003c00703910c6e00387f88633001c3904317800e2452127c007049d079e00381e684e3001c1384305800e2172009c007002509be003826e80e7001c03942ef800e225a176c00710b1019e003806685cb11641bd42bb80420d2212cc349060a25a20b0c58907bd010e27387be803b0e541c183910ec5001e3ce80070f420c5c18d82590f1a14e400e81610f0900764f582590f1a007400388490f4100760218683003a10ac1b0876e8087001c3d08539062e0c6c02183c50ede0e241a9878484b327ac1ab876f00860d643414043803a10ac021424d8802214c253415d8a760556114850c8287161412c411989161592003c0070e661aa411c88b300390196192840506ee13544184007800e046437281b90f3a0aec03287910b261e541ff89d3116d046615d801d0f3a27cc37f80650f22134c003844f12de1c6412684f70a02186c415800709b622dc434879480cb1e7400e812313e609ec27e806502aa07b2032c4db003a108400384a100ca0bbc172848302ba04640a142bb803a257410f896f0dc9007600e86c884ef06e422b895e8493023c3b141fd864612ba0edc4570a0102e605c821082df04dc2ab401d803a1e7203fc07f03f9018e048824880b7020c3b1401d803a001c18c831709b6137c45b84dd09da1e5437f8789091a04dc02d87330a76151c3d0878d09e20d5c37d876f0c5e0b442b889890f220ae41a8878480b7137c37f84db0f2a136445b80070c9a0194031805b04f607fc41282771296085c0b381ed0422083c00f807d02de1fca00ec2ed05de0b943b1801d0f1a13743c48359137d007618b831b11da02fc1e240078f3a1e640ed87330a8a0aec3c6801d0f321e7418e8317000e076c3998545097610943b784dd12d90aee3cc879d063a0c5c00381db0e66151446f41db8b961e443ce80070f320c5c18e880303b6109c25e84bb0356073c29b852b0dca1e843d2821f08b6134c40887fe83b709ec15d81db0f410aee36488030b961e443ce80070f320c5c18e89f30dfe11c42a1852b0f1a1e9427882550b261e541e7840310aa1b9415d84dd09da)) (q (ReplayFast.packedGroup 6 0x1b320ffc88713c619c20fcc0e31069005e00b80a3014e02cc0fc806d855201b20fcc01709ba0d840e4c3550ee503a635981ff0ddd03160418950802f02cc00b8971014d005e26d80b3014e217c00b8217043e086c01d81f912d1005e05984df0392029c2a184dd01d213bc1fe8683010e1a6c35880a9014e0ef435986370d4e1a842e58017018903a605480a7077a1a34319867b0d0219d4345867f0d0e100c00b82c5018b0a1c14485f5114e06f406280e88393095426f81c887f324cc35c425383c213c42ce85a7105622bc104851b11b20da42e2411b8d6209040f6812502362602118c4f10c36189441585b90a3623641438289092203140e180e883f3021c42e8698839315d433a40b389b602ca052c4f1105e095426a889b04a60a2428188bd0386038c1f14099826e095427884d50152029c1de80990bea0a2440f80e30ab6170c2ed80a50392186c449850306f220d421984350a3618c4317855f0ae207e438e83f90136102416341c98b3a1d5c4ea81f8814b13541ba85030c36167405281f8813313c426a85b10b66167441587570c3a07e428d850301360264249837906ea20ca059c4df0166049e36c87e301971f7c263870e8167137c26a84f101661afc36a86d304aa21a4315861d013e1a5c061c6bd0482020c1f081ec8167137c26a80a9024e1e5c3b087db0e16095409b86b501660f5c061803b08de22640f0859f0b3a0de41ba85810c3a16c4065895d09e2081c0e48892818708b421d81ec816702a412a87db069a1ad409b87610f2e198427884d50fa6108c1e786f1127e08c401d846f11320784029859f0b3a0de41ba8581128a16c44ae84f11126030c0594231810608c421c81ec869b1214347401784aa16c42da859d10021d5c2c581f90ed20d3400b412789aa02a40df81270e1215dc3e885950dde087c22b88108b2b1acc12088430c0915de3598255037e279426586ef12ba07fe1188604824f06fc2638407091a09dc36d85770e0e049c38a81fe8aef113c06a8909020e1c5221dc8430b2910e600f80148847272c3e983eb879e21521b3c407087109de10f82768287050c09e41ff82c627ac01d40a983fe02a4100870d06aa13ac3df43338de6047c46f81ec83ff09ec0ff80a8850309ec0ffc2050402137c4e241df8b121a420cec50f06fe220c28640a9815206742c484db0151067626d869081531b842c486e103fe0d9c05480a70c3e0d0413d864b031a00fc3bc82810ef500fe215803f055226420c6c61f024610841f5843b07d20aa401f8423033a22e416b818d0666077a140c64b014e0a0426e847b81160d04106872906761e6437e877f0eea1ddc2bb83cf09f611ec48147998856267a394c7730f82193621588488c97029c26e83530c990fae091842107d6192a38fc9bb08b618842f0840082a719dc22981530c010a0626a828107e11936165861f06821c643de87bb080a022c32587b90e3e135c2ff864d105608bc48181668c97048c210864a8e3f1ef424687b909ae19dc326871790ca1ba2370c1ff0d2207c433f84dd06a61a1a0ffc3670dc2021c34d81ff0d2d1b8637086748cef06e447b464d8f821ee414087bc8afb136c39945778e2e08bc040850990a217621b3c79906cd0a061ff844f05010fc604386b0813f087c04f428189e222ac140806a854b0a8415283f0890b021c35a40d5891a265a054c255049602a406a86f70cea1c3c11788c681ab02a4128824b01aa121426f81eb02ce15f4081820e890b19dc349822f11ce007c107807d0206184a06ac0a909be03540f6443989ae09f60888453121102a621c80a904aa15d2054c4390152121413e85090102021c32088510d2d14ae29586d68a1312140f6427d8102135413e81ed09be15dc3ea88610c42178428484e90fb9190634b81210bf5159e09187a08a13116c1e784031221121621c84fd015205e413d8485045a137c35b443984aa19d41b3c4df0d2102a60548251118a031e115822d0d3102a612a80a9018e0d9c0f643e187c2047c08b81210bd90f8635e8125023617c21b3c6f3023615f2063c25104aa02a433b867313ea25bc33840a983da007c47f808109be183c08d86da814f24e40538509127227ec49c80a707c21a2421c85670d5e08b438f84f109aa085c3aa878b03c202a42d885b30b3a169c30e8497126208242818501012e0d9c1bc80b2815324e405383e10d1210e42b386af045a1c7c0f084d5018e1bac10b80a9051219042cf80a5092d190627885810c3a22440be85008acf09444fb871e88731a2413d89f90c81029e49c80a713b21b3a053c9390f9624e405384390a1319343e6443992720f84344820513fa029c06386eb0366135435780a913ca16cc3e2861d14021422097c0e50acd031e12086ae814f24e43e58829068224e44fe83e10d12081405387cd09aa13c44e9803b0436031c39481b31405031e49c80c71275014e102861b00a61674097846e818f24e41df86ea80ef16c42ce85a7018e125a029c1e1043613c4102861b0c4a16742d3882b0b72125c45789311122082446c851b103e01dc21c836900a5274e1f089390d1208144fe8341014e1f3427884d513a606cc065821f140727942d987c50c3a1404500c44508ae1f2420c893b13ff04741f449d392721abc4e986ea93fb24e412a89fb8e0a27e626f87ca93ef) (ReplayFast.packedGroup 6 0x1adc1c7851111ca0ecc1b8407d837e1f541b3892c804300044908188803713a4128816709d6092c04f822f014e000400d809f0d6e0e3c4aa8479123e0b2200dc277028a083400084a1085a1f7404f824b000206fc11788e70faa1df41b386f30bee01f4308802100360b5204fc4a1013d09de1b08188826720ac2ce849102661fe2126c33b067d091e2698246846306dc1184247880a1daa119c3ff121108c6201827c829305243e741ff880a09320cec53d0339070e26b87a4832f100c4014143929e2712097c23b10a1027e09780010fc202a40cb84d5013e050c0008332836321a41e783e6832f050c12a825109aa051400081670e1a1adc11684e90fba24b410f80bb11721f5204fc21f037222a404f411b82361ad20a1c189028600040c6c7dd09ce2482074c0e90e4506260008691000216220a1c0010fce00040a187e08237087c10d811b0de1050e00086d7091a135400080a9080e09dc0a189c082c3135440f83e311d1050e10d8162825f00043f3411b937a1c9204ec4d506f2116427f402390b21a6200bc48d130606fc05d4001814e000400b811b0002005c05380c50046000400b80a909be09ec26d87df0fb6135409185950e2a1bbc4d984570139008e0008017014e008c08dc5430fdd008e0008017014e008c062c5390fdd008e26e80a70002005c26f80a9018a0d5401140c589be0d0413d80c504aa10841a0827b02460634349868f09aa13c42e9886907d218ac2228814818b063433a40a5818a1a92011c7c10ca21ef43c387510e06048c27882550e2a21a4318862b0b72187405240178046029c00b800109ba193408d4023814e005c0008023025e136c3268778825f0d8426d803f8e661a32011c017000200fc46984dd000202a405384df004604bc32686fd0ef6095424683ff02c2133427d88c90076168c4b7814282c3095428d862f10ca050e2b986770dc504be3268772804700041a987bd091a008c38b403f814e000426e861f014e000400b864d09be13f41a0812f06a600fc12a83ef0cfe11ec3bd403f8cea00fc37e412f89fa1a1c3de8719091a090c39480230dd1046e3dc83530eed005e00b80010c3e029a07ec0e3025d02ee1ff848d089e13c444986dd01aa06d430d81c303620c3c400882b0aae146c01380fd04aa050a00bc0170176046a0a9c85112d9046e26e83550f7902ee00b8001015202ec01d81530fae25740b0827b1202046c4d241538002135c0cb824709ae00ec12884fb000202a44ae81890c3618942ce85b9050e06ac0ff811f06c2054c21584db02b6137c096846f0e1107fe13d84db1365065e01d84fb091a03fc1ff862b0c5e18742b9867703121bd435c824112810626227895d0a0102ee0a2827b12de02ec3eb86ed134a13544f384571022137c38340bb92de051413d84d70176136c26f87df13661c2422789e71021054e26d87788177135c4b7848d07fe02ec35c83ff091a135c13b8698817727c41168277011e246a00bc001002e00ec1a681530176058626d87d08177054c2be84d704a213ec05480a7077a1a4c31986810176174c118415389f600041a080ff0c5618740b084d702a600fc05d416187e21a2a0a9c0ff0c56187427d84d70176203427d80ff0c56187426b80bb0bbe100422786a881771a4c2e988c0802f0d044b78017007e136c349868f0d1619cc34685d302a5005e4b78017010e136c05d87e30ef61f4c3ed871f0de102ee0a286b301761dfc3bb86e313ce054e0dc80d481771ae4358871f0d3102763ef88110e11008e2028152802f1a4c33f868b0ce61c7c2e04001814e008c4b880230002005c05480a70a7202ec01d86d502c2136c04e86d2817708bc287850d138e0dfc23482fa813b24040dc86bd0486212a011c001014e07fc00080a7002e1b4436a80230076000426f86bf03c213ec26b84dd09b61b34369833b0a4d008e29c84350d2d000600b80a70a7200044a980a70002217c00b80a7015202ec29c809d042e20b4011409d8076136c0cb82450076136c04e40bb8a7210d4117850f0a1a271c1bf823308d6016c05d818913d908ce240843f042a01f405d41618a72085c4258161105a1b120b0c21702c1065e416809c82c310d4281409d8d6a058c35940018002029c00b8361100e0272085c05b04920dea04ec82d0d49008e10b86c50046143c219850c80470e3423e85128003027405380170a720d0421c8001083211b40114001802e136c39980a70a7213f4054857504aa00043bb810b063a090c371410b836604444708915088a0784286822f0075000605380a90812042c26b82ad0002058410b888b0aed042e26e83530f710006204813704aa029c29c80a909ae0ab41e781610aee11d4119803b09f60784237859f0b4616042ef8569128a15c4103840107be1e9415187691006065c21b810b005200022bbc4dd06a61ba22bac4df08771bf426e89da8873005c395809c82c30f3c0d9811102c2228a219c46b08750276053801709be10cc26d8439013a14e410b882d0a07143428789c708d210ee1bf8762813b029c054809d090a131c399409d8a721c2c3848163007613bc4f6822f013910e6347895f0ce910ce053801709b610ca21ac38f10f110ce2178848816713743e04017802e029c05984dd0f82217c49b40178166029c00b81ff910e01b40ff442386aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2740b0400180c6000400b814510a20214048864103d90006000801700c6007642889ae802f137403680e1003a136c00b401d8d9e0d64366401780fa005c03180470a6e143c28684650039011e03e809101c2028c18e807d041a010426f814300da243c05d80b3018e26540df84c70eb61e4c3dd875d0cba011c3e840c78e061c2c38483a9116502ee28a81430f6e19543aa878b02921f244e787c50e0a011c14640b384aa1a6a03ec4dd016501b600b8063063a0384051806d09b625e421984df00f901c615d8349056a0e0a00bc4dd0166005c1f580e0802f136c00b4047881616c42da85b70b3a20ac02381330b1615cc464848b02a2078c44781e50aa20eb41d7830d0b8e11440fe401781c2028c18e84df0286217c0598341041a02ec00b8041883e0ae416a82d100e2024c02040bb824e13c4070821b043e059c4be80e9067e095404d811b0aa60e8a00bc9cb024e005c36886d301761b5200bc3bd01c2031c00b81670dee1ef43b087970e161f4c0f082e51191031e27880170fb61f4c13b89be802f005c13e870909961f42059c0e10146137c47e80010e021b2c18e885f08b2131c216406389ba018a03ec00108ed018e18e80e1014601f40f880b3042e08bc122816700c611d4413406381c2018c0598245121e08bc0b3824309be000403e82170f6e1ea438286eb050a234c0dc84c480fb137c23c80b300c6085c070822f048609140b386f70d5e11d434b86e90e0601f432b40b380c6038405984dd063a032c07f80c7063a032c07f84df0682038405181f100c6085c0b180e706f60a3a0b1c31d01c2028c0f880630f6e1d543c587c50e0a026c0b1896f045a1bac487833281ff0c7407080a3019607c412e40cb80c6032c3e684dd04320382065c4dd063a0a0423c80ff083e032c07080a3064e26544a982a905721e3416a833509660af40204327863a0ae420f8063042e038436787b70f9223c426f87ed0dd61c141b981b304aa0a1c2d885b30b3a187444488c8850311e412ec4dd00c6085c07080010f4e1ea423a843502cd08661ac87c081ff038403180ff01671f341ac80b281ff018c07080ff05020d0426f84dd042e03841ef821901ce0a3c12e81670dee11d42bf87870ea21c0c1d3807684bb08b4115825c851f1454410834d0f71097627883270d31086607087b70eaa1e2c3e28705013609541f286eb0456058e0b381e105ca125a07fc0e100c603fc27880010f561ea436583270dce090435540ff80021eca065c31d0a2a018c13d84a10a9a254c18e80cb08561454031827b0942153427740cb80c609ec070821709b60a0410c816704ba137c12080cb02c603fc3e389b3051d09761288217121e137c14480ff0195086611684a11396085c487822b09be005c14485b10b6620ac30e80cb08fa06c437640cb81961b620d8c4f11185005e28a825510421c3c38484d3002d03161ff81b080c7097418e806309b6085c07080c509be0244117824310be050c0b386b50d66058e0b188b11201018e12e831d00c607ac42d40c78246216a031c31d10be018c49f8063018e059c10b831d10be11ec10c8217095a051426d80910d6202ec35940ff89f616c42d9882b0c3a03fc46187d0895b13ec1288217095a06fc14385b30c3a230c37682410d6112b634b82410d79018e063827b02f2018a063c217063a217c23d822d018e1ac435c86b509a6116c0dc8811093f137c34d447d8a2a13c4430882110d21f4223dc31d01c2028c10281f109b61b4436c86290daa1b4c4e584d311550976070831d10be11ec0b3825108f200043d784df0e02078426e84db0f4e1eb412e88c888f7000421a44798502038223ac25108e903160628188887f1e9c1ab87a8842b10fc10a44778f5a1ebc263870086e30dc436544758bd6244a22fc35b0d59116600087ae87ab13c440984d505120a1c07180e5035a15ac2ad85d707aa0acc438444d81260214308425790d2095c0e243d588be11342e642e58436094426984f10b3e16842c0861d0c5a08242f3889311d223641b482e480ef078410d825109a613c41ea828908b201da18ec31d08aa0c7449180e088ab1ec4223c0910d6d10e60488698886f0d6c374414384f608040a14435845a1aaa219c0010d9510b626d87ac880b0214049861487cf024435c431d863a038426e83e687e30aec4da43eb867e02441ac86ae87cf0cfc1ad880880470244042809300450f8e04288fa87bf1b3c36686bf0752080425a437b87be09ec282833f069a0dea1efc25512f90dee38286af0666172411a437181221a5a1b3c0910d5d0d361d4857e867f0244356433389a6087c4864327840a134c10f845b10150c76070800106271dc417dc35b09ba1e9a151c48d09e220042d285ff0c5a12a42568185088e11541938312831314e41c4864d04b105ae0d981bd02d50386070808d0311094e2698287102216c422c844904a509f641281bf093e1c1a0c4c1890d92038205dc4d3017509de20183ea81c3062443f409f8052009c1fa407d83c21634313404380861b5a023c59d1056259c464401b8002027c00d86d70d6e0914021c08308ed006e00d80010e1a131c3ee804306aa062200dc4e90036029c0008189040a06fc04f84fd01460d043ee807d02ce03fc31885b90d6e0a341c780e1008d01f600087dd014e027c117802100fa) (ReplayFast.packedGroup 6 0x646215819083e30d7c30b41e589ba199a0e0c66709ba00bc31d8667001a000c00580250382073e0e7860c8383199c1c382e900ba151c26c83bb06920bfc1e24025801a002c00186190cce00ac01681c10c8621044e1802506c219220e7c00109b217ca017c00d0016000c0e1866709b2050433182e90cce00bc0fa81cb0cda199c02f805d00aa00c4015800d000600b4005848d026e079431a8841039e185c1dc8649083e196c1a785570ca616941d4862d02d625dc0f841e58cda199c0e5820303d2196c20f864903ca199a0f8c8db02ba19aa017c2e90cce00340178649039e00940f2c35b03c9073e02e803100560034001802d0016210430b83b906ae07c2017c05f02820bac24d8031005e0fec01f866d0cc6072c0158003039e196c0f482030c6a023442641e9839604dc2ab85e90bbe17bc2c7855f0cce017c02e8055001a000c00580b308de17b446d815d044a19ac41489a8839f00c401582b705a9057e00680030016057c0e141418942199c02f805d00aa0034001800b03c619b400089b703d221140fc81410c921374329835b039d07e626d866683d3199c0f481f589b6197a0f8c34f0ca507a60f186670016128400680030cda00044db83ef028219241a981e589ba194a0a0c2eb084a05020afc667084e00bc015815e83c7136433341db801a000c2fd41d98bf600342ac41d18072215a0e7c08d0c69072e31f84df0ccd071629f884e838718340e0c00d0006002c2fd800d010e0094029857a837f02440068003001617ea0dec9dd0d1d056e27b815a835306a422041b9865206be0e084ae835b08f445241a1853a0a5c0e882ec82a3089c0ce80f306320bb40a8419d852e0a740ec82ec832b1494285418788ae1d2a0b5c4fb106d056e10e81da807f1f7401f86b30122056c3d6416993da09ac44f8215017101be02b806f0949056e1aa865682a3072c14a411989f605a408c40f7853a0a5407b82ec811305440448545011a233c3b8815b0f56106436084dd087d056e36584db0f5a05ac2a284db0f5a233c3b884dd09be1e9c38084950bd2177c0ad80f909761ea20b5c1d30dce1b2c26c87b50a8a233c3b8840d079e05ac10b823b0f6613c4450416b83b2072c42280ed0a8a233c14b816381b6058647a891c82b7151414e895904761b9c3c887b281d303a422d85e2811302243d74151811a0542044c0890d69054613d89a112fe1eba0a4c2f70026092402d82a70691050e22e818705fa0f720a0c32d034104ee39f813b0e5e1bfc42f84dd0cf2263c39c413f8dfe04cc33c413b93361bfc09ac3610cf104ce282894f0d8504c6116869e824f13cc22484fe823716f42e740c984c60824064851c82131bfc33c410180021ed4029869481fb22dc26d84df09ba1cf437c8737013603f2059c1b7016503fe3b3850c81fb20042ce848d080e04dc40d40e9881a2202072c515116e1adc26c80e481cf08b404181ed01221dba072c0530ac9038e45b87e681c30d6c37140cb89121d4c23287d2818f22b44b588628177091428640b3881604440a540af821204c408040998f0e0262054c4030f2204444ce85e4814f011c3cd409d811e252204cc7510ca220d203ec20102861c32029c3550002014a03bc8b70fd101b627187be80a701b4271805280db1f0c26e87e880c708d4367405389b21efa023c001116d010e02d8094804b002c001861280431b24342401783e607d409d8139004900060008447002d006e1178510802f00043d8801b0fc2004435b8245033a029a008c001088e00043d88011063a006c3f0841b008e004400087e70f62000402180e100421c3410086b713e60c7400d87e108361354278879b0cca1d9405789ff002e11141b285010c4a16e41aa83d4808f205c379402189d60082021c00100361f8418e824b04a2059c35b822d12aa02bc00bc41b023a04fc4c682c8802300043d880a700021ec400d87e1063a0cc43ea87e700420d2c02380110e1a005c021892d02ce014c27387dc80a7078410d80010dae006c3f086f3039e0c7421480e104021354278879b0eca0f3c02985b10b66219c2ce85a70c3a25141ba83791262128a029c1e10436038410084f100021e6c332889b051215b40728257038a18c40ca85ab040d010e070820109aa006c27880010f3619943b2821f066621844f281ad01c6039407e861b0c4a18842ad882b0b7217442fe851b07aa0b841ba833d07620f3c305806312c5005e07080010e1a080426a801b09e21e6c332876507ca24b40b3821b00a6026404e88e90bce094c1ba81af037a07e403b4011808e0c741a580010f62006c3f087d509d21f741e786b7002e1b5c214804302ce0044379811f039e056c0a080ae8023086c05484d509e200043cd86650eca038443089e5035a186c31286210b4e20ac2dc85d111b20a241ea80fd06ea0cf41b4860b002207a42a7806385620d1a021c22d0085005e05483cf077a000426a84f10f3619943b2831d05960f94201892d02ce086c00b85b10b6620042ef861d128a070c04e88e90bce0dd42e385bb0aa20b1c46640178436100c05483cf01c2207c2fa82870ada018c30d85e7002d018e18e82cb000219943cd855b0b860b1c2ed821b09e2169c400882b026a0fd446c849302620acc0b583690415011e000825509d61c3200bc4f100021e6c332876501c2)) (q (ReplayFast.packedGroup 6 0x6641585a7043a13c42298111036e102c46588a10b2e050c1ee84cf00d2098400c80c90091039e3d782dd0f6a277c3d887ab01661b9c07386cb038f08c401840e781ce1aaa0e1c9df02b506fe05987b302aa05a43a640cf852a0a5c067800681cb0a5414b80ef000d02ce05987b500020bba059c7b101ca1cd411b80b3037e070c35541bf838e06fa16ec4d90f61034606882dc85df1cd411b83bf1326186409281ec81cb039401042ed85be136439a80010f690b9e390868485cb03bc07d800c837f06fc35542e1800222dc3d842df92ea10943b884a101120bec34241f3826e078410181d1107607ca16ec1a300190b6e1128003052a03ec01242d3847203d4039403f841a03ec077803e84a302443da422d845a094433441358dfe04d439740358406252a008c01100690af600887f6802f004400b424d80220932024c0110091043e008810e84b7004412d42b78022107215ac0110aa90a7e00885a883c700442e641d980220c32037c05b00dd068607d802e82af078412f8137040621ea07ec3610d210186030863c814f00043514099810e0d7c339404f8106023c043804d0482013c1df860c80a303f409d404f810e01340438053011e020c3098241077d013633980530dbd004e4c3869a80231e6c008876d03421e0c16f82dd05b60144027804d06a6137404c401183421e0c009801109ba0d443c3401382ae0ff4212841f03ea1e5c053878e8023004c3cd81e903b200420d0c0910d4d055e277879a80231cc400887a281ff08bc1168262814f004c3cf831506220c3c0d0406f8456144a009c01309ba1e6a009c78700260d443c18359053d004e3cd878703c6029c398805b04760ad4340808101f2137c2778063053a0a5c037819f097207b407f801302ae11ac0ee42b58e62016c3a681fd06aa1e0a121c1fd04c60914236825883c70ad43d1879b00020794398823b0a1e094c12181e307750ad628a88b70f35004e28789c704a6004a153c1fd0a1d0a7e0468680807f0034015803f0981032627d80c881d3134c07441d188120742093c4d3024d0a3e2a288ce851b07f41914289877a152a143c3bd073d0a161de839a85030ef41cc427d877a0ce213bc3bd076d09c61de839c80c70f2c031426f8792018a135c3c700c5098e1e2806284bb0f3403140fb81f6018a077c0ef00c5095e1d9806284ab0e04031425386fe018a128c37d00c503e607c8062849f0f0c0314249866e018a122c33100c5090e1e08062846b0ed4031422f865e018a116c38700c508ae1c68062843f14c4031421b8716018a10ac38f00c508362a480628417150c03141fd8712018a0fbc53d00c507a62a3806283cf14d403140f581ea018a0f2c53900c50766296806280b7150403140138026016c12485ae8343113c1e7871081ef089407b4035806a053c01b830c82370be414f811b0655018e35780630dca1a24048864f0f5105de1e7881d02ed018e03181a080d713c42038457036e01aa031c06306ce1ea402989ac80c7018c0ec87c480c7079c1b387a900a61ce403184d5006207944d581e90e4e08c40fb41e986ce1ea40298739135607a40fbc6eb0d5e0efc041859303d907a61b387a900a61ce40f3803100c6079426a87910bc2188435781e910c107c610187fe83d3018c10e823102ce05443e441e786ce1ea402987390d9e1abc11c823480c71f2c03180470e71078e06f829680c71abc3e587cd0a7622343e587cd11f21bac11d80630a760e541cb83850f520e44479850d088a11a43e284d713f21c140f18805091a079626c87ce83c700c43e541d9908624ea0d0c6e50d11060e01282108303060c0c084a881ef000c07b80ed00cd005604580810029000e00181a082a3000c0a8419d8006067207bc00301ed073e00183f0800f000c00341c380060c6a0dfc00306310626001831682bf000c12740b38006079a039c00304e1019e001830480bf000c178405d80060bca02ac00305cd00be001826e805b000c039402b80060bba012c00305d900360018066801708bc2874003837e0034005800303b20034005800300aa017c02e884503e2199c00680030016073c015815f0cce00bc00680030016270c36081e50bb210840fe86070bf20b0401284d9031217cc30a834909f2113c26984f106e62352015c00d0006002c0f1800d0006002c0e186670166005442f85d9005a00ac420835b0c2502ce006800b000600b401581c31082184c05985d906b6078e0f28606839713bc10580308167199c0e18003001a002c2f881e30be6072c2fc80b30061072e33381c30a8e254a059c1cb026e003400580030cce00b401588410c26080c0f4816f088a17bc2f4855f0b1e177c23780b302ce17b411584dd03da181c083809b136213240fb41c38006003400581c282bf057c33141a987de06a201fc499007d082e1f7842e8413138401f420189ce00fa0fec417007d07e6274803e83eb105401f41db882600fa0e0c3ef09390646208803e82830fbc218403189b600fa017c667001a000c00581cf001600c401783030612199c2a383cd01ea076a018c02f06060c1c018802b02820b4c324414180aa017c02e8141108a00bc184830706910506006800300160d7430b402f80060704017863b0282199c02a8031005607d40c8864883eb07040f28653001a000c00583570c2d) (ReplayFast.packedGroup 6 0x7b42468107016617844d440ef808e241a040c04f008e02043a2813b01de00c4103816709be04fc37c894b0fde1b0a040c93d044a013c26e815909de107c3dc81ed003e17e40428081003a0d543454159809e13740ac81d90f721ddc0be81a786b61a2a0bec0f903ea072a0acc93d023e03940c9829d05ca235c0d3815882030d4c00e404f8202000445d81e90202000402786ba820307a437f817d1332040439a422b80021a7a073c6b513c21f8426e8994809b039c026400380060132089c113009905e616d804c80c305e403040f781ee0132112c3bf009905a60bc8168835b06b402641c5838a0132103c9eb009902e60bc80b8801f05e400741f592b201320ecc461009907360bc892480cf019c02641a582f206920e4c86b0099062e0c5804c834705e42404193839a0132095c1790255047e08f804c831f090402641898fc213743de87af090a0d54347415380b607d201bc037125504563f0815309b204520a9c6b50472054a0bfc86f0aad05f6027869e82ef087427b81e1026e22b42cf85a30b0218742ae82070a0e05fc0be814a82bf19bc11f84ec82af06dc47b41498d22052433c8001134d05260f2823b0a1e085433740a788ca11cc053401590860052004c0090d75049616f87ae822b1f94000813a81df1f64000873a81cf092c12f8295044a059a068c25304560b22061c35f08a902ae029868a813b102c0ec4055822210340db832504a1012e20f86a4800708dc1df800303d2012c04281ed024a015402f8091050d012e11b83bf0185000e11b8003013a007447180bf04e2039c26f84dd01de03ec172824f0076019c14a8031116e092c0d181ed08c213ec1858107023e049405582c300960b640c9844501a21a4c34386750d1619fc26a833b03c205da068c423002607cc0e4409d812208dc001809d052a092c042808d077e05e40498713022a052402e84ef09be03ec089822d00620344025818f007611840c9810707c211fc0f984250bb1027611b8085077e019c07780eb0291000e11b83bf02f2062414e8003035600ec04e808d010a13bc01888b707fa07b4049810707c21c4c0ab860e8293024c0a440c384e2020c047805500be0a0204ec2370312098c1df829d039a000c01d815f12ae05e400982830186080c4b6826b01390a0e35a803b0d2e1aec101826b929600c2131c26b04e2098a135c237077e1562131c237077e156411b800302be036c435829d039a0a5c03380df0cde02b6056816100c60b3c277421f848a087c131426783c2097c448424786ee135427f41d383a60132059c4f10c42180c31684ff094e14641b980b281db18b4310825f11b213fc1d2837304d5037602b80ed01ba05820ecc283032d00462468407026e115c0db806b0952099413385ff0c1216742c789e90021036e14b829d00b2036c0cf800c827b076409e41438d621adc0a186b9050a07a443b84dd0d4a1ab412383530d55091e43b86a5006209dc45b8217048d0a160a186b90d621adc137898b09ee09dc10b88c30c3620ac142825f093d0a164e6882684ef21441f1426f90a61aaa0a1c6b70a7604bc1f1801d028a050c337853b10ee18e211ec44508a6143411e804c849b0f3c15682af0499056e12f815a84c3112c22e829e83370e9c15541998336066212cc0910e6a007429d87b084a3114c3a485d483fb070c38640d986de036413b41f5842a22320ecc58503b105761068297052a03bc01540e1841a03d410d815c8193016c1534099880e23aa026c4390dce013404c8698809b1bcc12884dd0dd201341aa86e6809b032437a86f3009a07a40fe874c81931bcc02681e901c213bc12c86e30856107c0fa86bd0dda07a426f88b701921b6a12cc6f304a2137421b40e181c21bcc26e86e881c31bc407086f3009a05be0f484ee81c30944379842501c1013612880a3009a10e437340c9826e113c20584f102de20fc40085a506e617fc31680c884a31fc43394213891a13c416283f70ffa092c132829b03560a8a0d8c1fd04b1006610e84d30362186c31286210b32178400c41dd8dae2144226415b8e9e056a0e1c1c303ba14aa0e1c1c303da08e435b41dd81061ada0e1c741000213943f441bf800222d20a4c05d00be01541438148836b0d4c352416d841a1f820aec24504b90536174822f04de037c1dd414381021a5c0978590826320e4111813082370084046887c8233083407c829a822b02140498054822707a416d40e7844a09c407780fb00ce0094006816d0616084c1b683a08177044c0a6400984a20024250856300a6021c34a40098012119405d4009911a0e1400440c9891a061425380b3874a0c7c131406f870a223200ec01d00d30b8439a401d80d20b9c3d883130f62254c00e4069803a251c421401d803a1ec2024c23b00dd007617680b30f620b8439a80490f6608ec00e806901ce07b43fd801f0476136426f80c900b20a740cf81dc81cf01243d982e10e6a08ec059801d052e07b43fd801f019308ec3a6850d138e02fc240809505ea0a1407c406985c21cd402487b304761ec4059815d037e271c4978480803b0b8439a80490f6608ec00e40498f621eac05986e70f5e114c4ef82dd0f6a13c4073871b043a070c30d86210c46200441585e100620f3c1ff848d0dba0afc2b0818507b204640da811503760b3417c856f0235))) (q (q (ReplayFast.packedGroup 6 0x59c025884303da1b44083808b0db20874063408b8a76016436580a10096210c36884d703da041c00f816709f6000c059800501160252025c0c90096020c2b3404b8192012c00140c9814207b2047c08f0011031e36e8030803f02840f6801f018e17c4041c0830011031e05081ed009a016436589050206031c06486d90f3a002a064c0590d9602840f6810710861b4406384d7000602cc002809509e2022e0458030818f0134338835f03d102ce0028095088a115c36c850d0a4614ec03b80010d8502860508370808f011c36b40a181121b0c029887480df01bc004407582f60eac03a409d891a07fa046c77f06ae1f02044c2390011020610d800880af06dc22b805680cf03d400440598122002202bc40f11b9013e1698008809b021c004c0090d6d012e00f812a804b0834012815c804708842d681e28013001435a84d90d76013c000869f0062123402580230d72002434b84dd0d5a1e5442384df083e1a6c3588137131208f42d2809d0c5a06ac0db804d1129013e26c86bb00021a7c02580230d72013c146874c809f008c35c84d90d76000434f84dd0d5a001435a8031091a002434b804b108e137c34d804f0d62107c0da404f89ae08f440280028097008c35c853b0a460162011c03100ae136402586b10d76011c34f84dd0d5a008c337816f083e013a02cc22b0d75015e00286b50006115c0048697036e136435d84f1112e0592025c0050d6a002434b8003006222dc01dc4d30461008e004869709be1a6c09b80010d3e001435a84070d4218dc0f480f909de084c0254009804600c401d86b1000a1ad40a1869d0012016422988b703d221dc352827b09ba1ab427c85e90bbe100402b40598326044a004c27b0076001435a814300121a941ae80578d5604c413b40098062001435a803b0d62015c22784d30856209c26c86bb09e2123400486fb035618ac31785df0ae226c44b9855680af10ac42386b88077008c01d804583d21fba01dc26f0246137442d8794805f080c0088002801313c4227827e800b137400280450d0e00241a88005008a21fa004c045000a015c3388009116e13c401782cb0942011c09d854509b200ec0338685006213bc20c868b00b20f3c1b980e90005019e02280050d0e0d4c01740458942011c09d804505be024426e802f05960014033405986920aec16082e9045e03fc069825c808b0d84017403b80121284023813b0a8a085c022815d0076009601280fb033900be250804702760a3c25080470276151401789610eed00be00484a1008e04ec2a284d90f021a940a88167008a000c11c80830062218431085e10f221b1c047850880131284023813b0a8a1364004802f00b21dfc26e86a501ea08fc10a847102ba09a40a6810a80b300bc002805900f7137404040598942011c09d854500b20f5c004802f000a05240d88361024901662508047027615144b084a1008e04ec2a280590fad00be250802e80b31ac411f847101961432004c4a1008e04ec004854500b225843eb40598942011c09d854509ba002400284ef106210640594009801201ec02c84a1008e04ec16f80570a8a21cc34b40578942011c02b40598942011c09d854509ba016400486d90f8221dc477407b80b215e42508047027615144bf84a1008e04ec004823b0fe50166250804702761514002805880131284023813b0a8a0014004805982be1a4a004c4dd0942011c09d803100060d8c004854500b20b7c09f84d708060f3c101807b02a2059c27d87ff04be07842cf80c706aa15a42ef82a1058e0cf448882610b7d01ee1ac86ac80b31284023813b06820f9c12c828f0d49002626c80090fd5001626c84a1000a01dc000805792f604ea002c4a1000a00be147802e800b136425080ef0009011610e8002800b023426e84bb09420014017c0470275001601781ef09b203e4277819101ba046414e808d000a092402c806304ba0544114836b0b360e840d48300800b13bc06e811901f2015c01781ef02c2001426e80a0800b0014022807a805f1284064820b119e036c4bf84ef01ba046404480f7005e10ea07bc0c90416233c06d80f912fe13bc06e811900ae1364124806304ba0dac26e83ba80af015c0b140dd81f200ac25c80dd00c5036e26c84a101b5032626c84a1019203be2a280db837e04ea064c8cf09be137447640b38eee069c3dc4095822a1b52045c9b1046617740d5882b0b060a52011c0470d3d000e0018023008e0422011c023000624f411285590a3e24f411288848047000c047808b0cdd000e00180230166025404786aa8167008c04186ab00070d7c00140ad8e5e14ec3bf40958146008c0018095031e08941af857a81570ac41264023804602ac0238998815724f40f6408192521a4a033c6a508be19ba027c35b0d49000e26c8002808702ac39d4003809e03bc49e813f03de07b408f8003008603e407b829701b60a740e4806701be02b2001c0ef127a08940648003039d010e0778101051e24f402781ed003e22dc11280810086062405983f8808724f40d6850f138e054c1298042820303bc49e804f03da047c083808100620f3c45b84dd027e08941eb817d0396074c0e28179009a000c0b381cf09f6078400e84d702b2040434381f30d99056633f87730d8e080c19d84d0827f137c00940b3889e134c27783fd0062) (ReplayFast.packedGroup 6 0x13c402184d3000200cc22987b1048e186c3108623105617842b9800d0222102c0c38019037203fc050832102ce124433e88d90496275c078806c801b001c021802508a6012c27887b1048e19943b281fd001a013e00386230ae618842f0861b1056200401284f10086114c24683cf07fe26a40c2848f0952129c0cd80748097016400380010066012c0128043009e018c02887b30db2135c02684df006202fc03b405183d20182027c007000200cc02580af0fcd012e02c80530096007607a801c8097014c026804b008e0d7c012800700861a1426b81c68097001c0008033011221441fc8007000200cc29d805c802f022400b8046804b02a40028455016a009405180b2804b021c0258005004a031c3d84025810e012c05a80a3009e019c04a8161008e04d40128201026100960218111010e0914025820d00a2116c269880511a2121c0d584bf004a0972025c007000a012a05ac00503bd014604380070002014401b8087015f016c0304087810e039a054c0590311021e0028455009a0d7c048408181de1ec2003c087000e000c0618080810f001c03440538f6201344eb4007800e047a01bc7e7000a1f8a00bc851123100361008788800f010c0408053009a02d40068007018206dc08a8013026e01f410180a901c5001e0238089000e048c34881dd06be1ec2003c089017a0754003813f01b60a5a006c0b5009a014c04080430942001404887e709a6116c06487910bba17942c7859d0806044425080dd010e045404a8203026e234401b89e9017606ac0068167015e154400b40c980a604ac02381d70179005e0f0825b002d02f60448295053a03cc09f40b580a6049408a804d0102010c03e80b50179030645b87e0816b08ec3a68169016a007426b80e7017f004c1018964817b014c092804700bb08ec4e387f5016a068c097804981060172006c12b0266058c14c821101e6083c024800d02e2069205ac50d0a1e032407540958e1a0014385408180b2014c0a6801d116e01343488119124101a600181de80a701640198069009a014c03ec8b70d2101de0a4869280471874011828a806700cc3a040238c3a177c269810309fe049c15784f509ee008a031c1e910ed018604a874c8017002c0898154809301dc08c80d8801b060c05a800c80871f5402487d700861b44026868b000a1f4c3ac8659116e137c018802f0e0d010e021873b011221444a6404980861cec29d823b000a000c0f68083129a012403180c902b202f405f84bd052e0a744d18061033e22dc26f815280c7010c322873a8093048408b85f8807f088c016c851080900ae02982e0804b009404080050f6201340a5402581be012400287e7041a01f409d803f004a05dc06086d70faa013c3868137019603dc05480670112249a012c20d048a04ec012841b098200ac0168062804b04ec0bb803f000a013c01286d708061f52012c24b041a00940e98142804b009409d8177007e01f4024800506e61f9c38687d509a6042206fc04d01bd00fe106803f0962050a060c309000a118c06040df841a020400e80b3800a1284059403f841a04ec0bc84c1007e00ac044815d00c7037c0314179841a12dc0a14073927a01ca0a5c00509420244029874082770c2421e8005018101f60a5813b000a013403e8161841a075c0a1c06702c104fe0a1813f001905de2148245041a20f203ec07d0d210586044829c80bb023c02e414b8276051400281c2827701340028691026b001436b8005040a080c3a0804f0e1904c600284a10f7e0d5404841098fce059c0bb86d68183032c16440b38efa0d84048408b811614fc064874c811714fc0598005059214fc239816102b2144a028c73f00921d0a01ec2d505a200f413e4033933600c4084835f026a000c09d88b700661b0c26f88770df207943a184d502b604c4041878503d900ce09d84070006001404588b7091a04d408484df0df201f409b875f0e76107c15480510b0e17fc0a5814f020e00cc1f484ab05ad00260608008817b02f400440bf817e0022079c0f3001103c6078800882d30e540044163844e00220b0c23f0011057e1c9800882b30e5c00440b7816e002205ac0b50011055e28a828882a7145413c41518a2a070203bc52100ed05360f38076828709d403b413f84e601da099c26d00ed04ae2998076824b14a403b41238a5e01da08fc20900ed04662718076822b139403b40ed89ee03b2008c2030021044e11481688207134c45f4101800a072a07fc40b02ad03ee10181d0819f088c06740f9800624b207bc00508cd03d617089b881d70014441407d80fa03aa077c12500d103ae099874081d311a422140e18efa00143bd40dd8cca001433040918d22001434740878eca00143b0404384f6002404880870085024604887aa81b703ac00440d384ae018a027c20d009d01ce106807303420572065c255001103261c28008804b088c01240c781c20022053c0850126181a037c059003901b61118296809301240fb806e809301b403b8049014e07dc04a850a809307dc02480b388ca1fd2024c0051106012416440a187a2112c1ed406d814207dc0028883046a094c121821f0f621df41a9806c814302540ca406d800a01b204ac2150011022e0d981cd0e7d012e0008740808f1b5c00fc01f008e1b0a00fc8b7000a025400180a1003e)) (q (ReplayFast.packedGroup 6 0x1df41ad81190f7d000602680130012001c00d8001015e001403d87e6800300c42038137091a002c1ab800d0002000c29d81b70fea242c22285ff0c12167440080d70b1e0a941f98517099e0fb413284dd021e1a1a000c0010d2100360188407026e1f9c3498003040600e40db814f0e5a242a005c031000a09ec3bf800d0cfe08ec0168041138e00d4013810b02ce003c02f8021113900260038009001608ec01b400b8096022c00a4009800e001401b808b037a13743f04007809a004c01880070016101c24680110012041c0218457036e12a42ff86091002163c04c80fb058a27bc3484009800e002c004803100d6097c44e8166801300c403480f90011004601880050e8e191c008867e80170134048800501c201641b08080800f001c00b8045008d001e0268031000e006c2048145003e1234005845700ae01942ff880100260a9404c802900a2046a005c031094213f400280030086055c0a0800b088a0194037401f800e0d8c048401b8112020c01d81ec800f001400386fc80230044001877c800f00144078031000a001c36386470e8e1df401780e0800f02240028851014900160028019000e211a004c03502cd0006018808b0fc208ec00b803502ce03e402780250036120c0b98151000205d40244005809a0064003816f0032001426e82a90012062400f82190d25007e45b8089004e020c26e80030046007c01881b708ae13c40b283a9011e181a004c007000a002401f803d05d20bac0af807080a30044018404f81120bd405b80b9113900c6018804e8033022400c81ec809f01343488059031a1ec2025c02710d9006600c891880470224011400181d20002022c0450001010e49a8000802b00540004041930a000201fc041000100ee2b38000805b0b8c000402790860002012c8e50001008e45c8000804304a40004019823a0002005c3e90001002615c8000800f107c000c0590032002c02c895b0016000c00380010066002c013805d0042013434882030e1a002c07c800900450086026800b0006008400580f88043008438681fd007600b4011c1670eca1a4400384f109fa00040198067001624f402184d700e61f844e8840b09fe008c31086010bc200940c6402d80421c340fe803b0013059c27e8007000200cc033800b127a01cc3f089d1001217742ff81f9004b010c2058007091a26a425481ab028e0a4c125817e8013002c0038001006601cc3f0837302ce019c0fc882b1002002c49e80070086240c2ab824b025a0a4c03f8009031607b2010c00b01f2059c0f0803b09fa001c0008033004a08344e880210cca1d9434884f10086135c02e840b06aa1efc01685dd0c360f4c4e484ff105e0dd41a2834312860ad415e85d7012e125c2cf85a100f218b405882b302d5009600580f90d22001c000803300ce002c0b3804b004a03dc01f824501a6248201fc1670166012a012c167007e001c00080330016010c0e980b3048a009426185ef03b6157c3ff404b807e1a44003803b09e213f402184d713a20d543df802d0096186c40c404b807601640c4803f0086102c00384fd13a2078412f87650d220004019806709ae00b42ee85ff04ba03b44e4831f0b4206bc15b403f800e00040198067001624f436b8193053900ee00580070002009c019402d8b3a002c034800703e20802013c003127a1f9c02d81ad01a2143a012c245097e130c243819703b500860f4816c803b000401940198016000c029400d815a1df2005c007000200cc006803b0016051400e80190026137c01d401980b2002c012835d00320082012c00d0ee20d7c407401d83d2040200cc0250086080c02a400b8076001c0008033004a010c023800b09a613c400e81e900620f3c1ff8019100220ac04f855710d206141258199019a0394067821702ce0a4406a815b021a06ec09e401d80b200ec00e835d122e00ec0188043004a002c00e835d09a6011c00380010066056c030401d807600343b88051008600942298007001613c4123800d0e8e191c01d804f0061002e0238007000200cc01d800d004a010c00581e909ba01340188077079e0ffc00e802709be02140d8802d012600fc0f587c10e1e085c30a816709f20b1404d81e104be17bc0fd85ab025a0414133401d8076002c0268077003a0d84005800d00961dfa005c007000200cc006803b008e002c26e802706ae023409780a6804f1dfc097808501261762005c03b001a0074013800b00a3137c37e4027804a00ec192803100860094229809d000d002e023803b000e0004019800d0efe1d1c05687710062009c0b3800b019d012e01d800700020144019403b80b200343be87b1009a03f2013c04309ae0094003825f02fe009c021802507fe0f3c0f0800709f6114c481817f018a18ac31781390ad215c4055400d800e000401980250086012c006803b00c601b4023403b80b21ec402686911242012c01280070086017401d820080bb001c000801700650066021802507fe001c24684d308a617742ff861b0031003602c800d004a001c025804300ba01b601d803080bb0034003804b000200cc044804d008e214426e888500ba00c2030c1671046227202ec025000e13c402184d308a612341ff835f0f4e1bec315862f0bbe18742b9801993520604449400d80b20094250804b09fa001c0ab86650eca) (ReplayFast.packedGroup 1 0x4d0006000402c802b00f90006000803280070074000c00109be0062000c04d000222dc00080050d22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h60 h64 h74 h90 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1400,Z2650,Z3827⟩,⟨(R u90 (R u74 Z469 74) 90),Z1617,Z2802,Z3949⟩,⟨Z833,(R u101 Z1933 101),(R Z3180 u64 64),Z4041⟩,⟨Z1087,Z2359,Z3477,Z4113⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z1521 u14 14) u26 26),Z2688,Z3876⟩,⟨Z545,(R u37 (R u1 Z1672 1) 37),Z2859,(R Z3966 u14 14)⟩,⟨(R u90 Z904 90),Z2025,(R Z3261 u125 125),Z4059⟩,⟨(R u71 Z1165 71),Z2380,Z3575,Z4129⟩⟩,⟨⟨Z188,(R u90 Z1543 90),(R u101 Z2742 101),Z3908⟩,⟨Z702,Z1761,Z2910,Z3983⟩,⟨Z945,Z2117,Z3306,(R Z4076 u60 60)⟩,⟨Z1201,Z2465,Z3645,Z4145⟩⟩,⟨⟨(R u71 Z330 71),Z1568,Z2776,Z3931⟩,⟨Z758,(R u37 Z1885 37),(R u123 (R u121 Z3036 121) 123),Z4004⟩,⟨(R Z1022 u92 92),(R u44 Z2238 44),Z3372,Z4095⟩,⟨(R u57 Z1248 57),Z2567,Z3778,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1470,Z2657,Z3832⟩,⟨(R u74 Z479 74),(R Z1629 u64 64),Z2807,Z3953⟩,⟨Z865,(R u101 Z1939 101),(R Z3184 u64 64),Z4045⟩,⟨Z1109,Z2367,Z3509,Z4117⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1530,Z2692,Z3881⟩,⟨(R u44 Z564 44),(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),(R Z3970 u14 14)⟩,⟨(R u90 Z910 90),Z2031,Z3294,Z4063⟩,⟨(R u71 Z1175 71),Z2388,Z3591,Z4133⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1550,Z2758,Z3916⟩,⟨(R u7 Z720 7),Z1817,(R u57 Z2918 57),Z3989⟩,⟨Z991,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3310,Z4080⟩,⟨Z1213,Z2485,Z3666,Z4149⟩⟩,⟨⟨(R u7 Z338 7),Z1581,Z2784,Z3935⟩,⟨(R Z780 u14 14),(R u101 Z1891 101),(R u123 (R u121 Z3040 121) 123),Z4009⟩,⟨Z1032,(R u37 Z2291 37),Z3385,Z4100⟩,⟨(R u57 Z1254 57),(R (R Z2589 u113 113) u122 122),Z3786,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1496 u89 89) u125 125),Z2678,Z3841⟩,⟨(R u90 (R u74 Z485 74) 90),Z1647,Z2815,(R Z3957 u60 60)⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),(R (R Z3209 u122 122) u125 125),Z4049⟩,⟨Z1124,Z2372,Z3519,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1534,Z2698,Z3886⟩,⟨Z611,Z1732,Z2898,(R Z3974 u14 14)⟩,⟨Z921,Z2054,Z3298,Z4068⟩,⟨Z1191,Z2404,Z3614,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z316 7),Z1557,Z2765,Z3923⟩,⟨(R u71 Z739 71),(R Z1865 u108 108),(R (R u57 Z2929 57) u59 59),Z3993⟩,⟨Z996,(R u44 Z2224 44),Z3321,Z4087⟩,⟨Z1222,(R u57 Z2493 57),Z3710,Z4153⟩⟩,⟨⟨(R u71 Z367 71),Z1585,Z2792,Z3940⟩,⟨Z796,(R u101 Z1898 101),(R u57 Z3106 57),Z4013⟩,⟨Z1060,(R (R Z2325 u105 105) u125 125),Z3395,Z4105⟩,⟨Z1346,(R Z2615 u59 59),Z3801,Z1346⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1502,Z2684,Z3868⟩,⟨Z499,Z1656,Z2839,(R Z3961 u14 14)⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),(R (R Z3232 u59 59) u64 64),Z4055⟩,⟨(R u7 Z1146 7),Z2376,Z3534,Z4125⟩⟩,⟨⟨Z161,(R u90 Z1538 90),(R u37 Z2716 37),(R Z3898 u14 14)⟩,⟨Z644,Z1752,Z2904,(R Z3978 u14 14)⟩,⟨Z932,Z2061,Z3302,Z4072⟩,⟨Z1197,Z2432,Z3619,Z4141⟩⟩,⟨⟨(R u71 Z321 71),Z1563,Z2770,Z3927⟩,⟨(R u71 Z746 71),(R Z1870 u108 108),(R u123 (R u121 Z3026 121) 123),Z3997⟩,⟨(R Z1017 u92 92),(R u44 Z2230 44),Z3327,Z4091⟩,⟨Z1228,Z2562,Z3756,Z4157⟩⟩,⟨⟨(R Z410 u10 10),Z1605,Z2796,Z3945⟩,⟨Z803,(R u37 Z1906 37),(R u57 Z3117 57),Z4035⟩,⟨Z1076,Z2346,Z3443,Z4109⟩,⟨(R Z1366 u59 59),(R Z2620 u59 59),Z3822,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1402,Z2651,Z3828⟩,⟨(R u90 (R u74 Z472 74) 90),Z1623,Z2803,Z3950⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),(R Z3181 u64 64),Z4042⟩,⟨Z1094,Z2361,Z3500,Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u90 Z1527 90),Z2689,Z3877⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),Z2869,(R Z3967 u14 14)⟩,⟨(R u90 Z905 90),Z2027,Z3291,Z4060⟩,⟨(R u71 Z1169 71),Z2381,Z3577,Z4130⟩⟩,⟨⟨Z189,(R u90 Z1544 90),(R (R Z2748 u113 113) u125 125),Z3910⟩,⟨(R u7 Z707 7),Z1763,Z2911,Z3984⟩,⟨Z969,(R u44 Z2118 44),Z3307,Z4077⟩,⟨Z1202,Z2476,Z3651,Z4146⟩⟩,⟨⟨(R u71 Z331 71),Z1569,Z2780,Z3932⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3037 121) 123),Z4005⟩,⟨Z1023,(R u44 Z2241 44),Z3373,Z4096⟩,⟨(R u57 Z1250 57),Z2579,Z3780,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1471,Z2660,Z3833⟩,⟨(R u90 (R u74 Z480 74) 90),(R Z1630 u64 64),Z2808,Z3954⟩,⟨Z868,(R u101 Z1940 101),(R (R Z3205 u122 122) u125 125),Z4046⟩,⟨Z1114,Z2368,Z3510,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1531 90),Z2693,Z3882⟩,⟨(R u74 Z583 74),Z1712,Z2882,(R Z3971 u14 14)⟩,⟨Z913,Z2033,Z3295,Z4064⟩,⟨Z1182,Z2392,Z3596,Z4134⟩⟩,⟨⟨(R Z295 u69 69),Z1553,Z2760,Z3919⟩,⟨(R u7 Z723 7),Z1818,(R u57 Z2923 57),Z3990⟩,⟨Z992,Z2170,Z3311,Z4083⟩,⟨Z1217,(R Z2486 u108 108),Z3668,(R Z4150 u60 60)⟩⟩,⟨⟨Z360,Z1582,Z2788,Z3936⟩,⟨Z787,(R u101 Z1892 101),(R u123 (R u121 Z3041 121) 123),Z4010⟩,⟨(R Z1046 u5 5),(R u101 Z2304 101),Z3386,Z4102⟩,⟨(R u90 (R u74 Z1331 74) 90),(R (R Z2591 u113 113) u122 122),Z3787,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1497 u125 125),Z2679,Z3854⟩,⟨(R u90 (R u74 Z486 74) 90),(R Z1653 u92 92),Z2817,Z3958⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),(R Z3210 u122 122),Z4050⟩,⟨Z1126,Z2373,Z3524,Z4122⟩⟩,⟨⟨Z141,Z1535,(R u37 Z2703 37),Z3895⟩,⟨(R (R Z621 u5 5) u14 14),Z1734,Z2899,(R Z3975 u14 14)⟩,⟨Z922,Z2055,Z3299,Z4069⟩,⟨Z1193,Z2409,Z3615,Z4138⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1558,Z2766,Z3924⟩,⟨(R u71 Z740 71),(R Z1866 u108 108),(R u57 Z2951 57),Z3994⟩,⟨Z997,(R u44 Z2225 44),Z3322,Z4088⟩,⟨Z1223,(R u57 Z2497 57),Z3746,Z4154⟩⟩,⟨⟨(R u71 Z368 71),Z1588,Z2793,Z3941⟩,⟨Z798,(R u101 Z1899 101),(R u57 Z3110 57),(R Z4014 u60 60)⟩,⟨Z1064,Z2329,Z3403,Z4106⟩,⟨(R Z1363 u59 59),(R Z2616 u59 59),Z3806,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1504,Z2685,Z3873⟩,⟨Z503,(R Z1657 u92 92),Z2856,(R Z3963 u14 14)⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1999 71) 101),(R (R Z3233 u59 59) u64 64),Z4056⟩,⟨(R u7 Z1149 7),Z2377,Z3545,(R Z4126 u60 60)⟩⟩,⟨⟨Z182,(R u90 Z1539 90),Z2722,Z3900⟩,⟨(R Z647 u69 69),Z1753,Z2906,(R Z3979 u14 14)⟩,⟨Z935,(R u57 Z2067 57),Z3303,Z4073⟩,⟨Z1198,Z2434,Z3620,Z4142⟩⟩,⟨⟨(R u71 Z322 71),Z1564,Z2771,Z3928⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),(R u123 (R u121 Z3027 121) 123),Z4000⟩,⟨(R Z1018 u92 92),(R u44 Z2232 44),Z3328,Z4092⟩,⟨Z1229,Z2563,Z3757,Z4158⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1606,Z2797,Z3946⟩,⟨Z804,(R u37 Z1909 37),(R u57 Z3118 57),Z4037⟩,⟨Z1077,(R Z2351 u14 14),Z3446,Z4110⟩,⟨(R Z1367 u59 59),(R Z2643 u113 113),Z3823,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1411,Z2653,Z3829⟩,⟨(R u90 (R u74 Z476 74) 90),Z1627,Z2804,Z3951⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1936 101),(R Z3182 u64 64),Z4043⟩,⟨Z1098,Z2365,Z3501,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1528,Z2690,Z3879⟩,⟨(R u44 Z553 44),(R u37 (R u1 Z1678 1) 37),Z2875,(R Z3968 u14 14)⟩,⟨(R u90 Z907 90),Z2028,Z3292,Z4061⟩,⟨(R u71 Z1171 71),Z2382,Z3579,Z4131⟩⟩,⟨⟨Z190,(R u90 Z1545 90),Z2753,Z3914⟩,⟨(R u7 Z714 7),Z1773,(R u57 Z2915 57),Z3986⟩,⟨Z970,(R u44 Z2128 44),Z3308,Z4078⟩,⟨Z1205,(R Z2482 u108 108),Z3663,Z4147⟩⟩,⟨⟨(R u71 Z332 71),Z1571,Z2781,(R Z3933 u60 60)⟩,⟨Z775,(R u101 Z1889 101),(R u123 (R u121 Z3038 121) 123),Z4007⟩,⟨Z1025,Z2276,Z3382,(R Z4097 u60 60)⟩,⟨(R u57 Z1251 57),Z2580,Z3783,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1473,Z2663,Z3835⟩,⟨(R u90 (R u74 Z482 74) 90),(R Z1631 u64 64),Z2811,Z3955⟩,⟨Z871,(R u101 Z1941 101),(R (R Z3206 u122 122) u125 125),(R Z4047 u60 60)⟩,⟨Z1117,Z2369,Z3512,Z4119⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1532 90),Z2695,Z3883⟩,⟨(R (R Z597 u92 92) u108 108),Z1726,(R Z2884 u64 64),(R Z3972 u14 14)⟩,⟨Z917,Z2049,Z3296,Z4066⟩,⟨Z1184,Z2394,Z3604,Z4135⟩⟩,⟨⟨(R u7 Z306 7),Z1554,Z2762,Z3920⟩,⟨(R u7 Z725 7),Z1819,(R u57 Z2925 57),Z3991⟩,⟨Z994,Z2188,Z3314,Z4084⟩,⟨Z1219,(R Z2487 u108 108),Z3670,Z4151⟩⟩,⟨⟨(R u71 Z365 71),Z1583,Z2790,Z3938⟩,⟨Z790,(R u101 Z1895 101),(R u123 Z3083 123),Z4011⟩,⟨Z1051,(R u101 Z2311 101),Z3388,Z4103⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2593 u122 122),Z3789,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1498 u89 89) u125 125),Z2681,Z3861⟩,⟨(R u74 Z488 74),(R Z1654 u92 92),Z2824,Z3959⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),Z3211,Z4052⟩,⟨(R u7 Z1132 7),Z2374,Z3528,Z4123⟩⟩,⟨⟨Z155,Z1536,(R u37 Z2706 37),Z3896⟩,⟨Z628,Z1749,Z2900,(R Z3976 u14 14)⟩,⟨Z924,Z2056,Z3300,Z4070⟩,⟨Z1194,Z2411,Z3616,Z4139⟩⟩,⟨⟨(R u71 Z319 71),Z1560,Z2767,Z3925⟩,⟨(R u71 Z742 71),(R Z1868 u108 108),(R u57 Z2952 57),Z3995⟩,⟨Z1002,(R u44 Z2227 44),Z3324,Z4089⟩,⟨Z1225,(R u57 Z2503 57),Z3752,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z370 71),Z1589,Z2794,Z3943⟩,⟨Z800,(R u101 Z1901 101),(R u57 Z3111 57),Z4015⟩,⟨Z1067,Z2335,Z3424,Z4107⟩,⟨(R Z1364 u59 59),(R Z2618 u59 59),Z3816,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1509,Z2686,Z3874⟩,⟨Z515,(R Z1658 u92 92),Z2857,(R Z3964 u14 14)⟩,⟨(R u90 Z899 90),(R u101 (R u71 Z2000 71) 101),(R (R Z3234 u59 59) u64 64),Z4057⟩,⟨(R u71 Z1161 71),Z2378,Z3572,(R Z4127 u60 60)⟩⟩,⟨⟨Z186,Z1541,(R u101 Z2729 101),Z3902⟩,⟨(R u74 Z685 74),Z1758,Z2908,Z3980⟩,⟨Z938,(R u57 Z2070 57),Z3304,Z4074⟩,⟨Z1199,Z2435,Z3635,Z4143⟩⟩,⟨⟨(R u71 Z327 71),Z1565,Z2772,Z3929⟩,⟨(R u71 Z749 71),(R u37 Z1879 37),(R u123 (R u121 Z3028 121) 123),Z4001⟩,⟨(R Z1020 u92 92),(R u44 Z2234 44),Z3335,Z4093⟩,⟨Z1231,Z2564,Z3775,(R Z4159 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1607,Z2799,Z3947⟩,⟨(R u1 Z814 1),(R u37 Z1912 37),Z3158,Z4038⟩,⟨Z1080,Z2356,Z3449,(R Z4111 u60 60)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2647,Z3825,(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1469,Z2654,Z3830⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z1628 u64 64),Z2806,Z3952⟩,⟨Z864,(R u101 Z1937 101),Z3183,Z4044⟩,⟨Z1102,Z2366,Z3508,Z4116⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1529,Z2691,Z3880⟩,⟨(R u44 Z555 44),(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),(R Z3969 u14 14)⟩,⟨(R u90 Z908 90),Z2030,Z3293,(R Z4062 u60 60)⟩,⟨(R u71 Z1172 71),Z2385,Z3589,Z4132⟩⟩,⟨⟨Z247,Z1546,Z2755,Z3915⟩,⟨(R u7 Z716 7),Z1787,(R u57 Z2916 57),Z3987⟩,⟨Z971,(R Z2142 u10 10),Z3309,Z4079⟩,⟨Z1210,(R Z2484 u108 108),Z3665,Z4148⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1572,Z2783,(R Z3934 u60 60)⟩,⟨Z777,(R u101 Z1890 101),(R u123 (R u121 Z3039 121) 123),Z4008⟩,⟨Z1028,(R u37 Z2285 37),Z3384,(R Z4098 u60 60)⟩,⟨(R u57 Z1253 57),(R (R Z2588 u113 113) u122 122),Z3784,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1495 u89 89) u125 125),Z2666,Z3837⟩,⟨(R u90 (R u74 Z483 74) 90),(R Z1632 u64 64),Z2813,Z3956⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),(R (R Z3207 u122 122) u125 125),Z4048⟩,⟨Z1123,Z2371,Z3515,Z4120⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1533 90),Z2696,Z3884⟩,⟨Z599,Z1729,(R Z2885 u64 64),(R Z3973 u14 14)⟩,⟨Z919,Z2051,Z3297,Z4067⟩,⟨Z1187,Z2401,Z3613,Z4136⟩⟩,⟨⟨(R u7 Z315 7),Z1556,Z2764,Z3922⟩,⟨(R u71 Z733 71),Z1863,(R u57 Z2927 57),Z3992⟩,⟨Z995,(R (R Z2218 u105 105) u108 108),Z3319,Z4086⟩,⟨Z1221,(R u57 Z2490 57),Z3691,Z4152⟩⟩,⟨⟨(R u71 Z366 71),Z1584,Z2791,(R Z3939 u14 14)⟩,⟨Z794,(R u101 Z1896 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4012⟩,⟨Z1054,(R u101 Z2317 101),Z3390,Z4104⟩,⟨Z1341,Z2594,Z3792,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,Z2682,Z3866⟩,⟨Z496,(R Z1655 u92 92),Z2829,(R Z3960 u14 14)⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1988 71) 101),Z3225,Z4053⟩,⟨(R u7 Z1145 7),Z2375,Z3531,Z4124⟩⟩,⟨⟨Z158,(R u90 Z1537 90),(R u37 Z2710 37),(R Z3897 u14 14)⟩,⟨Z635,Z1750,Z2901,(R (R Z3977 u14 14) u60 60)⟩,⟨Z926,Z2057,Z3301,Z4071⟩,⟨Z1195,Z2430,Z3617,Z4140⟩⟩,⟨⟨(R u71 Z320 71),Z1562,Z2768,Z3926⟩,⟨(R u71 Z745 71),(R Z1869 u108 108),(R u57 Z2954 57),(R Z3996 u60 60)⟩,⟨Z1009,(R u44 Z2228 44),Z3325,Z4090⟩,⟨Z1226,Z2541,Z3754,Z4156⟩⟩,⟨⟨(R u1 Z398 1),Z1604,Z2795,Z3944⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4034⟩,⟨(R Z1072 u69 69),Z2341,Z3427,Z4108⟩,⟨(R Z1365 u59 59),(R Z2619 u59 59),Z3820,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1515,Z2687,Z3875⟩,⟨Z541,(R u37 (R u1 Z1666 1) 37),Z2858,(R Z3965 u14 14)⟩,⟨(R u90 Z901 90),Z2011,(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨(R u71 Z1163 71),Z2379,Z3574,Z4128⟩⟩,⟨⟨Z187,Z1542,(R u101 Z2736 101),Z3906⟩,⟨(R u74 Z691 74),Z1760,Z2909,Z3982⟩,⟨Z943,(R u57 Z2074 57),Z3305,Z4075⟩,⟨Z1200,(R u44 Z2442 44),Z3644,(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),Z1566,Z2773,Z3930⟩,⟨(R u71 Z751 71),(R u37 Z1880 37),(R u123 (R u121 Z3029 121) 123),Z4002⟩,⟨(R Z1021 u92 92),(R u44 Z2236 44),Z3339,Z4094⟩,⟨Z1232,Z2565,Z3776,Z4160⟩⟩,⟨⟨(R u65 Z424 65),Z1611,Z2800,Z3948⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),(R Z3179 u64 64),Z4040⟩,⟨Z1083,Z2358,Z3469,Z4112⟩,⟨Z1399,Z2648,Z3826,Z1399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
