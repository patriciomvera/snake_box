import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2182644 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390292621) (lf 15101272217) (lf 3342687)) (node (lf 1302673) (lf 93696104730989123407855638) (lf 130857454854310) (lf 16107233392)) (node (lf 84628054252200188107210760) (lf 106115691323553) (lf 62129856946225) (lf 102266795671606)) (node (lf 123705863905425) (lf 1712335) (lf 3260687) (lf 1015892))) (node (node (lf 4630814725) (lf 7449468967) (lf 123709890863261) (lf 3539303)) (node (lf 11879587985) (lf 4362543129) (lf 16175145191) (lf 117657945423896)) (node (lf 981871590655615122) (lf 5704818693) (lf 1085497268139327664) (lf 12482936890)) (node (lf 2751766533) (lf 132506252353737) (lf 3457321) (lf 2080892))) (node (node (lf 1237127) (lf 62126769446953) (lf 1843297) (lf 3219847)) (node (lf 5704458261) (lf 532509) (lf 130857723322538) (lf 123155772080156)) (node (lf 6375596055) (lf 99135754527523827993837576) (lf 1900760) (lf 131954281152576)) (node (lf 127004935774371) (lf 1761367) (lf 3375425) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 876643) (lf 11543830572)) (node (lf 47832447049751) (lf 106115691372703) (lf 62129856897071) (lf 131952670539816)) (node (lf 53328528744465) (lf 1925339) (lf 70926084087873) (lf 126457259802696)) (node (lf 92919941079177) (lf 53332287348821) (lf 3342667) (lf 92919941079177)))) (node (node (node (lf 1597573) (lf 130304007577765) (lf 14832853147) (lf 3514795)) (node (lf 1433759) (lf 12752183462) (lf 130857387475110) (lf 2080903)) (node (lf 119307817394327) (lf 106115624206496) (lf 62129722499121) (lf 12214501430)) (node (lf 1335331) (lf 1712209) (lf 3277079) (lf 131955757547606))) (node (node (lf 10000375941) (lf 16040468655) (lf 53332690034775) (lf 3309935)) (node (lf 1543675923) (lf 104466155389082) (lf 15638257833) (lf 10201563160)) (node (lf 121506840682651) (lf 1630279) (lf 974899) (lf 131953878499386)) (node (lf 95119098552453) (lf 8265082710607389065360) (lf 3391797) (lf 95119098552453))) (node (node (lf 22541666164741) (lf 132503030849709) (lf 106389051217826615441096736) (lf 3441021)) (node (lf 86321931657349) (lf 1024029) (lf 8389533805) (lf 17046929436)) (node (lf 14966595743) (lf 128107132035271) (lf 8389615725) (lf 688195)) (node (lf 127005875298467) (lf 103367511405016791359471638) (lf 3522881) (lf 127005875298467))) (node (node (lf 110511187435657) (lf 483379) (lf 1603340847951921220) (lf 12885426183)) (node (lf 100615985504407) (lf 105015911309487) (lf 140203907735783) (lf 102266124582956)) (node (lf 88521357631641) (lf 14027432133) (lf 3326211) (lf 688207)) (node (lf 1044928033423917192) (lf 53332287348761) (lf 3424597) (lf 1044928033423917192)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 53332555817045) (lf 3424613)) (node (lf 3288473609) (lf 104465886920854) (lf 7047274537) (lf 100065759117336)) (node (lf 972861642219094152) (lf 581699) (lf 111225898279995991998988336) (lf 131953610063926)) (node (lf 11208532131) (lf 62128917192721) (lf 3490073) (lf 131956428636256))) (node (node (lf 13221798021) (lf 12819226791) (lf 140202833862875) (lf 3441009)) (node (lf 10403111059) (lf 12550750362) (lf 15638012073) (lf 100066027552796)) (node (lf 990879889489084564) (lf 98531217821735768159698950) (lf 811091) (lf 13087801408)) (node (lf 30239321546787) (lf 5704933395) (lf 3522869) (lf 30239321546787))) (node (node (lf 40133852274697) (lf 106114751766697) (lf 123710025179297) (lf 3383707)) (node (lf 85772108734596) (lf 34638576148527) (lf 8389500973) (lf 105564391079976)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 17114710238) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 119311441649815) (lf 3342663) (lf 8486322024707295297670))) (node (node (lf 86321394720901) (lf 3691405331) (lf 1892455) (lf 13422878792)) (node (lf 118209782145171) (lf 140200551866527) (lf 140203773452463) (lf 11543371820)) (node (lf 123708011454623) (lf 15906480325) (lf 3514795) (lf 16107823216)) (node (lf 10994736881380318609451) (lf 48933972287513) (lf 3359063) (lf 10994736881380318609451)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 68725987057749) (lf 3359079)) (node (lf 10805715085) (lf 35737953558569) (lf 7584161865) (lf 13087473688)) (node (lf 102815008792731) (lf 1630403) (lf 132507192074417) (lf 13087752250)) (node (lf 2751766563) (lf 114912724066449) (lf 3309863) (lf 15436054630))) (node (node (lf 188423) (lf 1450033) (lf 140202699579551) (lf 3391859)) (node (lf 5704425491) (lf 483357) (lf 109412288176133265261609002) (lf 109961632350236)) (node (lf 2214846487) (lf 8486466157489704943750) (lf 7986798679) (lf 12885590080)) (node (lf 56628540137507) (lf 12544200349672429731908) (lf 3506487) (lf 56628540137507))) (node (node (lf 79791760605864921497911300) (lf 132504104607917) (lf 1013431976714698912) (lf 10470088732)) (node (lf 30238650343447) (lf 106115691405487) (lf 131957302051020) (lf 11274977320)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 140203706269886) (lf 2080963)) (node (lf 89464347790445215167578120) (lf 122060287959190) (lf 3457353) (lf 89464347790445215167578120))) (node (node (lf 95118293049477) (lf 1387139474911428628) (lf 131407277777095) (lf 15033171975)) (node (lf 7896026205551422750854) (lf 1581121) (lf 9372026984762097385646) (lf 126455380754476)) (node (lf 106113677893777) (lf 663631) (lf 3227913) (lf 14362001492)) (node (lf 1053937981860438178) (lf 14564384969) (lf 3539287) (lf 1053937981860438178))))) (node (node (node (node (lf 1106053) (lf 130304007577771) (lf 14564270233) (lf 3408225)) (node (lf 1433745) (lf 93696104703966975552176150) (lf 1071984270166769830) (lf 1015815)) (node (lf 84628054252200188107194376) (lf 106115624206496) (lf 62129856913489) (lf 105565330604086)) (node (lf 123708011454617) (lf 1695943) (lf 3293455) (lf 2080852))) (node (node (lf 10000343173) (lf 7449600047) (lf 123160135155916) (lf 3359083)) (node (lf 14027071633) (lf 3825541145) (lf 132506789404873) (lf 123155503644696)) (node (lf 1286173) (lf 112713432342661) (lf 1007735) (lf 117660227125306)) (node (lf 368677) (lf 123709085524113) (lf 3522857) (lf 368677))) (node (node (lf 1368199) (lf 62125695639569) (lf 53332690051153) (lf 3375485)) (node (lf 5704491029) (lf 1024065) (lf 1941613) (lf 126454307012636)) (node (lf 10805829787) (lf 99135754527527676485877768) (lf 8389615723) (lf 12885917760)) (node (lf 100617059377319) (lf 52232641372183) (lf 3408193) (lf 100617059377319))) (node (node (lf 110511187370117) (lf 132504104607889) (lf 811043) (lf 12214919222)) (node (lf 84023517438318590189256710) (lf 140200686117047) (lf 13503521126143666798638) (lf 11275305000)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 3195139) (lf 131954818023496)) (node (lf 128104984289447) (lf 48934106603593) (lf 3244369) (lf 128104984289447)))) (node (node (node (lf 1204359) (lf 130303739076749) (lf 14967070875) (lf 3539297)) (node (lf 927837191354318982) (lf 12752183446) (lf 1908841) (lf 85772107743256)) (node (lf 119307817394313) (lf 106115624206496) (lf 70926083956785) (lf 117659958689846)) (node (lf 2617548835) (lf 62128917192781) (lf 3375385) (lf 14362312790))) (node (node (lf 11074117765) (lf 11745452199) (lf 53332690001951) (lf 3342703)) (node (lf 82814444134824463330082835) (lf 12752216234) (lf 16175145161) (lf 17046896664)) (node (lf 86322065875085) (lf 56630687899719) (lf 1007715) (lf 12483264570)) (node (lf 92370051022980) (lf 8855446076609906966672) (lf 3424565) (lf 92370051022980))) (node (node (lf 40133852209157) (lf 106114751783081) (lf 106390194929471084095537184) (lf 3473789)) (node (lf 85772108734610) (lf 1564735) (lf 7584194637) (lf 94569274638376)) (node (lf 10671579287) (lf 119310502125705) (lf 8658067549) (lf 1597524)) (node (lf 127005875364007) (lf 103367511432038939215052822) (lf 3547567) (lf 127005875364007))) (node (node (lf 110512261177481) (lf 417827) (lf 1603340847951921188) (lf 12886007872)) (node (lf 118208171548823) (lf 105015911309471) (lf 132507192058031) (lf 105564659515436)) (node (lf 106113677910173) (lf 14832771277) (lf 3350935) (lf 1695828)) (node (lf 1044931881915957384) (lf 48934106505241) (lf 3473749) (lf 1044931881915957384)))) (node (node (node (lf 1597603) (lf 1062944631225090188) (lf 68725987057755) (lf 3457381)) (node (lf 5435957257) (lf 4362543159) (lf 62129454243913) (lf 102264782405656)) (node (lf 972865490711134344) (lf 680003) (lf 111225898279995991730552880) (lf 12214829110)) (node (lf 11476983971) (lf 101553310987325458780586000) (lf 3522841) (lf 15033401440))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 140202833862871) (lf 3457393)) (node (lf 1220629) (lf 532539) (lf 1080992019110232232) (lf 102265050841116)) (node (lf 990879889489084556) (lf 127008023060679) (lf 811059) (lf 109964048269376)) (node (lf 56627600613411) (lf 5839151123) (lf 3359031) (lf 56627600613411))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 123709622460577) (lf 10200743943)) (node (lf 1237015) (lf 34638576148511) (lf 110016824881924623630434348) (lf 11274838056)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 17114710206) (lf 1015875)) (node (lf 1384489) (lf 122609976533143) (lf 3375433) (lf 1384489))) (node (node (lf 95117487743109) (lf 466981) (lf 108203214782563847118798918) (lf 1105999)) (node (lf 118209782210711) (lf 140200551833775) (lf 9372026984762366017742) (lf 11543412780)) (node (lf 88521223381137) (lf 15906611405) (lf 3547567) (lf 1015887)) (node (lf 102816082665643) (lf 53332287234073) (lf 3408215) (lf 102816082665643)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 53332555767837) (lf 3408231)) (node (lf 10805715081) (lf 35737953558553) (lf 7584161833) (lf 109961363914776)) (node (lf 102814874558611) (lf 1613893) (lf 1085498367919587536) (lf 109963645616186)) (node (lf 303139) (lf 132506252353741) (lf 3375401) (lf 17047535718))) (node (node (lf 319495) (lf 62125695688745) (lf 8265145767599913156766) (lf 3252619)) (node (lf 1946361877) (lf 1024059) (lf 16040960235) (lf 10469629980)) (node (lf 4228128799) (lf 1646665) (lf 7986798647) (lf 117660629778496)) (node (lf 56628540203047) (lf 12544200349672429731860) (lf 3522871) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 1013431976446263456) (lf 11274616839)) (node (lf 47830836387863) (lf 106115691405471) (lf 130307833036972) (lf 117659019165736)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 70926889525345) (lf 13422461000)) (node (lf 89464347826474012186542088) (lf 118761685827734) (lf 3490121) (lf 89464347826474012186542088))) (node (node (lf 112711552966797) (lf 1499191) (lf 131407277777063) (lf 15033491552)) (node (lf 1253401) (lf 4362592289) (lf 9372022478413690945710) (lf 131952938975276)) (node (lf 123705863938193) (lf 647239) (lf 3162383) (lf 15033172052)) (node (lf 1417261) (lf 119311441666201) (lf 3211615) (lf 1417261))))) (node (node (node (node (lf 1204357) (lf 95119232770189) (lf 1008925627905540248) (lf 3440993)) (node (lf 1302663) (lf 105015642742935) (lf 127558852591782) (lf 1106044)) (node (lf 119307280507029) (lf 12953567408) (lf 62129856716849) (lf 109963377180726)) (node (lf 123708011454609) (lf 1827023) (lf 3326223) (lf 123159664394326))) (node (node (lf 11074084997) (lf 11879702695) (lf 121510666272924) (lf 3195245)) (node (lf 14027202705) (lf 35737953443865) (lf 132506789404841) (lf 126454038577176)) (node (lf 88521223397525) (lf 109964384813188) (lf 974947) (lf 123157785346106)) (node (lf 303109) (lf 132505178546321) (lf 3195179) (lf 303109))) (node (node (lf 1630343) (lf 97318524526761) (lf 53332690051105) (lf 3391869)) (node (lf 5704425477) (lf 368669) (lf 7584194667) (lf 131951865233436)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 8389615707) (lf 17047224384)) (node (lf 127005338443943) (lf 103367511432038939215151174) (lf 3440961) (lf 127005338443943))) (node (node (lf 110512261111941) (lf 8855301943827497287824) (lf 7046996005) (lf 12482723847)) (node (lf 100615582834835) (lf 140200686117039) (lf 13503516619794991923246) (lf 17047027752)) (node (lf 53330676293649) (lf 1679437) (lf 3227907) (lf 13422788680)) (node (lf 792726454291169416) (lf 48934106603545) (lf 3375445) (lf 792726454291169416)))) (node (node (node (lf 1335431) (lf 792728653582860428) (lf 122060556427418) (lf 3375461)) (node (lf 1187857) (lf 12282282134) (lf 7584161895) (lf 92369177608216)) (node (lf 720660063086346376) (lf 12953452704) (lf 111225898279995991999184976) (lf 123157516910646)) (node (lf 2886000675) (lf 62128917192777) (lf 3408153) (lf 17047404630))) (node (node (lf 11074183301) (lf 12819226795) (lf 12913148743045081579550) (lf 3375473)) (node (lf 10134659219) (lf 12752216218) (lf 16175145129) (lf 92369446043676)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 1007699) (lf 17047175226)) (node (lf 94569074278532) (lf 5839167571) (lf 3473717) (lf 94569074278532))) (node (node (lf 40134925950981) (lf 132503030849705) (lf 106390194929471083827036192) (lf 3506557)) (node (lf 83572884127876) (lf 35738356211759) (lf 7584194605) (lf 100066832859176)) (node (lf 12819095707) (lf 128106595147913) (lf 14020102025499227553884) (lf 14362894422)) (node (lf 6715398561535624495238) (lf 122610110881991) (lf 3211591) (lf 6715398561535624495238))) (node (node (lf 110512261243017) (lf 417811) (lf 1603338648525766692) (lf 1105987)) (node (lf 118209782161559) (lf 140200551866551) (lf 140203907735727) (lf 13087637548)) (node (lf 123705863954589) (lf 15906513101) (lf 3449251) (lf 15033172047)) (node (lf 1044931881915941000) (lf 53332287332425) (lf 3490133) (lf 1044931881915941000)))) (node (node (node (lf 873787397950718084) (lf 1062946280693858444) (lf 68725718605909) (lf 3506533)) (node (lf 3288604689) (lf 3825655849) (lf 62129454243881) (lf 105563317338136)) (node (lf 972865490711117960) (lf 811075) (lf 111225898279994892218925104) (lf 17047142454)) (node (lf 93469629776035) (lf 123709085556937) (lf 3178785) (lf 17047486560))) (node (node (lf 1105927) (lf 16040583343) (lf 140202833862815) (lf 3482023)) (node (lf 1677893651) (lf 4362559533) (lf 7449976939) (lf 105563585773596)) (node (lf 990878240020267148) (lf 7896134315035445444742) (lf 679987) (lf 12885549120)) (node (lf 30239724216359) (lf 46734814781461) (lf 3408183) (lf 30239724216359))) (node (node (lf 40134926082057) (lf 132503030833321) (lf 1013431976714764496) (lf 10201653272)) (node (lf 30238247673875) (lf 11732417495893935505438) (lf 132507057873069) (lf 13087604776)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 17114579134) (lf 1597564)) (node (lf 22542605918217) (lf 122060287959238) (lf 3408201) (lf 22542605918217))) (node (node (lf 95118293082253) (lf 466965) (lf 108203214782563847118798886) (lf 1106004)) (node (lf 6715326495144419672198) (lf 140200551833759) (lf 8855513644349823500462) (lf 117659287601196)) (node (lf 106113677893785) (lf 14832738445) (lf 3178761) (lf 1695868)) (node (lf 102815948431523) (lf 15101272279) (lf 3473751) (lf 102815948431523)))) (node (node (node (lf 4630585349) (lf 4228243499) (lf 68725718556701) (lf 3457383)) (node (lf 11879456905) (lf 31339772715033) (lf 7047028777) (lf 13892780056)) (node (lf 120409073885339) (lf 5704851525) (lf 1085498367919587504) (lf 12482895930)) (node (lf 3020234789) (lf 123709085556881) (lf 3408169) (lf 16107143280))) (node (node (lf 581639) (lf 62126769446959) (lf 9371954918371161129118) (lf 3449251)) (node (lf 46731190542357) (lf 8389091357) (lf 15906726059) (lf 10469670940)) (node (lf 6375612447) (lf 40136939708425) (lf 7986667575) (lf 123158187999296)) (node (lf 88859811084653856798556166) (lf 12544182333624451366932) (lf 3277119) (lf 88859811084653856798556166))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 1013430876934635680) (lf 11275395112)) (node (lf 47832447000599) (lf 140200686117051) (lf 1957999) (lf 123156577386536)) (node (lf 18143888220177) (lf 1794253) (lf 70926889525313) (lf 117661166649416)) (node (lf 89464347826477860678582280) (lf 122060220711062) (lf 3195211) (lf 89464347826477860678582280))) (node (node (lf 9961593105864873607174) (lf 65425170161703) (lf 128108608413863) (lf 15436144742)) (node (lf 84628054252200188107210772) (lf 8657575999) (lf 1974385) (lf 11543740460)) (node (lf 123708011454621) (lf 778319) (lf 3211535) (lf 15435874388)) (node (lf 7315267629) (lf 14564384921) (lf 3277151) (lf 7315267629))))) (node (node (node (node (lf 1335429) (lf 130303739125925) (lf 14967087323) (lf 3490145)) (node (lf 1433735) (lf 104465886920854) (lf 1071984270166769830) (lf 2080775)) (node (lf 88520954929289) (lf 12953567392) (lf 70926084186193) (lf 13893025846)) (node (lf 8264866511433774596240) (lf 1958095) (lf 3358995) (lf 126458199326806))) (node (node (lf 13221568645) (lf 12819243183) (lf 1826911) (lf 3285391)) (node (lf 7674638256168252833928) (lf 105015911211163) (lf 15638257865) (lf 131951596797976)) (node (lf 88521223397517) (lf 112163408068740) (lf 974931) (lf 126456320278586)) (node (lf 95119098552483) (lf 132506252353681) (lf 3375413) (lf 95119098552483))) (node (node (lf 1122313) (lf 106114751783085) (lf 106390194929471084095537232) (lf 3416479)) (node (lf 86321931657363) (lf 1024045) (lf 8389501035) (lf 10469998620)) (node (lf 12819112095) (lf 119311039013063) (lf 8389615675) (lf 13423370312)) (node (lf 127005875314855) (lf 103367511432038939215151126) (lf 3506497) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 450611) (lf 7315431461) (lf 12483354682)) (node (lf 118207768879251) (lf 140200686117023) (lf 140203907735787) (lf 100067101294636)) (node (lf 87046201075363972919820304) (lf 7315497029) (lf 3252619) (lf 17047289928)) (node (lf 1044931881915957412) (lf 53332287348809) (lf 3391829) (lf 1044931881915957412)))) (node (node (node (lf 1335443) (lf 8707655931444491223180) (lf 1810525) (lf 3391845)) (node (lf 2214731785) (lf 104465886920854) (lf 7047274569) (lf 94568200896536)) (node (lf 7969714099905612644488) (lf 565315) (lf 111225898279995991999184944) (lf 126456051843126)) (node (lf 87650737709102135901454371) (lf 62127843385361) (lf 3424537) (lf 126458870415456))) (node (node (lf 13221666949) (lf 16040452267) (lf 123710025195735) (lf 3408241)) (node (lf 10403094675) (lf 104466155389082) (lf 132506789159081) (lf 94568469331996)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 1007667) (lf 12885450816)) (node (lf 1368103) (lf 6107603027) (lf 3506485) (lf 1368103))) (node (node (lf 22541666230281) (lf 132504104607919) (lf 106390194929469984315408416) (lf 3539325)) (node (lf 85771907383428) (lf 35738356211743) (lf 8389501005) (lf 102265856147496)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 140203773386943) (lf 15033983072)) (node (lf 8486285992611741450374) (lf 122610110881943) (lf 3227975) (lf 8486285992611741450374))) (node (node (lf 6198790635083801870468) (lf 3959873587) (lf 1603340847951675428) (lf 13422362631)) (node (lf 100615985488019) (lf 140200551866543) (lf 140203773485287) (lf 109962706092076)) (node (lf 106113677910169) (lf 14832738501) (lf 3482023) (lf 16107044943)) (node (lf 1400875) (lf 53332287332377) (lf 3539285) (lf 1400875)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 53332555767885) (lf 3539301)) (node (lf 9731940489) (lf 3825655833) (lf 57731273269289) (lf 10201096216)) (node (lf 1269787) (lf 1614019) (lf 132507192107241) (lf 105565599039546)) (node (lf 1351717) (lf 132505178579145) (lf 3359011) (lf 131956831289446))) (node (node (lf 73735) (lf 8781505959783715651750) (lf 140202699612375) (lf 3359091)) (node (lf 46730922074131) (lf 483373) (lf 7449960547) (lf 13087506460)) (node (lf 990879889489035404) (lf 8486430125394151096454) (lf 13651140118577370775602) (lf 13893107776)) (node (lf 56628540153895) (lf 48933972254741) (lf 3473719) (lf 56628540153895))) (node (node (lf 79791760533807327459983364) (lf 106114751766673) (lf 1013431976714764448) (lf 10469212167)) (node (lf 47830433718291) (lf 106115691405495) (lf 132507057627309) (lf 109962437656616)) (node (lf 1318945) (lf 8560262142083443769480) (lf 140203706269886) (lf 2080835)) (node (lf 89464347826477860678582308) (lf 999917878962077846) (lf 3424585) (lf 89464347826477860678582308))) (node (node (lf 112711552868493) (lf 303125) (lf 108203214755541699262988326) (lf 14362402902)) (node (lf 7895918115861830975622) (lf 9371810785588483047582) (lf 9372026984762365821102) (lf 123156845821996)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 3211529) (lf 2080975)) (node (lf 129205167038635) (lf 123709622509721) (lf 3490135) (lf 129205167038635)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 123709890977949) (lf 3506535)) (node (lf 14026940553) (lf 4362543145) (lf 62129453998121) (lf 10201235480)) (node (lf 120409073868947) (lf 5704884293) (lf 1085498367650955440) (lf 13893058618)) (node (lf 335909) (lf 132505178579089) (lf 3424553) (lf 17047617648))) (node (node (lf 1122439) (lf 62125695672361) (lf 9371950412022486253726) (lf 3187075)) (node (lf 1677893637) (lf 532525) (lf 16040943787) (lf 117658213859356)) (node (lf 4228112407) (lf 99135754527527676485877828) (lf 1908953) (lf 126456722931776)) (node (lf 100616656707747) (lf 12544200349672429617172) (lf 3350935) (lf 100616656707747))) (node (node (lf 110510650499205) (lf 132504104607913) (lf 843875) (lf 11543085063)) (node (lf 47832446984211) (lf 106115691372719) (lf 62129856929895) (lf 126455112319016)) (node (lf 53328528777241) (lf 1925325) (lf 70926889394241) (lf 123158724870216)) (node (lf 89464347826477860678565896) (lf 1777753) (lf 3244363) (lf 89464347826477860678565896))) (node (node (lf 1187975) (lf 93696104730989123407855654) (lf 130857454854342) (lf 16107044871)) (node (lf 84628054252196339615170568) (lf 96718788228421268019740704) (lf 62129856946257) (lf 17047060524)) (node (lf 106113677861009) (lf 909391) (lf 3244303) (lf 16107044948)) (node (lf 97318390292645) (lf 15101272265) (lf 3318163) (lf 97318390292645))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13860dd84e108e9 0x14f406e83e90791 0x1c8418e83b88f47 0x5b404547a58e36) (w 0xa9c108416d82f6 0x16a632385a88f4f 0x1ea61d382610a3d 0x7422b6c56d0b55)) (q (w 0x16ae0f581ed0322 0x177a212c3610849 0x41ad85650c76 0x1eb632385e68f57) (w 0x184a2e4c5730b91 0x1ec62d687af8c6a 0x159c2b247b388d6 0x19042be45678002))) (q (q (w 0x1ed6000807d0ac6 0x18623dbc6510b65 0x1eee30687b98ca2 0x29a3dec6470c89) (w 0x100422d47bf808e 0x15c42f647c18302 0x1f0e1d685368ae3 0x16aa3e2c26704fd)) (q (w 0xaec38d45ab80ce 0x1554161873305ba 0x16ac04547c78eca 0x22a2d5c2e704be) (w 0x22a3e4c171030a 0x15ac2c247cb82f2 0x16162e8856b80fa 0xab23e6c0750429)))) (q (q (q (w 0x18fc2ba47cf8232 0x15d603e80590af6 0x1f4612f816f0615 0x16aa3e9c6370a6d) (w 0x12443b045ab85c6 0x1f5e0cb81ec8fab 0x1cca3ecc5710b5d 0xb8c2aa47db8586)) (q (w 0x1f7e323858c8fbb 0x12122d8c5730b61 0x2c407a47e1838e 0x15cc2dd47e38296) (w 0x1f9632386028b77 0x3da303c6090c0d 0x1f9e144828d02a2 0x17723f4c1530aa9))) (q (q (w 0x1f41ad857d0c82 0x16cc328858a8fd7 0x1edc2cd47ed81fa 0x34c3f682828fdf) (w 0x1fce21985508fe3 0x1c6638c86670029 0x22a3fac63d0c21 0x523b5c6750ed6)) (q (w 0x9440f2474b8e96 0x169632085a48fef 0x1fe6375825f0df5 0x1fe412882550e81) (w 0x1f963f285e68ff3 0xef23fdc3330909 0xda419347fd875a 0xab21b4c35706aa))))) (q (q (q (q (w 0x191c30747ff85ba 0x200e125808a9003 0xa1a402c56f0b59 0x51c045480785be) (w 0x70c4034809844e 0x184c31a85ea900f 0x203616d808a9017 0x203e18b831906a9)) (q (w 0x44a408c2e30aa5 0x192a409c1830802 0x1eec23b48158c6a 0x206619983da902f) (w 0x7b240dc2f50515 0x8b4045481d84aa 0x20862018540903f 0x1bf2411c2cb0559))) (q (q (w 0x209e15f88258586 0xef2414c2c30d51 0x70c045482b8fb2 0x20be16b828a905b) (w 0x20c62ad8419089d 0x20ce0f5819103d9 0x20d617282e70115 0x208241bc1750219)) (q (w 0xbb414548398962 0x20f6122808a9077 0xab41588147103d 0x203616c880c828f) (w 0x207e08c82eb0559 0x155241fc1f50561 0xbc404548418866 0xba4155484385de)))) (q (q (q (w 0x211e2ee835a908b 0x22a422c1f31089 0x17a2424c845103e 0x2136324884b8c7a) (w 0x213e119822903d5 0x21460ba81770e79 0x24e1a08093067d 0x11a2429c3ad078d)) (q (w 0xaaa25bc4b5096e 0x12ec27b8235045e 0x215e22f846a90ab 0x216605082290115) (w 0x22a42dc3a50115 0x22a42ec263049e 0x3a4045424d849a 0x524050808a90bf))) (q (q (w 0x160431385bc90c3 0x5fc12e830a8b7b 0x219616b82ac90c7 0x2172433c6510be1) (w 0x76a434c30b086a 0x75a435c1b7092e 0x1f2a436c491036e 0x1f2e182830d05ce)) (q (w 0x21be29d81b704fd 0xd0a438c0ed0519 0x11aa1a1c49f071a 0x18242c848738a56) (w 0x6d4168827e8b23 0x21de03d821490eb 0xdda43cc1bf0511 0x148243dc3230052)))))) (q (q (q (q (q (w 0x41c0f2487d895e 0x21fe11c8302820f 0x9e2440c0c10779 0x1540814883832e) (w 0xc741df488582be 0x222618e87fc910f 0xef2443c3ed110d 0x221a445c46d0a62)) (q (w 0x3f2446c0c30836 0x77a447c3ef02c6 0x12642374891808e 0x111407e4893863a) (w 0x225607683da888b 0x1f0c2f286510c6d 0x117c1d68539077a 0x1f0e22f84688c6f))) (q (q (w 0x179a44bc8010b39 0x177c1ad47df8fbe 0x6bc19484849133 0x22761c6844e9137) (w 0x167a442c0bd1109 0x71c144459f8c7a 0x15be2b785a0913f 0x1d12450c57d00f9)) (q (w 0x15cc2c948a38542 0x163e31e858e8ae7 0x15342c9c8150c25 0x20562c984688c27) (w 0x229612b82470115 0xaa2453c32b08ed 0x22a616d82a98232 0x22ae06e853d0501)))) (q (q (q (w 0x16820eec1af03b9 0x14d41dd45a1900a 0xc743e1480584f2 0x22b60d7828c8f87) (w 0x67c457c26704f1 0x36406a87b49163 0x22d629683ba9167 0x12ac45bc3ff0a81)) (q (w 0x22ee20c83ba9173 0xd5226fc4df0f55 0x22f620184b100da 0xef445fc80b08d1) (w 0x23061d683e3063a 0xf72461c605089d 0xa0a462c3d90696 0xfe440c48c784ce))) (q (q (w 0x21b444b846a9193 0x77a465c45f0922 0xd6a466c19f0936 0xb0c3a245e18bc2) (w 0x23462568540919f 0xc12469c7b90b35 0x14f438a48d584a2 0x14ec38a48d78f1a)) (q (w 0x219c2e948d98f36 0x11fa46dc33f078a 0xbc43e748dd89d2 0x1b4412282530116) (w 0x1bac23487450936 0xb24163852b0d6a 0x185415d854d0e2e 0xee42f686090c9a))))) (q (q (q (q (w 0x1cdc1d683e10832 0x1ce4264855b0cd6 0x153413b887291bf 0x179c30786451176) (w 0x1b41ac460f8832 0x15e2439c4030962 0x15c2ef88e18c76 0x15142a188cd06b6)) (q (w 0x238e264854d04ea 0xd640d7804703b1 0x117c39f84a70902 0x192431e861108d6) (w 0x21cc368819f11c6 0x19a406086950806 0x1ccc26487350e5e 0x1c0c06a80fe83b3))) (q (q (w 0x212434a800100b2 0x94c43985650af2 0x9cc2ef86d10c76 0x11ac1ad819b033e) (w 0x15142a186b50dd6 0x1c5c16482c70a56 0x193430a82bb0a9a 0x76445d85ed0c12)) (q (w 0x143c1c4839109ba 0x16342ce862f0a2a 0x1cbc334860f0c8e 0x156c33587370e6a) (w 0x1ccc20c84c90472 0xa5c424870280b3 0x1ad4375827904a6 0x1c5c16482c70a5e)))) (q (q (q (w 0x19342d782bb0a9a 0x30445d85ed0c12 0x238e20c866b0e6e 0x44c472c0d30791) (w 0x113c2a681570a46 0x18242f886030c9a 0x179c2f686510c8e 0x89424048e78bca)) (q (w 0x1ad40b4808b10b2 0x22ec05980c3022a 0xe24052832911ce 0x100c43988bd00da) (w 0x1cfc36888e30d2a 0x122c246849b08ca 0x106418f873300b2 0xc8418e83ad07c2))) (q (q (w 0x13242ad866b0e6e 0x1d0439c88df0636 0x15443a240598e7a 0x143426e88bd884e) (w 0x191c301862f088e 0xeb4264855b0c1e 0xd2c24248df8832 0x1c0c471c1c703d6)) (q (w 0x15044108695052e 0xbb4455870291cf 0x14bc3a285550596 0xaec2a684270e2e) (w 0x16cc301864d088e 0x17b432886470c12 0x30445d85e50bce 0x1b4447388390d2a))))))) (q (q (q (q (q (q (w 0x126424d873f0e66 0x156c46f848b091a 0x16420c83ad0992 0x16639c873d0e82) (w 0x76246fc3e10e71 0x22ec1dc80c50636 0x183c323859d0832 0x7662ad87390992)) (q (w 0xbb434a80dd0e05 0xc6c2a986d110e6 0x11ac2348745033e 0x1c5c291852b10a6) (w 0x193430a82bb0a9a 0x17cc0ec85ed0c12 0x141445e860f0c8e 0x156c46f84dd0a06))) (q (q (w 0xe441c583890992 0x10641d6838d0e66 0x10ac03e41d98e72 0x1904194857d078a) (w 0x42538563069e 0x149422f84630e7e 0x67c287846b0476 0x100c41c86d10936)) (q (w 0x2e4062831b0d2a 0x184445d83b90182 0x18f42f8862f0bd2 0x191432486510c8e) (w 0x1cd439786690c86 0x10641d684c90ab6 0xcbc21583c48a07 0x76c11d81b300fa)))) (q (q (q (w 0x191c2f9859d03be 0x20e4368849b0c1e 0x9d434a80570002 0x30405c80c504ee) (w 0x156c39a872f0cd2 0x17a61d687330992 0x11d403e82170a1d 0x214c1978139091a)) (q (w 0x183e1d6844b078a 0x143c139821704fd 0x20e434a461188d6 0x126c19786d10f46) (w 0xbb43818611091a 0x10ac2aa807d0596 0x18bc30a860f084e 0x16cc2f886190c06))) (q (q (w 0x17b432886470c12 0x17a445d85e50bce 0x173c2b285790afa 0x177c2ee863b0c82) (w 0x15142a1874506b6 0x1c5c29785230a56 0x76428182bb0a9a 0x237c39a872f0cd2)) (q (w 0xe2c1c484c90ab6 0xeb41c687330722 0x1d0402c87390832 0x4da02cc73d11be) (w 0x12020ecc07502e6 0x6521adc1c509d6 0x7060d381c103ea 0x13ae0d381f50419))))) (q (q (q (q (w 0x140e069842707b1 0x12022b2c4e90aa1 0x108a0e2c1c509e2 0xeb41e4457986c2) (w 0x16ce12e808a8afb 0x17761c383810a3d 0x29a212c35f0849 0x3b408945df80ce)) (q (w 0xbcc17a808a8bcf 0x17b6074828a8bd3 0x155a2f8c25d1005 0xd3a307c835086a) (w 0xf52308c3170632 0xb7c04546198866 0xb4067464585c2 0xdcc25d83628f47))) (q (q (w 0x20b2439c51f0a42 0x20b6145828901d2 0x121e1c38383090d 0xf6245ec3ad0775) (w 0xed423648df81ce 0x16840eb48e78a62 0x91c18445a184f2 0x147a474c8350116)) (q (w 0xc22251c4a309d2 0xc5c19348eb85ba 0x18463088872864f 0xab2439c075025d) (w 0x99c43744098812 0x23be1b9842291db 0x1f22c0c6270b01 0x90c16ac2d50b7a)))) (q (q (q (w 0x11c08745bd8476 0xe0422d462781a6 0x137428948f1870a 0x18fc2ca48f38712) (w 0x21722bdc07d0af6 0xee22cac2dd0f9e 0x944186463f91ce 0xb2415d86b28f9f)) (q (w 0x16562ca88ea91eb 0xaaa25ec4bd0555 0x10c14348f783ee 0x23ee04588f98082) (w 0x2cc13b88910229 0xdcc1ba82109123 0x23f6203855486eb 0x23fe14481c30f91))) (q (q (w 0x23ea480c0f30515 0xa9c106490382e2 0x24160fa82aa854f 0x92612d82490115) (w 0x9e23e9c6510fa5 0x3c414549078a66 0x2026050880881e3 0xd02484c4270ab1)) (q (w 0x1740f2490b863a 0x158e2b18000921b 0x16242c0c58100f9 0xeb406e83c68b13) (w 0x24462198456921f 0x11d2489c2e30615 0xe8c045491588be 0x155c4798458922f)))))) (q (q (q (q (q (w 0x1f8a2abc835086a 0xc6419b47e38082 0x13ee1c384fa866f 0xce219ac3190669) (w 0xe1421d43198632 0x10ee1c2843e8673 0x13da21fc38709f1 0xe1c27944f7870e)) (q (w 0xc5e18b832489e7 0x742192c3850879 0x10c0e641d18086 0x10f61c384f4839b) (w 0x3d20e7c043039d 0x10407c40f58082 0x3de02080f681f3 0xea21d5c3810755))) (q (q (w 0xfc03743818702 0xea61c2886080df 0xd6a27ac38710b1 0xe4071435b894a) (w 0xe4e1bc839281c7 0xcba196c03d0659 0xf4198432f807a 0x15e01b80568663)) (q (w 0x1392216c37d0859 0xdfc27144a586fe 0x6f601d81bc89c7 0x243a270c53b09c1) (w 0xdc2ba44e587ca 0xda6407836889f3 0x22122bac38710a9 0xe4459480f87da)))) (q (q (q (w 0x18462ee861090ab 0x16f242cc1851205 0x9d444845bd8482 0x62b4800090c3) (w 0x1f22b4c57f00f9 0x161c055407d8b06 0x63e2cb818e8157 0x14da25cc6230971)) (q (w 0x194405545378c72 0x63e328818e8157 0x176225cc6510971 0x18d430e457f8c6a) (w 0x161e31a86328b07 0x17da2cbc6090bb5 0x191c29b45d98c12 0x175e31e85d68a6f))) (q (q (w 0x18922d1c5cb0b45 0x19042b145cb8c82 0x176e32088468ac7 0x1f22e7c63b0b9d) (w 0x16fc000407d8bfe 0x16fe3a380148003 0x522fbc6ed0029 0x1d6400a45ff8daa)) (q (w 0x187635b80148c13 0x52311c7510029 0x1cc400a46258e9a 0x18d634c80148c67) (w 0x5231cc7550029 0x441b140158e9e 0x2600483628023 0xcb2009c01306c5))))) (q (q (q (q (w 0xc44197432d8622 0xc461888330865f 0xcba196c37b0659 0xdec188432f86f6) (w 0xcc61c183368623 0xc6219ac3830669 0x19c42df43198706 0xd8e33085f6866f)) (q (w 0x18221c1c65d0bfd 0x196430e45bf8d12 0x17fe33e86228bef 0x1d2a304c6770c49) (w 0x19ac319461d8cea 0x189632a86348c47 0x52319c6850c71 0x14f427240158cf6))) (q (q (w 0xc06180885889cb 0x188a2d5c2e50b55 0x1cdc0fa81f70022 0x18d639b81f70012) (w 0x135400980090355 0x22620d5c211041a 0xa0231cc567099e 0x67c356463b84ce)) (q (w 0x2034154808a8c7b 0x190626486e08553 0xaa612382570551 0xaaa323c05d014d) (w 0xbac157465185da 0x9b42b346598232 0x474432467b84d6 0x47c217840c8d33)))) (q (q (q (w 0x10be2d485b4823f 0x23ea35bc11b0559 0x130236ac253048a 0xe9c29046ed89de) (w 0x1d1e03a820c8e63 0x1d2e0a580b101f1 0xc423a6c4bb09ed 0x18c23a7c37b0b0a)) (q (w 0x6c442a47518b3e 0x140c2254755836a 0xd0e02a83428a07 0x242a3acc33306a1) (w 0xe2c3f54847893a 0x44004862290b3 0xfe439948658026 0x22461fa8910910b))) (q (q (w 0x2ae1d880d50155 0x1202217c42f04f1 0xc7444548b3894e 0x11141dd48f3893a) (w 0x117c23b444589ca 0x16442b8844491f7 0xfbc2d385af10ce 0x1542222c0dd075a)) (q (w 0x242e23f8903879a 0x14ec0db849111f5 0x15a42e7832e921f 0x6dc02a804f0b9f) (w 0xf2407f82d305a2 0x219c2c888ab0506 0xa742d385af0f6e 0xb4606e853d04de)))))))) (q (q (q (q (q (q (q (w 0x420884170bc1 0x244618e846c882f 0x246605c80c50f55 0xfbc05e841b0775) (w 0x24760ce846a9237 0x247e2c687ad110d 0x203a490c8010ba9 0x203e05e841b123e)) (q (w 0x247e22f849108d5 0x3fa491c5830b59 0x23ca01bc039006e 0x1cdc43248f387e2) (w 0x24961e8828c90cb 0x249e253845f0e4d 0xc3418382e11149 0x6bc069828c9253))) (q (q (w 0x24b60ed80ff1257 0x15c413c85351101 0x11b430b86150b62 0x2240408264925f) (w 0xebc20883ba8113 0x1314230846a8823 0x24ce25385409263 0x23ca49ac00f01ed)) (q (w 0x176a479c0c1033e 0x24de498846f063e 0xef20b3c57b02cd 0x11aa187c313061e) (w 0x90437543138332 0xb2c2a9423f847e 0x13c0ae81028af7 0x24008863282bb)))) (q (q (q (w 0xef249cc7750026 0x178400083b1016e 0x626584c508ce 0x24c449b84cb0bb5) (w 0xb4e16982808bb7 0x77a2f0c07b06ed 0x23a2024c0490342 0x1d5414045578aae)) (q (w 0x118c189475584fe 0x23a6171828a8627 0x4060ac80d90201 0x159a0acc3af0771) (w 0xb4a49bc89908c6 0x21d2169c26f01b2 0x504225487584de 0xec41de41398272))) (q (q (w 0x24ee12b87cc8283 0x155e41a887f0aad 0x21fe3af83330f09 0x24f6324884b077d) (w 0xc1a49fc3ef1175 0xb8c18349418c8a 0xe440b088309287 0xf9445e416187de)) (q (w 0xa7415287029063 0x22f62bf85ea854b 0xfbc20c893d0a99 0x1ff61f287fc927b) (w 0x11724a2c5d90b71 0x25261d0894787fe 0x1f7e1de87df01fd 0x121423f82330399))))) (q (q (q (q (w 0x2476268891c88ff 0x11ca4a5c2590611 0x1f2422d494d89ba 0x1ed24a7c4ed0866) (w 0x217a06dc0db01ae 0x1914144828b0396 0x117421a891690bf 0x160c2db491788ae)) (q (w 0x254e1d0835892a3 0x1e824aac2e30f41 0x109c2b087430fba 0x1f943ce8449089e) (w 0x109c1eb878a8fbb 0x3f422480d301ba 0x17bc42585730c0a 0x1d94198838d110e))) (q (q (w 0x12b425884a90f3a 0xf5e14b83ef0d0a 0x37406c85850659 0x138423b80fd02ba) (w 0x17942f787b90ae6 0x232a0aec1b70a76 0x112c283850b033e 0x11dc30f86070892)) (q (w 0xf6c1ec8329084e 0x1fc40db853b08be 0x246c41885350f16 0x117c29d81b702ba) (w 0x12ac253879d0f32 0xf5c371880f0eca 0xfbc24587730d06 0x57c20d853f052e)))) (q (q (q (w 0x246a0aec0bd0f26 0x1ee43d684750a4e 0x137407e858b0b1a 0xa2440880d3035e) (w 0x1d0c3d082e30516 0x57c1f780bd0ac2 0x11261ec878a87af 0x1644303850301f9)) (q (w 0x11cc0d984de8a07 0x6642ed41b388ee 0x6cc19685cd0ac6 0x6ce22f8321063e) (w 0x66426584c50f55 0x6cc23684690342 0x1e2c281861f0c2a 0x149c1d783b1075a))) (q (q (w 0xfbc3b987530d06 0x13fc23a41b388be 0x117c236846903aa 0xd441ec83188763) (w 0xe2402383b10636 0xec429c84488763 0x1ebc2f287b90d0a 0x34c22781030bd6)) (q (w 0x109c2f7857301fa 0x246c42586050896 0xfbc20d80bd0366 0x1e6422f83d702be) (w 0x1d94255879d094e 0x14fc0ae8713101e 0x230a0d9c48b0f26 0x221c22f884b07ae)))))) (q (q (q (q (q (w 0x1e743b28799071a 0x1b8c25684b10952 0xfbc05e848b0366 0x1c4c3c9841b02be) (w 0x1f7444341b382ba 0x1b8a1d8c4fd071a 0x1d9425883d78546 0x57c1f780bd0762)) (q (w 0x57438987930836 0x12b41eb415d8366 0x5760d9815d0f3a 0xa8c0d9c19f125d) (w 0x117c18e83f1017a 0x12ac3cc86e30eca 0xf5e24584a1095a 0x24a418288450601))) (q (q (w 0x1cac37e830185ae 0x1a1413c8269058a 0x20443d044498eea 0x8e418587c90466) (w 0x1a1414481af0b42 0x1cac13489550eea 0x11ac26686fd0602 0x1a1422485ad0f5e)) (q (w 0xc060cf845f0eea 0xc04224c2c10e85 0x1682180c2a3017a 0x22c2225c19f04ce) (w 0x132e15186210b62 0x112c45885010f65 0x6dc2658475033e 0xa8c18087130a76)))) (q (q (q (w 0x57405e848b08be 0x9e2180c3d70f3a 0x14cc298844b9056 0x6ce151819f0366) (w 0x129c3b283f1063a 0x2f424583010f32 0x11cc27f833e8603 0x17942f587b90afe)) (q (w 0x14e419588c10ffa 0x132e18e845f07e2 0xc2a26fc3f50c31 0x137c3d044ff91fe) (w 0x1e6419884cb0f16 0x1b8c25884a90eca 0x5741eb879d0602 0x5762458685017a))) (q (q (w 0x1392126c2610499 0x18ca180c8ab128a 0x112a1ebc6b7120a 0x9e2225c01b003a) (w 0x844404501834a 0x16342d487ad04f2 0x8605f844b0206 0x221c225c80b08dd)) (q (w 0x154a281c31d093a 0x1c5a283c2310466 0x5cc067450b8576 0x15422c2c1130222) (w 0x176430f4775929a 0x57e0af80fc8c3f 0xeb438d83e30f49 0x6ce06081b28fbb))))) (q (q (q (q (w 0x224c23589270e35 0x202c1dc47e58916 0x203e2b885b88fe3 0x111606084451161) (w 0xc32415c7ad0be5 0x23fe0bc88c384ba 0x19140b588030609 0x342401c8ff1282)) (q (w 0x11da065c0cb000a 0x160c236834103aa 0x17cc2fa88010afe 0xe3424f851281a3) (w 0x249e21385509237 0x346247845f01a1 0x216248fc19f123d 0x14c423943918722))) (q (q (w 0x24be11c81e490b3 0xcfc23987b90ba5 0x25161d683c49283 0x253618c83f90661) (w 0x163c081827703bd 0x1fb431d458f8b3e 0x1fb61c6844c8b3f 0x5ac4aac8a50609)) (q (w 0xf2a4a1c94305c6 0x5fc089461f8c3e 0xa74222434d869a 0x22f645e8344888b) (w 0x255e1d680c11175 0x256624d819f03ad 0x256e2aa83cf0515 0x1144434495d85c6)))) (q (q (q (w 0x6ca434c2e30aaa 0x2374396495f863a 0x258e295854c92c3 0x212c3d7864908d2) (w 0x10642ad87a50bd6 0xc7424c833b0992 0x259e25487e092cb 0x1c5c37489430e59)) (q (w 0x199c16188f5058e 0x25524b4c72b0e3e 0x25560bc816b0c8a 0x20424b5c1450515) (w 0x67c42b496d8a32 0x11ec14448578992 0x1dd223dc2e31022 0x160c2f54775884e))) (q (q (w 0x117c3ee847712df 0x10ac21487ea8fbb 0xe2418e88da8853 0x14f422b845d084e) (w 0xf8c1d689690e02 0x1c94359840102ee 0x103c3908419083a 0x1fae19584970e56)) (q (w 0x1c0429e87dd0e41 0x125c19587eb12d2 0x25a4380833b036e 0x1ca425089608fbb) (w 0x1c9439083ad12ca 0xcd439583df0802 0x1fae19d86670782 0x1ca44b0c4a10a81))))))) (q (q (q (q (q (q (w 0xf9c39583ad12ca 0x1c9c3f587210e4a 0x155c39649658fba 0x103c0ec871702ee) (w 0xb0c47a80b30dd2 0x22c416387a50a96 0x1fd42d885710c62 0x67c44986170c2a)) (q (w 0xf8c39484c9052a 0x150439084a1075a 0x1c9c24e87eb12ca 0x1cac38f86670fba) (w 0x155e19d89690e02 0x1e96186823910c1 0x2294075815507b1 0x1ba40ba8307061a))) (q (q (w 0xb0c16388f50e2e 0x1c8c1fe871f0cce 0x3ae349872b0aae 0x6dc435833d08ed) (w 0x1eb41dc45578a76 0x5d43e747dd8c36 0xb1c47a87170dd2 0x12a42a047cf8586)) (q (w 0x1f3e3e7872a8fd7 0x21862348921067d 0x1a4c07587cf0d9d 0x1f3e1fe854081d7) (w 0x3ac38d88390d25 0xa0c09f85bc9243 0x232c30687b70f8a 0x132429d81b70fca)))) (q (q (q (w 0x1c9c14a8267033e 0x1c8425584a70e52 0x1cac332871d0a82 0x1c6c20189690e02) (w 0x2484367869301d6 0x16f6255854081d7 0x3ac39083f112bd 0x374195857c8ccb)) (q (w 0x6643d546938a76 0x125c3324199898e 0x1f9629a83c88e3b 0x252422d84070c21) (w 0x9c037809b013a 0xffc1d0834f06ae 0x1be1fc8540804f 0x11da1a7c4a111b9))) (q (q (w 0x16ec2c182830a66 0xd5e29d85f90bea 0x14c4141895108ed 0xcac1ab83c90a6a) (w 0xd5e29d80dd07d6 0xf6a29ac71d0e35 0xa0c23b80d30652 0x22c42d387b70f72)) (q (w 0xa74390845f0182 0x99c0db853b01d6 0x1c822fac9690e02 0x16d41f487ad12ae) (w 0x37401382830e4a 0x12ac2fa87230632 0x74c07d872b0cce 0x14ec23880eb053a))))) (q (q (q (q (w 0x1c041338535036e 0x1ec442b402792d2 0xa7439580c11162 0x1ca44b4870101d6) (w 0x9e2488721004e 0x99c4ab880f0505 0x1c94390872301ba 0x9c1ef83ff07f2)) (q (w 0x1cac29d81b70a6a 0x3ac4b48701053a 0x25a41338700804f 0x3d60a980f487d3) (w 0x206423f83d5001e 0x1c6c25383f90666 0x16b42b887af11e6 0x1c8406088b10b5e))) (q (q (w 0xa740e980fb0e46 0x1c9c07589690e02 0x226c2be4535804e 0x169c3db88670506) (w 0x1c841f280c11162 0xfa40138727053a 0x3ac29a80dd0a7a 0x3fa075c9690e02)) (q (w 0x6c43da43e983aa 0x199438d4535836a 0x122c0138727094e 0xb943e4402781d6) (w 0xc1c1d4855481d7 0x17d612e824b106a 0xc1441a88ff11e9 0x1cb416187170bea)))) (q (q (q (w 0x1b3c395871f0cce 0x14643074027804e 0x154a28cc26310ba 0x17e6274855102aa) (w 0xc1c182896b09e9 0x5d4186460f85c6 0x128c2fc885a8ccb 0x1b3e0b5808a8ccf)) (q (w 0x1b3a380c25510ed 0x67c23746cf82f2 0x1c760cd85668e37 0x1c7e10d821708e9) (w 0x1ca627882e50aa5 0xa3a395c90708d9 0x92c322808b01d2 0x118449b428f84ba))) (q (q (w 0x41d783bc88c3 0x14c4234400188ce 0x2d413c4467877a 0xc1205ac19f04da) (w 0x22d42a6426d85c6 0xfa61f482828f63 0x8b611682310329 0x1212118c34b0669)) (q (w 0x2004445434b8952 0x1264289862f0f5a 0xb242244513863a 0x3c12981ac8893) (w 0x1f9c0f481eb000a 0x11414683d10462 0x54404585410463 0x8d42438045051a)))))) (q (q (q (q (q (w 0x71c3f082890902 0x2740f447b58952 0x1e8c08a480f83ce 0xcd40f584031012) (w 0x1ed407280ed00ce 0x8d40a8808b101e 0x12041468289008a 0x12a40e384870fc2)) (q (w 0x157c2b0879c890f 0x1d0a3dac7450f47 0x257a02cc73b00b2 0x1b743f0c3f1093a) (w 0x203e43f86a30ef6 0x1c0a40cc41d1061 0x1b3242dc29f052a 0x21fe42d86d10526))) (q (q (w 0x226e14f82a30d29 0x226c36882a10d19 0x2fc025810291e7 0x52e0a580f6920f) (w 0xe461c885050971 0x12c425cc06b03d9 0x158c2fd842c8a0b 0x248603681ec8bf7)) (q (w 0x13ea49bc2970d29 0x147c11989498976 0xa5c388495f8a42 0xc2c0a4855492cb) (w 0x15424b4c08b106a 0x188a4b8c387070a 0x24dc38149738542 0xa8439b49758542)))) (q (q (q (w 0x25de14b87068e6f 0x1d0a4bcc2a10e75 0xa843a0497b8542 0x206c077862492fb) (w 0x1a541498691037e 0x10c283808b12d2 0x123423540ef8d3a 0x25fe264881b88be)) (q (w 0x18542b882751175 0xb2447f868a84eb 0x154a4c0c9691177 0x2616172898389da) (w 0xa2418581c30d9d 0xb5c182498785c6 0x262e15d80269313 0x25324c6c2a10e71))) (q (q (w 0x10c0f5498f838e 0x1ddc4064991807e 0x2656182899385ba 0x1c5214dc29b0e29) (w 0xa5c3864997852e 0x266e14b87089333 0x1b3a14dc29b0e89 0xc9a11bc303046e)) (q (w 0x12c445b430386e2 0x14840188302933b 0xe94282831906a6 0x97c4b4866700d6) (w 0x12c42a083f9130a 0x26864148694933f 0x267e32a869d133e 0x22c3f4c7e90515))))) (q (q (q (q (w 0x17a43f449a38bd2 0x1502130c261049a 0x24da3f4c4b111c6 0x1fa434882931302) (w 0x1aa434e8655038a 0x19407742938962 0x65c0f3850503da 0x132414986a51036)) (q (w 0x8c2032c4b10d52 0x17d434a40ef838e 0xeb413a80650586 0xf7c1fc86a10d52) (w 0x1a7432a84b10a82 0x1aac4cf86a70d3e 0x19445b86a280cb 0xa8439f40658962))) (q (q (w 0x2c6058814a83cf 0xa5c38982c70dcd 0x20d4182414b84a2 0x25d44bb814b1322) (w 0x52e03289970962 0x1c4c3e582c90d61 0x1fc041825d052e 0x25d44bb89970296)) (q (w 0xe941a9414b80ca 0xd741b08327087a 0x3dc19c806b000a 0x71c0a9808b0632) (w 0xa2414585530a0e 0x12c42aa897111f2 0xbb4285897a8463 0xa840a5823105c6)))) (q (q (q (w 0x9d61fc844100ca 0x1e8416488030d91 0x9d445187770d12 0x12c42a0814b00ca) (w 0xa4e4ce879484eb 0x150417183f90461 0x9d414988b70e7a 0x52c03284b10542)) (q (w 0x52e150873c80cb 0x174118c1a903d9 0xa84399427584a6 0x70c17982888527) (w 0x104021828c8a0b 0xc00689728fd3 0x55419c481b8016 0x20d2471c5530aa2))) (q (q (w 0x19542fa83051176 0xb0c34a469d8d3a 0xc3234ec6a90d3a 0x3ae2fa830501d6) (w 0x7ac41984e903a1 0x25a4051809b0a3e 0x17d41368985061a 0x240c19a48bb895a)) (q (w 0x154249bc8dd09d2 0x5b4448447988f2 0x206c4bc86b50a0a 0x25c434e873d12ea) (w 0x94433085f492e7 0x266433187c892ef 0xc1418682e305ca 0x10744b982c712ee))))))))) (q (q (q (q (q (q (q (q (w 0x1ff41df840f0832 0xa844b886150ae2 0x1f2634e80c1052e 0x13243e482731125) (w 0x9ce18e869d07e2 0x266c3fec60f1021 0x1a741398675131a 0xa5c3fe870484e7)) (q (w 0x19413986710526 0x106c1d842738d3a 0x261c0ab87930d8e 0x22c12e830b09fe) (w 0xb8c2aa828b02a6 0x3041f887130a0a 0x25ec3b28781052e 0x1944b882730d0a))) (q (q (w 0x16cc48942738d3a 0x15541c28451086a 0x187c23943b185c6 0x114629d832b01ba) (w 0xf2c2d9c4dd124d 0x176430a461f88e6 0xe3445e88868ceb 0xb9436748bd863a)) (q (w 0x1cf2493c30d060a 0x11ca2aec55b0aba 0x130c26e87c30f76 0x117c29c832b0f52) (w 0x25e44d18731091e 0x1414130898d03ce 0x12b42a0893707ea 0x25d4149881b12fa)))) (q (q (q (w 0x9cc34e80650e6e 0x3ae4b880ea8e63 0x1ea6256825f1322 0x13fc1d881e30a81) (w 0x1dc417185050512 0x1a743d489650d02 0x1bea1d8c73104e6 0x13440cb8099041e)) (q (w 0x117c3e1846d0616 0x12ec3e4825d091e 0xc740458797097e 0x1dfc0a981c7087a) (w 0xa2c14488110aaa 0x1d8c17183f30a0a 0x25943c886810ee2 0xec4139869d00ca))) (q (q (w 0x26444b888ba8133 0x26604c84ad04be 0xc741ef87c908d1 0x117c149848f131a) (w 0x12b42a0893703ce 0x1a7404c80651036 0x11d429383b8841f 0x183430a87b90ae2)) (q (w 0x7ac0cb81af08da 0x148426e809f03da 0x117c10784c30a3a 0x79c20c831d091e) (w 0x14144d18261131a 0x206c0a583df126e 0x150439b89750526 0x2641d88065095a))))) (q (q (q (q (w 0x1a7404c897d0d3a 0x9cc3ce809984e6 0xa2c1e784048297 0x1c4c17188690aaa) (w 0x25ec4b88685052e 0x2640a584ad0a82 0xc3204cc0650d3a 0x259c322895f0146)) (q (w 0xf3c1e6828b051a 0x97c4c885dd0a82 0x263c1ee414b895a 0x252428f41e7851a) (w 0x7ac242809f0a42 0x177416f8645050a 0x22a107c25f1322 0xa244af81c30146))) (q (q (w 0x83c07989670616 0x10140a581e707a2 0x97c4c885dd0a82 0x257c146414b895a) (w 0x19144b3820f074e 0x52c1fa84ff066a 0x97c4c885dd0a82 0xa5c389414b895a)) (q (w 0x52c4cb86aa83cf 0xe020a5c0650132 0x147428f836d0146 0x83e04c86aa8147) (w 0xcd20f3c1e70d51 0x259c0e38045124a 0xa340a8828884bb 0x123c22f88a682a3)))) (q (q (q (w 0x9ce24788fa84c3 0x52c142c0991145 0x26414d414b841e 0xa5c15186cc841f) (w 0xc1c12586ce8527 0x2c4145429b860a 0x70c17482888763 0xcd60228334879b)) (q (w 0x21e8c7e90fcd 0x6a448640018336 0x13fe16b828888eb 0x219c3dc88590791) (w 0xddc09481208bbb 0x7fc10382ad014e 0x1cc0028031004a 0x11540bd8424800b))) (q (q (w 0x10f419883a308b6 0x109616187a082f7 0x14241c844558e8a 0x4c00885be8723) (w 0x125c1ab45098eee 0x7dc1584357836e 0x1cc63dc82728d3b 0x44239bc5a303ad)) (q (w 0x1dc606980470166 0x15c41e48341077a 0x183430a88670b2e 0x117c247831d08da) (w 0x1ea61f1832b075a 0xc7423b896f0779 0x117c1d6832b07c6 0x1f2620085408f77)))))) (q (q (q (q (q (w 0xa0a3f3c1f30555 0x10be13380c1085e 0x206e24a824103ad 0x142242cc193039d) (w 0x16fa284c7770012 0x4dc09880790236 0xcc6022833090d3 0x253218cc0450631)) (q (w 0xf43a748a7808a 0x22ee161850a8e9f 0x1f0a107c0fb041d 0x94c23a47c3891e) (w 0xd5e14e835688eb 0x22c2055c2710155 0xfbc4ab48b1852a 0x1c0626b870091f7))) (q (q (w 0x1a4a17ac2f512d5 0xa8c05a469387c6 0x124e24984ca816b 0x177224ac49510ad) (w 0xa5c21744cb8a72 0x17764788916885f 0x14d201cc03901b5 0xdf4214403b8076)) (q (w 0xdf614b859e81b7 0x1142214c4991179 0x14e43d4445187d6 0x155e24b85568a6b) (w 0x25a22c7c2a30b1d 0xa743aa459f92e2 0xfa614e83e88eab 0xe420bdc04502f5)))) (q (q (q (w 0x114241437986f2 0x2dc05543918086 0x2de1f684288157 0x5ea214c387129d) (w 0x474206417b8106 0x120e20088d0881b 0x24e23d4c11d0269 0xcc242bc4d709aa)) (q (w 0x11da45ec3db12c2 0x14ec0db88b11246 0x16f445e447788be 0x23c62dd8616917b) (w 0x11b223bc49108ed 0x20042b785830aae 0x6dc14185b50b6e 0x67c22f82670a76))) (q (q (w 0x1f843c04557852a 0x1c4c07686a9121b 0x122c45e80d30aae 0x12b437184ab0eca) (w 0x22f62a084a10f32 0x115a48bc7e10ec9 0x1502491c43307ee 0x10cc46f425d84ba)) (q (w 0x5e4038813691bf 0x249608e82ac80e3 0x1c524a4c1f30419 0xc34183885d05ce) (w 0x253e12f830c929b 0x1c524abc7ad1009 0x1ef43d8495f930a 0x257c36747b18f5a))))) (q (q (q (q (w 0x25323dec6630e0e 0x1c1e3de86630e0e 0xc3418382631069 0x18a603e86288f7b) (w 0x14724a6c0790429 0xaba4afc51f06da 0xb74155496185b2 0x1404000827892cb)) (q (w 0x47441f40018182 0x15e61af8578907f 0x25a61fe84030669 0x1d8a4b5c4c908dd) (w 0xbda4b7c49b093a 0x23c443749718552 0x123436f48f184ce 0x126c3cb49738dc2))) (q (q (w 0x25ce4b989758922 0x6aa4b8c22712e1 0x22a0d5c21109ae 0x1d1c158822d029a) (w 0x1d1e0fa800d034e 0x8b411a820b0981 0xac40a6884905ee 0x1d4009880d1086)) (q (w 0x7d4006883f00f6 0x20a60b18828845b 0x1c0c4bbc2671155 0x20a641482fe92f3) (w 0x1d1c0d5497b8f46 0x8b4006883f0492 0x7d415582b1029a 0x1c4c46587988e8f)))) (q (q (q (w 0x129c18c497d8dc6 0x25f24c0c35906a2 0x25f63a1879d0482 0x23c638188f10929) (w 0x67c370498d8e7e 0x13ac129883c931f 0x8b4482483d801a 0x26661618702845b)) (q (w 0x14540ef83890f7d 0x84410684c3032e 0x75c0d781948f7f 0x21b43f788ec9337) (w 0x1d661fc8758933f 0x1a544d2c7e10e65 0x13dc3e08578934f 0x21c421d83350912))) (q (q (w 0x43a2bcc0810ca2 0x122419c83d312d2 0x200431f49a98aa2 0x246c289862f0f5a) (w 0xfb41c689a909ba 0x4b421087930f46 0x25c437682b10026 0x994040809d0af2)) (q (w 0x6440cb8809044e 0x84415487430472 0x1aa418e879d0936 0x20fc3c087650fc2) (w 0x84c0d386e3001a 0x144e207822d03ea 0x241227bc22909ed 0x1bb43d045138a26))))))) (q (q (q (q (q (q (w 0xc5c28983770026 0x8b40fa8007107e 0x99411389048a27 0x8441548513014a) (w 0x7d410981a7001a 0x100c1e84513845a 0x13dc1af832706b2 0x34003800f12e2)) (q (w 0x1e4a1e8c1f50556 0x1b8c45b86a9088a 0x1f6445844f78e26 0xc6c1f083bd0af3) (w 0x43c4c087930166 0x1d2c27b84030f82 0xf44328854f0e26 0x2941d682ab0562))) (q (q (w 0x1e2c04080a1013a 0x1214114833304ca 0x64428984a70902 0x343c082110552) (w 0x7d410981a70dc6 0xb2c4cf410f845a 0x1e8432882ab0e26 0xa7c08783d18f32)) (q (w 0x8e415486e30e86 0x84c1088197034e 0x43e00681f5045a 0x1c4a289c2cb1209) (w 0x6540d781c90f8a 0x247c23587990a4a 0x166c2ce87b71002 0xa7c289899b033e)))) (q (q (q (w 0x1e7424d81f5033e 0x4ca289c7430472 0x46415847c186e6 0x82428986e3107a) (w 0x8b408784c30552 0x1d92289c00d03ea 0x16b425387af1126 0x161c3df491b8902)) (q (w 0x1c4c45885ad0ade 0x1e8c3d086511086 0x1e74120849b0f26 0xaac3718743053e) (w 0xcd42a784888f7f 0x22444be85dd08ae 0x1d0c14f865105de 0x246c458499b8dc6))) (q (q (w 0xa7c3ce871312fa 0x115a48dc6e30e86 0x15d448d88710876 0x3343df84011336) (w 0x130c00781370166 0x1c41f810f0f02 0x6440cb84eb001a 0x5341168513041a)) (q (w 0x10ee0fa82b10556 0xcd43f088710d51 0x120424484a70eca 0x10cc25383348f7f) (w 0x25f42a884810912 0x108c25d87a10ca2 0x130c21d83750026 0x1d0c14f8191032e))))) (q (q (q (q (w 0x144c27586e3041a 0x7d441f810f045a 0x17243da82fe8877 0x5dc30b88430f26) (w 0x1d94354889303b2 0x120448d84a70182 0x1d0c14f879d0482 0x1ed60ab82cb0dc6)) (q (w 0x245c22287590f15 0x5cc04d87930d52 0x4c421816d06da 0x1ed425d857509e2) (w 0xc0c3c084c30e26 0x6440cb84eb0dc6 0x43c1168513041a 0xaac0068007107e))) (q (q (w 0xac421d8129024a 0x15d43df443b83ea 0x1b8c3c0843b0ca2 0x144c106819109d6) (w 0xf4408781f5045a 0x1e743a18241053e 0x8340cb84eb0dc6 0x43e0fa822d0a26)) (q (w 0x7d408789650f41 0x2464458410f8e8e 0x19a439a872f0e06 0x185c16185b10e72) (w 0x14ac2a2854308d6 0x15321e8c49b0992 0x4dc20784210aba 0x16c432488b10166)))) (q (q (q (w 0x10ee26486170fea 0xddc3ac842100b1 0x25ac449831b0e66 0x1c0c04e80a50876) (w 0x89c16182650e72 0x13240d382ab1012 0xaa41b283d10936 0x65c006822d0422)) (q (w 0x1d1c0c481f5021e 0x241437689708313 0x844006883f0026 0x1d021b2c1f5045a) (w 0xd940c483778586 0xaa43a38089021e 0x7d41168211001a 0x19444674089834e))) (q (q (w 0x844154808903ea 0x340fa822d021e 0x129c2ba84808113 0xb0c4d387388313) (w 0xba43a6848887a3 0xf444388289066a 0x7d432884ff0312 0x122421983348313)) (q (w 0x108c00984bb0aa2 0x1d44287443b86ea 0x157402c824103be 0x153c0898457008e) (w 0x1224242853f09ba 0x144e0cb874b066a 0x1ce439e84190a05 0x144c44887db0586)))))) (q (q (q (q (q (w 0x65c0b981370166 0x10ec1e8885b0936 0x233c15582b11086 0x8240d581890986) (w 0x3441f81f50112 0xf46116810f034e 0x251a02cc2c300b1 0x43c11a805902da)) (q (w 0xdd40d3822d0356 0x7d4006883f0026 0xccc009836d120a 0x129c24084850976) (w 0x20fc044820907a2 0x1e7c2ad879480b3 0x16c4425880487a3 0xfbc2a6864f0c92))) (q (q (w 0x241221dc0c10832 0x140e00686cf05b2 0x340fa82a90619 0x16602c85038a06) (w 0x72410881890dc9 0x6ac0e081f50ca2 0x704087883f045a 0x224372418983ea)) (q (w 0x65410486510382 0x2260fa81890392 0x1b420c4c3271301 0x82608781c98586) (w 0x162289c5030382 0x129c1ac40598322 0xdcc211873307fe 0x29440081371126)))) (q (q (q (w 0x167405980a1013a 0x8944ac85a104ca 0x84c0ca8303035e 0x70443f8059041a) (w 0x22438182670e72 0x1d0424d810f0992 0x8b428185130e8e 0x276003883f03ea)) (q (w 0x27411c80590419 0x140c0fa822d0e82 0x43c16187470a26 0x43a02cc513033e) (w 0x140c3a0409d8586 0x27441f801309aa 0x194442d88f0832b 0x140c02c873f119e))) (q (q (w 0x2414165810f03ea 0x1b920cac195013a 0x2740ca86d112ca 0x7d41588119107a) (w 0x20f4104409d845a 0x8b404e82110552 0x7d400682b10232 0x4640448364832b)) (q (w 0x22604e81f50562 0x1c420e0c7ef10d9 0x2632104c797133e 0x194442d82090586) (w 0x89c0ca8089087e 0x65c11c82a90492 0x27410982110982 0x241415882cb0232))))) (q (q (q (q (w 0x20fc0fa822d0026 0x2632044c10f001a 0x241416582c310b6 0x1d1c104409d821e) (w 0xb2c04e819710b6 0x263c46541958472 0x1d043cb8711053e 0x65410984c309ae)) (q (w 0x2240fa822d0472 0xdda0cac09d03a6 0x7d4116821109ae 0x27604e8089021e) (w 0x27604e81951209 0x7220cac4eb0391 0x1f020e4c10f013a 0x69c41e82130232))) (q (q (w 0x24140ca88090392 0x340fa822d013a 0x8da04ec089021e 0x34154820d0322) (w 0x1d820cac1f5045a 0x23b4237877d063a 0x169c2d687b70f5e 0x1b944b982951162)) (q (w 0x2cc06680690e2a 0x20340bc80a7026e 0x65c27981950596 0xdd426184d706da) (w 0x25942758211041a 0x8b4007809d0552 0xd7c006800703ea 0xb5c0ca409d8112)))) (q (q (q (w 0xd7c08784f3119e 0x7d404e86510112 0x92426b8210821f 0x72609f80fc832b) (w 0x27432c8195021d 0x340fa822d0112 0xfd419a408980b2 0xbb43d0409d87fe)) (q (w 0x23fc406829a821f 0xe142a887768413 0x3541414213870e 0x2a4141422784e2) (w 0x8de14a88ec845b 0x99620c86130f85 0x117c19588170f85 0x67c14a81da8537))) (q (q (w 0xdde14a88ca86cb 0x15aa1c2c1a91299 0x23842b4416582ca 0x394146438780ae) (w 0x11be231818e887f 0xee4260c84d0a99 0xf12275c31d0992 0x132413244f38656)) (q (w 0xc7444042658ab6 0x144e3f0877e8a07 0x1fea2bac8bd0f39 0x16843b281af094e) (w 0x14a40cf849b0fc2 0x1e2a32cc0c10546 0x11b2376c79307ea 0x126c2354747912e)))))))) (q (q (q (q (q (q (q (w 0x144e28987628e97 0x24fc3a6c7d904f1 0x1de43c280c1033e 0x14a41fc88b90f16) (w 0x1de23a8c2a30a4e 0x24fa3bbc75d0fc2 0x1d943af85af0ae2 0x14a406087e104f2)) (q (w 0x1ed60cf82a30a4e 0x16b42c8856f1259 0xa8c29482790b5e 0x1af4367830c8f7f) (w 0x15424e87bf0176 0x1fa40cf87b50eb6 0x107c20647bf8426 0x13243d982788f83))) (q (q (w 0x1494294819f0936 0x5ac16f876a8f67 0x1af4186830502f2 0x9e446680bb0472) (w 0xa8c29485b10b46 0x10c24247db833e 0x12a425386d68ff7 0x140c18e88be900b)) (q (w 0x1b8c1f884990c82 0x149c29286d90dae 0x2940f5464189fa 0x130449f40a5813e) (w 0x20263d784688983 0x203606082a1111d 0x112436382c30d69 0x1b8c48b87808d6b)))) (q (q (q (w 0x1d0a41ec2c3102f 0x20fe01388bb0566 0x209c3a182c70dd5 0x1c4c29e878a909b) (w 0x1ac429e86be911f 0x225e01681369123 0xdd603d820d06ea 0x1c2445fc0c10f65)) (q (w 0x11aa470c6cd0e22 0x1d3a476c19f0992 0x163c08083430476 0x182c30285730bae) (w 0xc2404681570fda 0x15424f88a50116 0x1e820abc21307e6 0x1cea11dc6ff058e))) (q (q (w 0x1b0a1a1c7030a7a 0x1cfa2c7c6b10a76 0xd0a2ebc7030a76 0x1c4a478c88f0586) (w 0x106427548ff9332 0x1cfa48bc5270a46 0x5b248cc7990586 0x84c045416d8426)) (q (w 0x16ae10985aa8117 0x51a424c2131091 0x84c3e541478426 0x2176109885c8f97) (w 0x20b2124c2130491 0x84c2ca482d8426 0x20d610988348b2b 0x17a2421c2131085))))) (q (q (q (q (w 0x84c32245e98426 0x4e10980128c8b 0x1b52154c2130551 0x84c45246d58426) (w 0x461098010914b 0x932004c2130011 0x84c42f424d8426 0x246e109892890bf)) (q (w 0x250a367c2130d9d 0x84c28c49298426 0x199e10986668a33 0x25522fac2130be9) (w 0x84c4c3492d8426 0x200e10988029287 0xa3a4a3c2131345 0x84c3de428f8426))) (q (q (w 0x249e10989268f7b 0x17c20d5c2130355 0x84c02c45f18426 0x656109819480b3) (w 0x822044c2130111 0x3d41ea42098426 0x68c0cf86ca81eb 0x253629c87988427)) (q (w 0x25563c2853d0e19 0x1e2a4b5c5390e15 0x14ec3cb494d929a 0x14f43c449718e22) (w 0x14f43c3497d8e22 0x14ec4b5470f8e1e 0x1e3c29c87848f0f 0x1b7c29c86da8f0b)))) (q (q (q (w 0x1e5c29c878892d7 0x1f5624e87d48f2f 0x1f5436b848f0dbd 0x1c1429e875c8fab) (w 0x1d8429c875c930f 0x11e62198478931b 0x266639d85390e7d 0x1b32387c7870e1d)) (q (w 0x5ec2f447878a76 0x11421988410aa2 0x1f844c646198c32 0x140e1f885029337) (w 0x267e384853b0ef9 0x268e3cc853b0e25 0x269e3be85390ef1 0x1c320c8c1910399))) (q (q (w 0x24da3c7c78f0a76 0x26ae27489a98722 0xab23b0c53b0ec1 0xbb4058c28b0162) (w 0x14e43c649ad907e 0xf5c13a8848935f 0x1a1435a883f05da 0x26ce4d7879a9363)) (q (w 0x25aa2b0c5611139 0x1b8244ec9a71336 0x1ff4447499b8c82 0x26de3428743136b) (w 0x183e40887e90c1d 0x26e637287e10f05 0x2fc12181010075 0x2d40ef81db0e12)))))) (q (q (q (q (q (w 0x15cc2d187db04f2 0x67c23586170b62 0x14a439c87690e92 0x1ed43c084c90a4a) (w 0xee22080550a26 0x1563e1880b0a05 0x1b9205ac79b0f06 0x246a05fc7670962)) (q (w 0x14ec3648715125a 0x1e843cd823b0592 0x1cfa080c6890e8a 0x1d043a1873904ca) (w 0x11ae28381ce84cb 0x1d263b288bf0eb5 0x1da63a188bf0e71 0x23c23cdc8e1111d))) (q (q (w 0x14f438447db935a 0x46419c48bf8ef2 0x24b61568555023a 0x26b641f86b505da) (w 0x9c44882dd1259 0x1d02448c2bb0592 0x5b42ee47698ed2 0x1ecc06087788bbb)) (q (w 0x223c3cd897d0a7a 0x15c447d87948f37 0x9e43cf85af1172 0x67c06087670f66) (w 0x1e3437287831372 0x22da496c5290f42 0x1da436849bb894e 0x3ec3ed892c8ed3)))) (q (q (q (w 0x136c1c88248937b 0x128c28d835d06c2 0xcd41a383ff0672 0x23742fc85410aa2) (w 0x22421a3c4a109d2 0xe4617c89b70c1e 0x1e6a26dc6851369 0x9c16e82ad0762)) (q (w 0x24b407d84db0576 0xec64968347137a 0x1b8432089bb0721 0x24b41a389bd0762) (w 0x251c0778966868f 0x3be25485410fd2 0xec607d87db08a9 0x1a2446b8803090d))) (q (q (w 0x2743fd80ea8a37 0x146c25485410722 0x1b9204ec3470762 0xa4c47980eb8c1e) (w 0xd1e04e82a301f6 0xd1c04c851b1145 0x196204ec0fb013a 0x1e743a187810482)) (q (w 0x1d9a1a3c09d0dc6 0x1f84379451b9372 0x203c2ad81570c83 0x53c21383db008a) (w 0xab442085550fc6 0xaec163802705ba 0x1ca41e0847101f6 0x205c3a888bc82af))))) (q (q (q (q (w 0x2741e086e3068e 0x11e623c84de868f 0xd1e1a382c30ed1 0x13a446e89030a81) (w 0x27422a83470942 0x146c1fc8932868f 0x55c470451b813a 0x266c289874908f6)) (q (w 0x150425084a7102e 0x55e1a3851b013a 0xec32cc7e10ef5 0x266c289896f0e92) (w 0x14fc1fa83f91356 0xbe428d815707be 0x150201dc09d068e 0x1b9423d815792ba))) (q (q (w 0xec151829311e6 0x1fac01dc09d01f6 0x3542628416868f 0x203423485610336) (w 0x15cc3d78605115e 0x17bc2f5884b0b62 0x1264281831d0042 0x1bb43b281630182)) (q (w 0x1a0c3a187810f3a 0x149429487530ee6 0x245a010c3df0a4e 0x1d04399873d0aba) (w 0x23fc01082c30e72 0x9741fa83df0782 0xd1c254809d07f2 0x1a1449b40218076)))) (q (q (q (w 0x26ac22a44178f42 0x2741a383f90042 0x3ec142803b0952 0x245c3b340218076) (w 0x1e0c3cf879507a2 0x26c3eb43478f42 0x16c4186859f115e 0x30428185ef0bea)) (q (w 0x1a143c087130eca 0x15041fc825d0a4e 0x12a40e2809d0042 0xb7446a43d18076) (w 0xaec16380270de6 0x17d400681f8898b 0xc142a984bf04a2 0xaec01382dd12ca))) (q (q (w 0xd1c0e283d103f3 0x15041fc83f507be 0x27401d80210952 0x253c36786c887a3) (w 0x105c4c889370592 0xfe41e8835b04be 0xec01084a90a82 0x2644cb4021813a)) (q (w 0x15041fc825d0042 0x3ec04e803b0952 0x25ec30c87928043 0x6bc2e282890596) (w 0x90413c85a10ada 0x1e043ce819f0182 0x14a4371894d1346 0xee010897301f6))))))) (q (q (q (q (q (q (w 0xea04ec2c31299 0x8404e881707f2 0xee22a87690586 0xd6e40b83f91179) (w 0x26621e8c021129a 0x1141ed44178586 0x16f401d451b8082 0x22722aec9bd07f2)) (q (w 0x1ed439c45618042 0xec1e882c30da2 0xcc42b084df0aba 0xee01084550aba) (w 0x209a04ec09d1331 0x12c42a043d19362 0xec61d883f90076 0x130620c855b0981))) (q (q (w 0x34c2f785731019 0x137c1ed85030f26 0x25343a187810eca 0x841d883310a4e) (w 0x2344132455d88aa 0x148c161873d0e66 0x15741d8803b0042 0x99426f841684cb)) (q (w 0xec419884550aba 0xf443a142658042 0xec01087a11346 0x233c01dc2650a7e) (w 0x256c17688ba8763 0xec416185d71332 0xee01082650076 0x3ec01d828511e5)))) (q (q (q (w 0xbe401081008077 0x1ff44d141018076 0xec08080210d0a 0xec1c8810084cb) (w 0xec63fe899e850b 0x7cc36785950879 0x18f41098553097e 0x9c13c82dd12ca)) (q (w 0x17bc16482bb0b62 0x14a41d880c1127e 0xec08080210a4e 0x16f43c843b184ca) (w 0x1dec36e80c10f66 0x994142851b0762 0x3043d987968763 0x844d3896b1172))) (q (q (w 0x10a40bd43d184ca 0x20d41ea85510746 0xf4428d88410866 0xec08080210762) (w 0xfe41ff839082f7 0x5ee01d810102f6 0x12cc4b685070f7d 0xb8c1f985410512)) (q (w 0x8436c899f0eb6 0x24a43f143b18076 0x9e43ff863d0426 0xb2415d85b1004e) (w 0xec4060893f0bde 0xec07d85270a52 0xcc41ed82650202 0x5ec2b0851b0042))))) (q (q (q (q (w 0x1dec3da86dc84cb 0xf463c386de8763 0x9944ae899f0f6a 0xec08080210762) (w 0x158426f817b0ac2 0x404010817b0662 0x15041fc828482f7 0x9960bd84b1133a)) (q (w 0x5ec08084c50f01 0x250c36343b18076 0xc1220bc9a302ba 0xec420b81f905ca) (w 0x5ec01d81010042 0x105e28281f88763 0x15040a985f10761 0x5ec1ed83d50a36))) (q (q (w 0x8413283310076 0x21c10443b1850a 0xaec0fc858f004e 0xec44ae89a30592) (w 0x5ec0808021050a 0x105c4a641f98076 0xcc40fc84df0e1e 0x84080817b04ca)) (q (w 0x3ac14941018076 0xee08082a30076 0x1e843b384c90169 0x52c04c80650f3e) (w 0x149c01081010076 0x13a43f9402181f6 0x2d629288ec8077 0x4400480130029)))) (q (q (q (w 0x44009860881d7 0x47407540138012 0x406023834081d7 0x1ce40bdc2c30f01) (w 0x1e0415d872083f3 0xa16277848884cb 0x21221d8c0210d55 0x1a42c2441783b2)) (q (w 0x2252214c00f000e 0x31c31144c58662 0x21c423e88948a0b 0x149424e891088fb) (w 0x12a425883308a53 0x3b41ed85410abb 0xfb41dc456187fa 0x26822c2c527063a))) (q (q (w 0x5cc08a458f8042 0x1866034808a8b8b 0xa2c0e580e90115 0x72e3f485e90512) (w 0x1b7e3bc83e70eb5 0x1b7c1f083ed0eb9 0x1bb64d684548dbf 0x13a42a088211351)) (q (w 0x1dfc29487628e43 0x32402d85c48e93 0xb0c17683d70396 0x171641f86b5109a) (w 0x1bb401089a107fa 0xfb448b475188aa 0x156c1f684ea8ed3 0x128425387410e66)))))) (q (q (q (w 0x1ce43a184190a82 0x1d4434a873d07fa 0x8429385230dda 0xb2c26e89088ddb) (w 0x17a421481ce8ea3 0x21c43f4828b05e6 0x2252214c0ed07fa 0x10a4198477987fa)) (q (w 0x1bb404e858f0ef2 0x128445b442988aa 0x1bb419a88dc8ddb 0x10042e246ed8942) (w 0x171622a84290b1e 0x454207809f08b9 0x1de62b880b30772 0x72c30a88c10302))) (q (w 0xc741f180b50992 0x1ce4399896f0e86 0x1b4439d84011376 0x1bb42e287410d2a) (w 0x10a401085270a4a 0xc0c09d08aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3791545930403808971259933186592145487289327622),(2,296760788041313190439944448717391366594693),(4,128657491853445),(8,128657491853459),(9,1053962173935091798),(10,1008895386771816544),(16,974873),(19,1523770),(27,10330573028832560971783),(28,1764762774112797123438590556241924),(29,1148550411634614487),(36,89464347826477860678475781),(42,3984960637417630015513),(43,9740205143287027277828),(44,1040434329870950557),(50,110512261234745),(55,15571017929),(56,8117436673481881297029),(62,14942214005766452543494),(68,102815948365981),(69,95668115996806),(73,99135754527523827993837585),(76,140199075184697),(78,126458200064119),(81,72846562326918765798097057),(82,1044950023857815697),(85,15237393441090730926099),(88,963874786412781720),(90,13134644795863148068905),(91,34155733486841473699840008),(95,139653613682728),(101,10470228117),(104,849262534061875136229701877801),(109,2150175607069896720337866078683142),(113,10256777031044749778962),(117,70730425507637967457575008),(119,9408879909722786177176),(120,118210252169363),(122,65289927250954462520598674),(123,963857191877664914),(124,963870386419851410),(128,99136972084698533400723524),(131,53198971810228306418278551),(135,105015911309436),(143,8302025745498272915603),(156,106390194929469984315006999),(160,12544182333623511449619),(163,842261651340263558),(165,132502493790265),(168,12282282143),(171,1148545462758285495),(172,12544200351321898524740),(174,1049406888602738713),(175,693275741697817783197606526996),(176,106390084321065884673318929),(178,1012664271464551554390421651462),(179,1947304459941199242945950717706246),(182,1013405584475791494),(189,688193),(192,963875885655851127),(196,65289890402514409291317380),(199,124825206662251983023669283),(200,819750800968704165),(202,72845344576067833320013958),(204,170159296017521807157260203128828180086788),(213,72845824204926198723444876),(217,3837319130832603258905),(222,10847144907794660253730),(224,93997782756548421425111076),(226,1148545463831879849),(228,693273020692386448246155976724),(230,819750800968704162),(231,1035923583082487970),(232,1035927981531652258),(236,8117346601489669456017),(238,89466672332408328712167432),(243,100065759690809),(252,1572948),(260,869297543762387078),(263,864791195355127833),(265,11544100901),(275,93696104703966974746763283),(278,767558489734897463723427012627),(280,8560081978854747472005),(283,1396172513494884393),(285,2080940),(287,864785694038827049),(292,1085464828586475654),(294,1085464828318040198),(302,1044962120566235305),(304,13208400238162756575270),(306,1523796),(310,140200686051504),(313,13208400238161817026598),(314,1044930232648343685),(322,1148547113099509926),(327,58337423101966889293914246),(329,100066832883737),(333,292186494105866025791576940582),(338,864791187838803993),(339,57733107761610763644657804),(340,58337570675921678262050950),(360,420603628787006256175701531918310716899334),(361,93696104717478324525588505),(362,193137991266184144307630505990),(378,140200014782623),(384,232759024658453856363122933785),(385,15906414724),(391,1531272257522393108),(392,179227241136199),(393,1603340847951454243),(395,13423386756),(396,15436792007),(402,1144037465621479582),(403,13691822212),(406,179226167279687),(407,179227241021511),(408,15436677319),(410,14362935495),(411,900808995714924616),(412,1008928926708973726),(417,963875885588340800),(419,9372026976513746198616),(421,127006881947814),(422,576945347717733838148653465745),(423,140203907670214),(427,3800421132487614603289),(429,1085485718971580441),(433,774708206148550700),(434,10920940896236622626824),(436,8560262138234951237764),(442,61963942288379895728021637),(443,3984960620922673635364),(444,37726371512884956802973384372658518878577282498566),(446,292180447927025247431390576660),(448,1008921229187940496),(449,756693807639068712),(450,8707655931444424056965),(451,1582206226354241226135316910358532),(456,1148541064644665463),(457,12396644407632368042000),(468,1004400035360940166),(469,1080987069898653840),(472,17046896759),(486,102816619552937),(488,1035927981128605736),(491,7010605016258240872572),(500,421996660355358394052522362193109764456468),(516,121510733267131),(518,999920078253678749),(520,12544222869320035377172),(523,544750141319921844904694808710),(530,2080833),(532,1008911881929556087),(534,1576312102422495262),(535,35666447872842963920035862),(541,2596457951153457591195980894863385),(542,1080995317913796782),(543,100616455266451),(546,3579060210200169750553),(548,1572893),(549,1535786853541117988),(552,2231322579063310946032723608133657),(554,2080960),(560,245139331487481008941919420420),(563,881516070650823141874752585748),(565,1148544360092328098),(567,15237235807957752774691),(570,779215655408902277),(571,463909248217456660),(572,1148546013588103383),(573,1148546013587841207),(574,8597223188624259342489),(575,8560329690579020873890),(577,132506252026009),(579,127005875314844),(585,34155954825252360077647892),(586,1603350194404778025),(593,9408924972109620912304),(594,1648378493627318318),(603,1603342497420738628),(604,8560194570494699405457),(606,130307900031163),(608,2535603291982183773509575847911444),(610,8486475169636829028505),(613,1022571721747150195846537592854),(621,1148535565676675191),(623,140202833797318),(624,108203030288100962167349295),(625,1648379043718709294),(626,12617996332616766644249),(629,2596457951153642036120371067502665),(633,846786653983331405525146026057),(634,1076457628526428294),(635,574464933466223613808103579733),(636,193140408490553001469529890820),(637,1144045712696983726),(639,106115422937254),(640,1387139474911297541),(641,1531270608053674009),(642,58034416793731346417614912),(643,17114194087),(644,139653681987788),(645,105565599539264),(649,1080973869248225305),(652,77077913380538559080308870),(653,14497276039),(660,13134617755571001303076),(666,65287639426795126636748836),(667,15385134061506068627506),(683,3837386678229071634454),(686,15637995689),(688,118209782292633),(689,14499438098204019703812),(690,140203907670238),(691,14647012050793696116740),(692,14610172612439680614406),(693,15089787958356128956422),(694,3449141),(695,3481897),(696,3514709),(697,3547417),(698,118761685221488),(700,187470423859220),(701,17114710079),(702,103367511405016791560798230),(703,3481929),(704,14794640053176776130566),(705,3481959),(706,12544321951810640846921),(707,3481969),(708,10293634499191645536262),(711,12886147191),(712,3514649),(713,3121509),(714,77077913200373681049804934),(715,3514697),(719,9408708769088655196294),(720,257508454977724304683071471636),(721,3547433),(722,3219755),(724,3416373),(725,5172611206156295420621191768121478),(728,3547445),(729,17113669727),(733,3547447),(734,16175005897),(735,139648849559684),(740,3547457),(741,3219821),(743,252563344724350988826827685894),(747,1035933479626268736),(748,3514711),(749,7971868421699069399618304646594596),(750,631417430230437543553942134918),(751,62870636635070971071570060),(752,71334740861516989100040349),(755,7969961814378463568008),(756,1148522920622030982),(758,104465886863513),(760,869292046204256390),(762,1148524019731210374),(763,729668911339962396),(764,140203907670175),(765,1927051767548320303795608844550148),(767,1035916984536039526),(771,3514721),(772,963859390498111574),(775,17114341559),(776,596757224787533725053115506864),(777,13171551798108588179548),(780,7416374830838089588870),(782,89070240825428),(783,487341179099910319049438164106234877755414),(785,864780198695960640),(786,729666712316706840),(787,7969714099905477402633),(788,13540261456164526620678),(793,89070240825468),(794,65893984305373307922112576),(795,302088502672506680650905305108),(796,20771398479256600583629474769317969924),(797,11437512784544570728470),(798,92369446019100),(799,7221379649562174636765574978633749),(800,774659271035265049),(802,869299743725060230),(803,62870636635070970534658181),(808,140200283398314),(812,1008859097988407321),(818,106114684526745),(819,77077913371518164545159302),(826,2924887),(829,1787965339372404740),(841,103366957998189880329822233),(844,986394433817075869),(846,129205167038618),(858,1573020),(859,104466155282579),(871,869290396399935622),(874,7010587004059828691102),(879,117661166739545),(896,8892253976570713374877),(899,1085473625283469366),(903,126458199982199),(908,837758600931737658),(909,1603340847951675433),(910,14647012052442963558404),(911,108203214755541699262816303),(912,1148550411701772441),(916,140203236270255),(917,107605761608463150032912404),(920,15237542086269867704358),(923,130870057148278909912268836),(931,1337626270510907428),(932,107603253283642731066105892),(933,13134590746619298521124),(934,1535758262614654996),(935,3763523139640452431888),(936,140195182403647),(938,421969742677092898114105378711087295365124),(940,8523364150336397279368),(944,1035937873444536375),(948,38690238449677045552816201),(949,95668115996756),(952,972861633695227913),(954,886442141503232741825787453510),(955,963880277191761945),(956,583961930555108515510170931591502291828757),(962,1035951073959796832),(967,1035951071812313184),(971,1080990368768385136),(977,131950053171265),(978,732925792372368185227601059861),(979,71333670855769177309012108),(980,8117553783565471350924),(981,2150158270771006118228631549427716),(982,3416405),(983,3481957),(984,1032480683002407275170045272084),(985,4612222008909210394644),(987,3383607),(988,3383655),(989,292185285143080864320627982356),(990,1148550409083945094),(992,1013431976647418013),(993,1603340847884705865),(994,11437512784544570728486),(995,140202632347720),(996,15571099801),(997,9408708769088655302790),(998,8707655931444088512657),(999,15571017881),(1000,8892199942721033724057),(1001,15237560108916392214578),(1002,126457260343401),(1004,2793781),(1006,13245176624473392693316),(1007,1785062519713513823463338049437704),(1008,46734143463449),(1010,103367511405016790554009622),(1011,104466155430061),(1012,1499271),(1014,871548477452536443167740338208),(1015,2548009),(1016,13171389648178554486852),(1018,3449189),(1019,7121222428107295981704),(1020,797230050293841964),(1023,140200686084250),(1024,3416421),(1026,128108607373352),(1027,869295345141883030),(1028,1914089222240485444),(1029,2924885),(1032,140203706032311),(1033,1013416029299327112),(1034,1715930838636183620),(1036,102763306745121806009704468),(1037,732894659211671279963491057700),(1038,8892375573760652378248),(1039,102816619421853),(1040,15570903193),(1041,12550619199),(1042,11543257132),(1043,1409089),(1044,792327569046592099615867600944),(1045,2810197),(1046,7010586999660439797894),(1047,106115422937238),(1048,12544200349122673451028),(1049,1044931881915932808),(1050,1148524020670529670),(1051,7121150361716091158664),(1052,13490266265),(1053,140200283398294),(1054,109962437599257),(1055,1573050),(1056,140202833797310),(1057,1148522920890466438),(1058,102816619552941),(1059,99135164218202670405853192),(1060,6899906537417474179206),(1061,3449173),(1062,1573036),(1063,1076487866035806344),(1064,725165861937872960),(1065,103367511432038939215175702),(1066,1582191373794443236556237485244420),(1067,1085497816955330684),(1068,1035923583283822759),(1069,105565330546729),(1070,1085473624947933318),(1071,8523265057397478129798),(1072,267426484172910318936398544964),(1073,869299193029795985),(1074,1053962173263904832),(1075,3383639),(1076,628940037776913479627451900052),(1077,732891635790277066021579030536),(1078,89464310932993562019962916),(1079,93695551328666912121307177),(1080,118209782268057),(1081,6383294111765882896529),(1082,93696104717478324525719593),(1083,8707786537483153735837),(1084,104465886945443),(1085,71334740861516989435388037),(1086,8892393607402762928297),(1087,105565331456057),(1088,12544182333624451366937),(1089,1387199398697910292),(1090,977399329524875328),(1091,12544222869869589766164),(1092,12544182334724164362260),(1093,881516070503177130040629690388),(1094,1531277205324767261),(1095,117659959001207),(1097,13134590746618426368036),(1098,972895730301067417),(1099,8117310574342186303621),(1100,14610298737421724516418),(1101,105563317280809),(1103,127006345191593),(1104,14462598659850004201478),(1106,869292046472691846),(1107,15436816583),(1108,869297543829512349),(1109,93694961032856553415655449),(1110,12282150951),(1111,1387139475246972948),(1112,169328482000916),(1113,130857387499686),(1114,12544339963460102823956),(1116,16175079625),(1117,12886425725),(1118,132505648423036),(1119,117659958960212),(1120,32644834493762917246771220),(1121,106114214789265),(1122,999917328266346633),(1123,11437512781245968597014),(1124,127008023060630),(1125,32644797411105990808772644),(1126,10920981429183494561800),(1128,16175005865),(1129,2941225),(1131,139652339515511),(1132,139653413257335),(1133,19608222541185615862841066156418711620),(1135,9408852906269715144851),(1137,1148548761897353430),(1138,103368729025234195102449734),(1139,13134550201577261793301),(1140,140200686051478),(1141,1148524020402356384),(1143,130307162087642),(1144,117660630564983),(1145,105564391800889),(1146,12483526781),(1147,129205368479917),(1148,12752183431),(1149,12544348973408069525529),(1150,140202565394622),(1151,12886392886),(1152,118210252169375),(1154,104466155413667),(1155,84628054328774576381829125),(1157,9408911461862038249687),(1158,68174620205081),(1159,1612345296145539113),(1160,13134550208724221894692),(1161,1148524020133920928),(1162,13208400242012188368934),(1164,15436611686),(1165,869295345007591558),(1166,13134644787615803744297),(1167,195720318345257),(1168,8560194570494699405465),(1169,9408852908468738457753),(1170,120409275457693),(1171,1148524019664003206),(1172,9408708772936878891142),(1173,12281241623),(1175,761199607497687089),(1176,1603343596932366372),(1178,963859941059395735),(1179,77077913376038259598622854),(1180,128657491853436),(1181,8707732492637753811089),(1182,2596457951153457591195981700079636),(1184,19608344260406572436250161416688418884),(1185,77076142267900561949171846),(1186,103367511432038939215175750),(1188,6899875013320668119180),(1189,1085473625820471456),(1190,126458199507063),(1191,132504104542368),(1192,2941239),(1193,72846340934460285912645768),(1194,1008923976489951328),(1195,1032535083446714748775090651156),(1196,10920981429183494561830),(1197,1148537216421052599),(1199,1085498367650930864),(1200,869297544165146778),(1201,14020102025498287956060),(1203,127006882062505),(1204,14564253849),(1206,9408924973208125759665),(1208,1080990366620901488),(1210,131956831232041),(1211,11437373172956122243097),(1212,767580859511283963824234233881),(1214,1080981570527879280),(1215,1603350194404778020),(1216,7969957324525483360392),(1217,140203907334319),(1218,140203907358895),(1219,963880283634851912),(1220,106115422937264),(1221,1523837),(1222,1035945575462133832),(1223,131952670539813),(1225,869299743993495686),(1226,869297544232042630),(1227,139650191007769),(1230,15101141161),(1231,126456051982420),(1232,12886147096),(1233,126456052023415),(1234,7379562367345815265305),(1235,126458199466068),(1239,139652338999399),(1241,139653413519479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2182644,get4 s2182644 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2182644 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd421980ed07b1 0x10a40c0858f0397 0x714077418188aa 0x20e412e40ef8952) (w 0x20b2077c0ef0952 0x272214c7e90bd2 0x94c0f6409d81de 0x15842c740ef80d6)) (q (w 0x27622a8181013a 0x606366853d0db5 0x23c42c784a70f9d 0xb0c4d14561813a) (w 0x2742b085c58bae 0x1d3c0ad82fe8ac3 0xcfc13e81b500a6 0x168c2cb8959119a))) (q (q (w 0xfb430b86150b92 0x90424f831d0a52 0x1e8c0fc838d033e 0x13f447f84710782) (w 0xb0c47886e30eca 0x107c49c427d90fe 0x210c491839d09de 0x21040bb845b0aa2)) (q (w 0xff413e87930866 0xacc01386850d6a 0x15d4161858f11e2 0x163c47883fd0586) (w 0x9f62b08455013a 0x7e21cec4090819 0x10263a1855b0ed2 0xdac20f84ef0011)))) (q (q (q (w 0x116c49185510c46 0x1cf4428843311be 0x213441f80590812 0x163c47883fd0d6a) (w 0x141c02c81cc8813 0x120435a884d107e 0x10243a084e90942 0x9f43998455013a)) (q (w 0x16604e85c50ac2 0x1aa213ec7610e09 0x8416188f10f9e 0x102602c84a9013a) (w 0x127e348853d0d41 0xd0a283c1730115 0x12a420486950f9e 0x16602c809d0042))) (q (q (w 0xd0e348853b0d49 0x16604e80590b89 0x1aaa04ec4370aa1 0x184c05a440987fa) (w 0x1b7c1a345618992 0x1de430a43478f2a 0xc741f180b51182 0x1d9c3c186e50992)) (q (w 0x149c29283470f1a 0x84355817f0f42 0x129c3f4885f0f3e 0x150424584a90942) (w 0xd1e01086ab11ae 0x11b42c7c80b0b09 0xc7420c819f093a 0x259c3b387830dca))))) (q (q (q (q (w 0x100420189690f2a 0x235c35587a1068e 0x1e921a3c0210a4a 0x30c2d186c902ea) (w 0xa5405a87b30c2e 0x122c38a87830dca 0x11f43cf87a10a82 0x150425484a10762)) (q (w 0x841a38409068e 0xec623d8540868f 0x841a3860f093d 0x1a9c2ad84ea8813) (w 0x1a8c34d84e90832 0xf7c1fa83f91216 0x149c29185410d52 0x1b3c183449f8d3e))) (q (q (w 0xb24013868b05ba 0x14fc394851b0576 0x84204849f0d52 0x1f241c84409868e) (w 0xd1a24fc409068e 0xb7401343918722 0xd122e2c2bb060e 0x60c2e245c98712)) (q (w 0xd1c1d8888f0722 0x136c1a343918812 0xee420c895489b7 0xc7405a86150ae2) (w 0x25f44c388bf0302 0xf7c20084db08f6 0x12a425084a70722 0x1024293849f0916)))) (q (q (q (w 0x5d408a40b5868e 0x223405980470d8e 0x165c2b888b1068a 0x11b430b86150b62) (w 0xfb41c6831d033e 0x1e4c3b286e30e26 0xec429287810aea 0x129c254848b068e)) (q (w 0x102405a83fd0a82 0xe462ad85608303 0x1d7c3b188050832 0x128424585230eb6) (w 0x5d435e447b894e 0x10241a382c90b8a 0x156c3b4449f8302 0x17140ba86c089b7))) (q (q (w 0x1c3436e88b10186 0x11a430b85b109b6 0x122c1d885250992 0x11ec24f831d0952) (w 0x2d41fe85410302 0x163a1d8c3470812 0x263c3c887490832 0x11ec24f83b10dc2)) (q (w 0x129c25084a90302 0x102405a83fd0a82 0x2d41fe854108f2 0xcc205ac3470812) (w 0xa2c44a8645069a 0xff407685410fd2 0x60635589b311b2 0x8405a83430c1e)))))) (q (q (q (q (q (w 0x10f44b6830a8687 0xce4045836102fe 0x155407680e90466 0x1fa414588110512) (w 0xe444b8423385c6 0x148c41c84ab07a2 0x67c29443478916 0x17ac25687af07a2)) (q (w 0x9f426d858512e2 0x1e3c4d18419068e 0x6042a08233133e 0x8ce1a18021016a) (w 0x136c185885d0f2d 0x2534020810901d2 0x100c4c6870f0516 0x269c38782e307fa))) (q (q (w 0xff43c280210302 0x16411980b50686 0x1c03481888467 0x73c04583a306be) (w 0x8a407484b3087a 0x204414481e30a32 0x72c48987e90516 0x10040c187c905c6)) (q (w 0x116c1a4833080d3 0x1a4387843309be 0x8cc20087c90306 0x8405a81810686) (w 0x5bc045402180b2 0xf4c2ac405982fe 0x71c14781ea80d3 0x60621c808a816b)))) (q (q (q (w 0x15520c4c3a50945 0x32430441818302 0x32431941cb818e 0x18fc44341e3818e) (w 0x8ce18e88010f5a 0x173a13ec2c30dc5 0x8ac0e7434386f6 0xaaa1a3c2910556)) (q (w 0x22a0c9c2910326 0xa46005811b10e6 0x1ae21a4c03f0c31 0x64c1a3434d8656) (w 0xd1e0b4812e8327 0xaac144822b10b1 0x34618e80d08457 0x117c18e87f108d9))) (q (q (w 0x5a60b4850686f7 0x22a1c8c2c10d7d 0x69c0f2824504a6 0xecc05483c8834f) (w 0x117c248891c8153 0xd1e08c834683cb 0x2072088c03f0221 0xc7437743b1895a)) (q (w 0xf46190846c8767 0xf4e2f5852b1011 0x592204c0c90a09 0x6dc130415b82b6) (w 0x6860d083d082cb 0xf461b4803106a9 0x4223cc1b71229 0x482008c11b0d3a))))) (q (q (q (q (w 0x48615582b1029a 0x126c2a685930e35 0x9144a4414d8992 0x50605c814088f7) (w 0xefa24fc0c50a01 0x314190849f0fb2 0x6f60c581bc877f 0x21ba197c5cd065d)) (q (w 0xcbc2be41c18382 0x128e2d48956865f 0x1f3226dc4a904b9 0xca280c84904b6) (w 0x123c3dd450586e2 0xeb41f184f28a0f 0x1ee4456827289e7 0x93425c808a84e7))) (q (q (w 0x108400844b9895e 0x1d40a34519883e 0x249449c41478262 0x14960b681328a47) (w 0x2222293c05b014d 0x1eb4000452987c6 0x22e412e40018b52 0x2394139425d895a)) (q (w 0x1794139c32b10ce 0x20fa2b0c3ad1112 0x843e2458585f2 0x164e010863a8b1f) (w 0x9822e6c3f51179 0xf41a142618a72 0x13ce29c84f28687 0x141a217c021085d)))) (q (q (q (w 0x125c2ab45078a72 0xdde0cf83768aaf 0x5920d3c00d034d 0x124423c41658a7a) (w 0xdf6010837c88f3 0xa6a2e7c08910d1 0xff423e429b891e 0xc5618a846088fb)) (q (w 0x11e2002c0810009 0x14e414d44618a76 0xdee247837a8537 0x12119c3ed0465) (w 0x1adc2ff400586ba 0xe6c26b85e088f3 0x175e3f288aa8737 0x175a2f0c4d70a41))) (q (q (w 0x175e06e87b710ce 0x21522f4c07b0a49 0x9fc14081bb0372 0x2c00186248373) (w 0x56620a81588503 0x4d22ffc0890bfd 0x6642344135828e 0x51e0ac831508da)) (q (w 0x185a0acc1f108dd 0x12440f2819d0e6e 0x93425685208333 0x1adc07b883a83cb) (w 0x11be10180a683e3 0x184e294882b09e5 0x21da09dc13b0391 0x17436a81a90a0a))))))) (q (q (q (q (q (q (w 0x96c2f0405d80ea 0xdb432341c9873e 0x1de03b86d5070a 0xef4296853106f1) (w 0x11343f684f9003a 0x1044081830f085a 0x1e4a00ec5810bfa 0x1e4a187c78b1082)) (q (w 0xeea1bcc6c70842 0x8bc21e43af875e 0x90400e422f897e 0x16442d380c10542) (w 0x58c2d786070ae2 0xe7c0028876803b 0x22c49288570492 0xab408c82ab03e6))) (q (q (w 0x1d941918758873f 0xeee22687ed0712 0x1fb4196847709f1 0x1e6421e8559084e) (w 0xf5c00b81f703e6 0x1a0c046856b0ba2 0xef6187879d0ee6 0x10b413c87d90821)) (q (w 0x99c1de83bb0336 0x2342b5860107ae 0x1e2c3ce87730d06 0x22ba1ddc047061e) (w 0x182c2d883bd8336 0x3f408188550776 0x1c4c3a987730182 0xeee04683d7002e)))) (q (q (q (w 0x2ac2d483bd0ac5 0x1a0c060858b0b1a 0x2ae00b87130ea6 0x30407e80dd0775) (w 0xf9418743bb8e26 0x2ac1dd43bd87de 0x1c4c16682cf1142 0xef43b986830542)) (q (w 0xe7c08b82fb05fa 0xf5c49281f71272 0xaac0f9808b011a 0xb2c1568119109a) (w 0x1a1417c86b5107e 0x49402e40ab8586 0x1a40c9405d80ee 0xfe43ac8351087a))) (q (q (w 0x494237887a80d3 0xc8c0028033025a 0x17441e805f0732 0x1e449c808b0156) (w 0xf5c0fb81f30232 0x213449282ab055a 0xb2c17c86b5107e 0xb0c3d082c30d0a)) (q (w 0x2ae176828880ef 0x45e4378951121d 0x12e028804b0371 0x175a096c06b06a5) (w 0x11426f41938a7a 0xbee1d2887c859f 0x260a17ec0bd1031 0xd021ddc08b1086))))) (q (q (q (q (w 0x137423043418ba6 0x1534295874a877b 0x113621887c0885b 0x1adc00882ef0bd1) (w 0x22a237c11b0a32 0x10843238459086a 0x8540fb84d906da 0x1e423d816d041a)) (q (w 0x10dc00844598352 0x127c38e44bf87ba 0x8f400e8569115e 0xdf406a80d904ce) (w 0x58c1f780c100ee 0x1fb40c585fa803b 0x181c2c788af0822 0x171c3db85a90f5a))) (q (q (w 0x24e20c5c5c10b86 0x23dc1eb82ad00ba 0xbb4424881f124a 0xc8c034405d8d0a) (w 0x5b422d40698732 0x5b61fc83a30866 0x23400e818b1051 0x1e743d180d901aa)) (q (w 0x464380837d0116 0x7cc0fb81631272 0xab400b81a903de 0xf5c155830f124a) (w 0x1d4c3b9807701f6 0x1c4c06086830d0a 0x209c16086c700ba 0x5e1f882c30b0a)))) (q (q (q (w 0xcc406984bf0c65 0x58c49b837d04ea 0x12b43c981c90aea 0x22434284fd0b9a) (w 0x1164237863281ab 0x22434284330f82 0x200400084668317 0x2152000c0c10f5a)) (q (w 0x241c11e801d031a 0x16d42c688290b1e 0x1e8c1be80010b86 0x12640c5879302c6) (w 0x23412980d50f3a 0xfc418e80171086 0x1dcc03b80fb0eca 0x30434186850ea6))) (q (q (w 0x1b1c02e871304ce 0xb0c2c288270582 0x3bc04540018782 0xab40d481f30232) (w 0x5e34283d70556 0x15d4190848d1115 0x1edc2b887af0372 0x169c2d785ad0f32)) (q (w 0xf441f788af0666 0x1ac0778793032e 0xbbc421816d011a 0x425883f9002e) (w 0x1a143a9877300ee 0x1c4c13380c10042 0x209c16086c700ba 0x1772000c2c30b0a)))))) (q (q (q (q (q (w 0x1d9420782ef07fe 0x1e4c28188310aaa 0x16d421381630f5a 0x374455830106fa) (w 0x43c583ad07ca 0x1dc02e871304ce 0x1b1c34288270b0a 0x616180c10582)) (q (w 0x1243aa804f1199 0x90424d87b70ade 0x22c43ce85a70b5a 0x1dcc38985bd04ce) (w 0x1a200bc0210ea6 0xf5c291805f073e 0xbb4422884911ee 0x161403b83f9002e))) (q (q (w 0xb043638685104e 0x9f448687650182 0x13da00ec2c30002 0x1dc07d80170a7e) (w 0x9f448687650182 0xb0c00e878b0002 0xbb440f81f08003 0xb0c363801d0002)) (q (w 0xa8407d85850582 0x69438e4001884a 0x109c26e8450802f 0x187a00ec5530aaa) (w 0x16dc2dc85830bb2 0x176000817a8093 0x174a02fc8fd0f51 0x18a427140698e62)))) (q (q (q (w 0xac097406b86fe 0x104088402b805a 0x3560df81a680ef 0x2132077c41f0a49) (w 0x53c43283bb0392 0x155433582ad0816 0x4462a9851709ce 0x25820b1c14b11e5)) (q (w 0x8420b6c6cf03e6 0x12f20bdc1f70552 0xb643f3418b9326 0x7ac12a81ac831b) (w 0xe9428f41a783d2 0xaac117855283df 0x150c263854c83e3 0x8f640a854c845f))) (q (q (w 0x83e10782a50da1 0xa860fd87f90709 0x150425084ab0989 0x41441d42a587fa) (w 0x1402082c4550a82 0x115433582ed0222 0x128423541118196 0x44422a81050156)) (q (w 0x1c1d882bb0e2e 0x4463a0802d0046 0x1cea180c0c90d69 0x150422287e1110a) (w 0xec434a87030da2 0x2694368430f8e82 0x1a5418784ad0956 0xb43a081110602))))) (q (q (q (q (w 0x1d0c39c884d0046 0xc0625589528223 0x128439d85350e7d 0x1f8434a87c9054a) (w 0x1d0446886d1033e 0xc061ff8300861f 0x1354004811d01dd 0x1b44150870108f6)) (q (w 0x32434a87390fc2 0x19ac426883f0d6a 0xc043998029005a 0x8c01781110e7a) (w 0x97439f40098e82 0x109c0f9861305ee 0x1034158873b02aa 0x4408f844d124a))) (q (q (w 0x20fc42685190736 0x32c3f080af0da2 0x1a540598741019a 0xcec00483170e72) (w 0x100418787388053 0x21ac19e846c805f 0x12740cf845f08ee 0x22c42d687af0ade)) (q (w 0x1cec01d874481df 0x3bc39f87390a52 0x21fc45885af0ae2 0x120c368802f0e06) (w 0xa605987410052 0x6bc2a982cb0b1d 0x1edc3a284e90902 0x22c439f85a70942)))) (q (q (q (w 0x1c0c3a086d101de 0x12b43908454805f 0x4461a787408077 0x213208fc5650e81) (w 0x14744af886509aa 0x27408f8439049a 0x19ac2748111066a 0x2cc01784ad0676)) (q (w 0xf2a04ec7450e82 0x219c0c984cb0ea2 0x152431b411181ba 0x1ce43a1831d1182) (w 0xa439e80b307ce 0x47e247845f04ce 0x130c15888770c69 0x1f0c41f884d032e))) (q (q (w 0x17ac2d887af04f2 0x1d0c20c88870bde 0x10e421b824d04ce 0x32c05680af07ba) (w 0x1cec3e78739019a 0x1cfc1988745023e 0x19ac01784ad013a 0xcec00480b30e82)) (q (w 0xbe38180290e7a 0x1d14056883b107d 0x1d041528009019a 0x1b4208fc02f013b) (w 0x1a5420287e111a2 0x55639c833b0e82 0x4140c9c50b0e85 0x1caa082c741095a)))))))) (q (q (q (q (q (q (q (w 0x414368849d033e 0x17ac2d887af02aa 0x47c39d85290bde 0x2cc0178739063a) (w 0x14d439d402f8052 0x21fc44d819f013a 0x1284368873f0e72 0x1d040178541095a)) (q (w 0x117c2478774813b 0x1cfc3dc86130656 0xff449b85e50e76 0x840b18745110e) (w 0x19ac29f87430832 0x1ce43a0873d0676 0x2cc014802f013a 0xb2c17689788053))) (q (q (w 0x17943db81930aaa 0x27647d8742805f 0x1d1439c873d005e 0x1ce404e873c820b) (w 0xaec41d8716813b 0x219c27287030e86 0x414213809d0bca 0x3340b18745015a)) (q (w 0xfe439c86950e76 0x1ccc004840307fe 0x12ac2a087410052 0x263a080290e66) (w 0x3f409d821f02cd 0x1edc2b989770506 0x1f7c2f285ef00a2 0x1cd41d6852901ba)))) (q (q (q (w 0xc741f880c10cd2 0xab2014c2670042 0x210c1dd8555029e 0x108c08e812e80a3) (w 0x5cc0ec81c900ea 0x20fc35a884d00a2 0x115400487410cd6 0x17c2a7851e813b)) (q (w 0x1d41d2802f0672 0x14447d808104b6 0x20fc35a884d0e86 0x1d1434a873d0e76) (w 0x100c1ff83f90e72 0x150400487410cd6 0x2741e084048013 0x1f8439c40518a82))) (q (q (w 0x144200805f8d2a 0x17a028c7330a82 0x1504028873b07fa 0xdea004c0090e66) (w 0x172429040518832 0x1ccc255800880bf 0x76a04ec7e10e82 0x168c45782830ee2)) (q (w 0x41613385b10b76 0x1d04037c4ab00dd 0x68c3fc81ec823f 0x264479414f832e) (w 0x21fc0db810482ab 0xa941fe86170e06 0x1f840cf869508da 0xc74368849d0042))))) (q (q (q (q (w 0x1152082c45f0e72 0x64e250866b126e 0x1d1434a81550139 0x150439c81931042) (w 0x27636887410942 0x12ac41081630011 0x1420aac6d10e82 0x1cec3a183ad033e)) (q (w 0x1f24152873d0e72 0x1d04004887f02c6 0xf7c04e873f0da2 0x1a52004c7330a7e) (w 0x1cec39c87e10a6a 0x1ccc0048105033e 0x27439f86d10e82 0x20ec381400982aa))) (q (q (w 0x214c272871701a6 0xbc43384270576 0x1d143a188fb0bca 0x52c39c873d0042) (w 0xf7c45c88210d2a 0x1d0400484ad0a82 0x11042248028805f 0x3ec1078739080a)) (q (w 0x1d0400484ad0a82 0x1cec381802f0e66 0x53c2bf81008053 0x123c1dc837b0bd6) (w 0x1d0c1958419063a 0x1ce439e873f075a 0x15041ef84010076 0x1ccc3a08009095a)))) (q (q (q (w 0x3042b0403b805e 0xa44b387390e7e 0xcd4010803b0d2a 0xf7c39d802f0e66) (w 0x1d0400484ad0a82 0x1fe4023805e8053 0x11b426184d1029e 0x1ebc247845f0f86)) (q (w 0x24dc2f5873f0afe 0xc7420c8745110e 0x1a5439e87430182 0xff41fa87330e72) (w 0x15041ef8029023e 0x1d043358009095a 0x12743a3886a8013 0x20ea014c45f063a))) (q (q (w 0x7540de402f81da 0x19ac16186848077 0x9fc09f80e280a3 0xa54077405f8506) (w 0x38e2558820813b 0xc2a077c32b022d 0xa2c08480e910ba 0x162080c8f90a82)) (q (w 0x4044b68913130a 0x264a082c2e311f2 0x47e186830502fe 0x52e17180e50515) (w 0xea073c0e707b5 0x13e403e832b0b32 0x87c1f4801b011e 0x9e407f80fd0276)))))) (q (q (q (q (q (w 0x15cc4bb82830afa 0x17bc3db88670b62 0x30413380210bca 0x35c197401b81ba) (w 0xf5421b84548077 0x1e408d862280fb 0x102404481370262 0x35e41f884d0112)) (q (w 0x60c085884f0145 0x1f44431830b0116 0x4ca051c25f0b56 0xb842f8410b82da) (w 0xc12098c30d060e 0x104c2a6414f849e 0x49c10841558a8a 0x58e367816d03e6))) (q (q (w 0x1d403c899308f1 0x60641a81808327 0xc1c18682631325 0x1b3c4c9814e837b) (w 0xaaa0a7c1bd02f2 0x3242ff41bd85ae 0x1c9c37c86c3018e 0x1e6415d82c70592)) (q (w 0xc1c12b89928393 0x4940b641d5861a 0xb41538308824b 0x46409580cd114a) (w 0x2be0658125015e 0x1e44c986b70199 0x1be4057810b00ea 0x19f415d82c70e4e)))) (q (q (q (w 0x1a94000873f0196 0x2be3cc877d0392 0x201a065c3fb0bcd 0x10a2066c0590212) (w 0x19f40c9410980ce 0x22944ca412b8112 0x42c09b814302f2 0x1b0c39386f90256)) (q (w 0x246416482bb058e 0x2be3cc80af0cfa 0x1be40ea812902d9 0xaec16386c30e4e) (w 0x2bc33e89190592 0x15c445a40af8f32 0x193430a842c8257 0x32c40380588327))) (q (q (w 0x13ea065c06d01da 0x1fa433141c9846a 0x236c2d98940841f 0x4340ba85f68423) (w 0xeba11ac0b30186 0x1141a7424d882a 0x97c25681ea849f 0x93c05783570cba)) (q (w 0xa0433880010cd6 0x2c20083ff0c3a 0x10c01f800d0006 0x93e1678677041e) (w 0x19c41ab88d10cb9 0x10440988b90502 0x144107803f001a 0x19dc127834f015e))))) (q (q (q (q (w 0x69a127c045059e 0xfc0068003095a 0x66434241a78086 0xa7411c82590cc2) (w 0x38c1cb82810a42 0x2bc0db800d0956 0x19741078045069e 0x1f8430e4199834e)) (q (w 0x69c32e828104af 0x2c02881990ce2 0x27212dc00d0006 0xc020800b046a) (w 0x1874107803f001a 0x1440cc867104b6 0x69c32e834f015e 0x11400680030016))) (q (q (w 0x121433e41998d12 0x122c0228043092e 0x1fc3f0876a84b7 0x154a12ec087010a) (w 0xfe41ed427f85ba 0x52150c0450082 0xc00582a7888a 0x19c41508677001a)) (q (w 0x6ca158c20f04ba 0xffc1ca89810636 0xa8433b82b107ca 0x126c12e8671007e) (w 0x1fc3b581990d02 0x238a150c087010a 0x13aa158c43d07fa 0xf842ad84190a8e)))) (q (q (q (w 0xb7438c8685075a 0x18740cc86810aaa 0x34001800b002a 0xd7404283390cee) (w 0xb86020803f1026 0x44c03b8175019d 0xfc00180410016 0xff417086708603)) (q (w 0xa8432a83010806 0x16fa150c0510d12 0x5dc06742e18aa2 0x432a811300ee) (w 0xc30e803f0082 0x124a03bc00d0016 0x19c425480af0182 0x204c4ce85410502))) (q (q (w 0xfc02080770cd6 0x3400580030c3a 0x30400d8528819f 0x19c4140830f852e) (w 0x33c1ef83ff0802 0x34001800b0c3a 0x19dc1078673006a 0xa8432e81990d02)) (q (w 0xc5c1678688862f 0xd142bd804a862f 0x183430a87b70b2e 0x2641f7866d0ce6) (w 0xc5c00a838d01f6 0x197424c861d063a 0x2bc29d86810542 0x10f413f871904de))))))) (q (q (q (q (q (q (w 0x1a24043835f0332 0x83c00680030016 0x65c3fb83628097 0x12c3e1846d099a) (w 0x10c01f80af08be 0x2c001861d063a 0xa8432e8499001a 0xd2a025c1990d02)) (q (w 0xda2191c0450086 0xfc00184b107f2 0xff4180432f808a 0xcbc338804b0caa) (w 0x12e150865d0646 0x25fc0cb892f0a29 0xfc088860d0c5a 0x2bc107853d0086))) (q (q (w 0x1542088c4c90646 0x21c3448323087a 0xa8432e819906be 0xd74042804b0672) (w 0xc0d6404b862e 0x7ac12881e9001a 0x1420ccc043007e 0xc8c158404b8096)) (q (w 0xd7c1ae80870602 0x6b63448051034e 0x11401f840306a1 0x7a6025836d06e2) (w 0x1954150c30100a1 0x67422583b88563 0x1a143308419063a 0x96c02584c309ae)))) (q (q (q (w 0xf4c1dc419d87da 0xfb42ad841909d6 0x130c3428317863a 0x674340825b0096) (w 0x19dc0f48671075a 0x197430e82b107fa 0x2c00a8655035a 0x24f20cec00d0006)) (q (w 0x156c18b852d0182 0x1a1418e84990986 0xc00580150096 0x19720d6c19d001a) (w 0x6b434081a70fc2 0x264088419d833a 0xd5c195865d0b7e 0x83c00680030016))) (q (q (w 0x156c1c683f301f6 0x6743b540998932 0x446043808500fe 0x129c19c843d05c1) (w 0xd441a983f90956 0xc00581110ce2 0x214022803f001a 0xdc41af835d010e)) (q (w 0xd42088c04b06da 0xdc4022803f07fe 0x12e088804b06da 0xa04025825d0ce1) (w 0x34020803f1026 0x33c33b419d8222 0x67432e80cf8a36 0x1dc311419d8222))))) (q (q (q (q (w 0xc0058681033a 0x19da03bc111001a 0xfd4140861d061e 0x2c03b83df0802) (w 0x19cc01a800d0006 0x12c3388111041e 0x12c12786888097 0x1284057404b8222)) (q (w 0x446238833080ef 0x2ba0cec4710631 0x121405741ad89d2 0x93e24480ae83d3) (w 0x10f20e8c47103a1 0x11c40e7425b88e2 0x97625380ae839f 0x16aa140c4a9015d))) (q (q (w 0x11c425942b188e2 0x71e0e380ae85c3 0x2ba187c4ef015d 0xccc057431989e2) (w 0xcbe46480ae8647 0x2ba0e2c1c5015d 0x11fc057433190be 0xcf61a780ae8667)) (q (w 0x2ba1a2c5f9015d 0x199c057434b92ce 0xd4e23888a6869f 0x2ba1abc487015d) (w 0x1ca40574363926e 0xdf6238897486e3 0x2ba1bfc4db015d 0x2d405743859166)))) (q (q (q (w 0xe5623e80ae816b 0x2ba142c285015d 0x11c43ea41898312 0x8ae238822a872f) (w 0x7c2057c89f015d 0x11c405141f188e2 0x72623881c88147 0x9720d3c1a70d01)) (q (w 0x1dac1b4842f036e 0xb3c30480dd033e 0x21c042807f008a 0x204c3128383041e) (w 0xc020803f00a2 0x2c2df800d0016 0xcda167c003001a 0x18941c182cf04ae))) (q (q (w 0x10401f80511026 0x95e006800b0006 0x69a167c51b0c11 0x140a067c257019e) (w 0x19cc01a82970036 0x18241d683df041e 0x1dac1ff833707ea 0x189403f8087010a)) (q (w 0x2c00180cf0802 0x12ac1d54035801a 0xfc2a080cf86a2 0xd4025807f008a) (w 0xe0c01a82a684af 0x21c042876b041e 0x34001800b00fe 0xfe40678368854f)))))) (q (q (q (q (q (w 0xfc19387e1066e 0xe0c01a804b008a 0x1fc04380850ed6 0x2c00182a70c12) (w 0xc9c12b40cf801a 0x12e02580030806 0x2c11a85790a51 0xfc00680030082)) (q (w 0xc041fe8609041e 0x2143b5804b066e 0xc005807f010e 0x33c3128383001a) (w 0x14400680030016 0x10c14081e8807f 0x142020c03f008a 0x16fa021c03f0332))) (q (q (w 0xcac18e83ad0422 0xf7c1fe86090ed6 0x21c042807f0542 0x117c245820f0a76) (w 0x12c419b838d0082 0x5401f81a70086 0x34001800b006a 0x12e29f8042808b)) (q (w 0x12c3198099059d 0x12c419b80450c4a 0xfc0d380410086 0xc0068035002a) (w 0x14c411e40038016 0xc7426483170a5a 0x2e20c855b0932 0x4b2006c0f507b5)))) (q (q (q (w 0x57a01ac4af074a 0x1c1c388403f8176 0x22a020c7030d62 0x8543d381f3000a) (w 0x46409488a506ea 0xc1b5837300f2 0x116001808a8087 0x264a025c0030561)) (q (w 0xc42440518006 0x21600187ca80ff 0x2172043c0030751 0xc27a408b8006) (w 0x2ee00182488133 0x1652067c0031059 0xc41a40f58006 0x57e0018842825b))) (q (q (w 0xaa20ccc0030c89 0xc45241a78006 0x8460018330841f 0x1b3a11ac0031235) (w 0xc494423d8006 0x95e001834e8493 0x250a150c0030be9 0xc2cf42a78006)) (q (w 0xac600183628553 0x1ef2147c003051d 0xc49342cf8006 0xc5e00185f08603) (w 0x652104c0030411 0xc05a41958006 0x1660018058816b 0x12e2193c003082d))))) (q (q (q (q (w 0xc0f243318006 0x4d6001813483cb 0x5a208fc003023d 0xc0b641698006) (w 0x62e001818a82db 0x28a0bdc00302f5 0xc08540a38006 0x58e00181628217)) (q (w 0x53a0c0c0030301 0xc0ea414f8006 0x496001812483ab 0x32a066c0030199) (w 0xc09840cb8006 0x1c6038818a8007 0x3c0fa80890241 0x47c0b7820e8243))) (q (q (w 0x13c2b5413183aa 0x15bc2e8871f06ca 0x169c2d6832d0f72 0x11dc2d080dd01b2) (w 0x84060842f115e 0x6dc22f829504ce 0x864048838681b3 0x8dc09f886d06ca)) (q (w 0xa5413380210506 0x15243ce416f836e 0x200448f88e70fa6 0x16dc0b7859b0b3a) (w 0x263c010876f0cfe 0x1b841be845f04ce 0x172c269418b818a 0x14dc02b85490aee)))) (q (q (q (w 0x2442da84b506ce 0x11b4473846103fa 0x21b41b2816f123e 0x62c2b787af0b06) (w 0x263c010876f0cfe 0xdf422f829504ce 0x15e06286e1036e 0x4fc10c858900bd)) (q (w 0x168c11b816510da 0x183430b87b70f72 0xc74014846d00a6 0xa5413380210aae) (w 0x2e402b81b708be 0xdf44c7876f0cfe 0x6840b740538dc2 0x16b43db856f0f5e))) (q (q (w 0x14c457809d0b4e 0xa544c7876f0cfe 0x14e370837d08be 0xdf402987e101b1) (w 0x263c370876f0cfe 0x514050804480a7 0xb5c4c48307044a 0x15f433a87c280af)) (q (w 0x206a02fc32b0a72 0x2460db886f0fde 0xc2a050c12d0aa9 0x14415640c58332) (w 0x25c04f85de828b 0xb7c0cc883300b2 0x25e0df8879051e 0x9a073c32301cd))))))))) (q (q (q (q (q (q (q (q (w 0x464085418b829e 0x7d60d3820f0402 0x1bda0fec2dd0f29 0xcf2112c793058e) (w 0x22c12b423788be 0xc140bf812c84af 0x2484051428f859e 0x46402240a384be)) (q (w 0xb7e0e78288859f 0x1e4a072c0e51075 0xc043ca432d8586 0xcb439e822504a2) (w 0x9440fe8304869f 0x7f6196873d044a 0xd3c36082bd0f25 0x1e4a0fec1fd0e4a))) (q (q (w 0xb243c942bd8576 0x70c0838806865b 0x914022410780b2 0xb24360424584a6) (w 0xccc007800c869f 0x5ec075400d8646 0x1c92075c225025e 0x1cf436082bd029e)) (q (w 0xcb43bd86a30002 0x89412c8664829f 0xb0c39e43518d82 0x53c1a8879306c7) (w 0xb64182414f865a 0x7540b5823d041e 0x54477889685b3 0x82c157811b023a)))) (q (q (q (w 0xaf43928089040e 0x7fc0d3420b844a 0xac02180ea83ff 0x7fc03c8163026e) (w 0xdc2015c225005a 0x1c34351865901b2 0x82c3288851047a 0x65c24d802b040e)) (q (w 0x7f436e876d0cf2 0xbe40a787910ef6 0xb7448286b7002a 0xaf43928795044a) (w 0x8f410789488057 0x69c10640eb82d6 0x3ac10188ea829f 0x5403c802b029e))) (q (q (w 0x1e5416e89050d6e 0x69e15e8725044a 0x24ec02281190ffd 0xac0a781f3034e) (w 0x241435b801500f2 0x1c943ca822505ba 0xd8c3c9834f057a 0xb6437840158f26)) (q (w 0xaec16386bb004e 0xae16187350592 0x1dc19e89690a81 0xae0158772834f) (w 0x320fec3ff0029 0x7a2006c25d07f2 0x13b413f41e98646 0x5207ac0f5047a))))) (q (q (q (q (w 0xfd400a417d82fa 0x81e20080148407 0x520bbc1770029 0x10cc00a420b8842) (w 0xaf62188014844b 0x5216cc4350029 0xe8c00a432d8742 0xd461d38014869f)) (q (w 0x521b1c4530029 0x60c00a436787ee 0xda620f80148307 0x520b8c1710029) (w 0x117400a4185830a 0xe0e22b801486fb 0xce200ac45b0029 0x110419243398882))) (q (q (w 0xe062208380864b 0x108a1c3c4410809 0x11040c343998882 0xe6e14b8976830f) (w 0x242073c3fb01cd 0x13240c940918532 0x6e14b801a8327 0x3620dcc53b0371)) (q (w 0x14e413940d98922 0xa5e112855084e7 0x561a781850029 0xa6634780010dd5) (w 0x34c04a81dd0519 0x15cc02780ff0206 0x1d4028404f8b46 0x40e0158638812b)))) (q (q (q (w 0x22620eec02b0ad1 0xac168439f8056 0xe8601588a085a3 0x176a1d1c02b0ad5) (w 0xac3aa43a78056 0x59e01581668753 0xb5201cc02b0071 0xac0ad42d58056)) (q (w 0xc56015831482b7 0x1eaa0dcc02b0371 0xac0a343ab8056 0x6e015801a828f) (w 0x5ba06cc02b01b1 0x23c0b3402b8056 0x15e02b882e811f 0x59e0fe82030669))) (q (q (w 0x754182818500a1 0x100c12e835882df 0xd66103854083ab 0x244a1d7c2250aa9) (w 0x3d435e43bb92da 0x9963c082650592 0x1e0a0e7c935039d 0xd8c062426584ca)) (q (w 0xb5c07c40c586a2 0x43408a8367060e 0x5c40c2804481f3 0xd741b084d882e3) (w 0x12c40fe854086bb 0x75c469826086c7 0xd9e09d82d483af 0xf2e112820307a9)))))) (q (q (q (q (q (w 0x32606480c70b7d 0xa0a196c32d0c21 0xa0e13383650c4e 0x10ea1e9c021118d) (w 0x67c26481930256 0xa8c1f784190182 0x14bc3a688b48257 0xfbc20c80c10876)) (q (w 0xf7635b85be87b7 0xf9e044821500f2 0x224097802d07b9 0x46c02185be87bb) (w 0x249428440438112 0x7fc0b183dc87d3 0x474021850882c7 0xabc10281628087))) (q (q (w 0x221c3b341638086 0x101c1ec83f9040b 0x8121ecc40f06d2 0xdac19280a7118a) (w 0x1e341ec85090416 0x16bc3db85710736 0x1aac4cb88af0b4e 0xb42df80c7015a)) (q (w 0x1d438a812f0166 0xb2c02882db05ae 0x2240cb81ff02c6 0x10c0b68783081e) (w 0x58e2ad812a815b 0x1b9412c879f0416 0x24ec02883e704a2 0x4bc06486ab07d2)))) (q (q (q (w 0x1441f382af0402 0x1e8404480ad1276 0x2b6021816d0f06 0x23425185b50751) (w 0x1b941658051033e 0xd741df894f1296 0x1c5413380210eae 0x1aac1f789970d32)) (q (w 0x103c04480b30192 0xda4021816d0f06 0x2b41b985090d32 0xe7404a812e80a3) (w 0xdcc284840700a2 0x10e021816d015a 0x1e842ad812b0f05 0x6540d4879f0dca))) (q (q (w 0x7cc07585bf0a12 0x49c355811b023a 0x5b40be8143047a 0x10c04485cf02ea) (w 0xdb4053804480a3 0xdd4011821503e6 0x46c08c85bf005a 0x8e044807b0266)) (q (w 0x47408580750289 0x14409280230a12 0x1c2011c04303ea 0x1e40a7817b005a) (w 0xd8400885bf03ee 0x10e044802306be 0x642028c12902d9 0x1d9c06c8385031a))))) (q (q (q (q (w 0x6f438a86870fc2 0x1b940bd81970976 0x7dc03c814f0352 0xd7c1b080110b7e) (w 0x1c63c180890046 0x1c4355839901f1 0xb4012804300a2 0x22a42df8079029e)) (q (w 0xd7c1b081f70022 0xeaa011c0890046 0x14ac23481a1063e 0x9611783130a9a) (w 0x8ec39680230d91 0x162011c2bb0592 0x23c07f404386e2 0x92c02c405181fa))) (q (q (w 0xbc40b9829080e3 0x31c35b815f05de 0x23e1a78044811b 0x84204ac2810169) (w 0x33a04ac09500ce 0x2d603380ad8332 0xe0018071020d 0x1e32038c3fd0225)) (q (w 0x1e0c05980950a0e 0x434474828d035e 0xa1a063c80700b2 0xc0f080670332) (w 0x1e0a063c0c70193 0x254489878d0a6a 0x31c0748317032e 0x5fc05640cf8006)))) (q (q (q (w 0x244c3c640ad819e 0x33406380e9062e 0x123c48840cf815a 0x15f433a80eb88be) (w 0x65c06787830656 0x26bc1ef80d30006 0x33404a83171226 0x2b606380e9015a)) (q (w 0x201c064805900e1 0x432038c0ad01da 0xf42056c80700b2 0x32c2588403033a) (w 0x1b6001809500da 0x1b4038826d0ecd 0xb405680e9062e 0x52c3b340038006))) (q (q (w 0x2fa016c06d00e2 0xcdc43c809705c6 0x1c40e98003005a 0x8c2001c0b500da) (w 0x153c3e3402d80c2 0x11d406a860880c3 0x10fc084842902a2 0xad437a406d8f1a)) (q (w 0x6fc055806d0e46 0x1b63c680030e76 0x249419383730025 0x6a41c882150396) (w 0x1bd447b86d500e6 0x394304842905da 0x1c8c41d80e900da 0x1e34001873b0566))))))) (q (q (q (q (q (q (w 0x4e001873b057e 0x21c40e388390221 0xff400988950026 0xc419840138026) (w 0xd8419c4031806a 0x148425d81c880db 0x5c418540718a3e 0x230413b853480e7)) (q (w 0x117c00584c9040e 0x12dc0354095891e 0x24c2af81390442 0x1bac1e4826108e6) (w 0x1ee42bf87af0c0a 0x17ac42580a310ce 0xdec1dc81970bca 0x12b42a082070832))) (q (q (w 0xf8c1d680950df6 0x1bcc1d9865f0656 0x20e4377848f08be 0x1bea035c0210dfa) (w 0xf2c3e7800b095a 0x44437e806b0dea 0x1ae37988390dde 0x1bec37e800b040d)) (q (w 0x1ac14081a70a82 0x1bfc41c86ef0de6 0x1dc29a86ee80d7 0xa9437a854101c6) (w 0x155c3b880288127 0xa5425586ef013a 0x1a3c04986e70a82 0x24c03b85408127)))) (q (q (q (w 0x1a3c03586cb0426 0x1bfa049c6fb0de6 0x25a4109837b067a 0xeb41ef84030dde) (w 0x81c20c83fd0dea 0x1a3c03586fb0126 0x1bfa049c6f30dfa 0x9a04ac84d0c1e)) (q (w 0xaec11c823f023e 0x1b2c04a86e706ee 0x24c37e84c900d6 0x9742a0406b8d1e) (w 0x1bbc201806b012b 0x24c379868f0016 0x171437e406b8dfa 0x209c37586ff0306))) (q (q (w 0x1f72035c68f00d6 0x13744a084730886 0x34427984270aa2 0x3ec14c86f28127) (w 0x1f84377409780d6 0x15040fe80a38de6 0x12ac05140ab80d6 0x28e37d806b0156)) (q (w 0xbf4357817d129d 0x1bcc03585f30f5a 0xb8c03840ab812e 0x34c373828b018a) (w 0x14e4195857d0d26 0x150437983df00d6 0x6c4404071812e 0x1c41bf86e70766))))) (q (q (q (q (w 0x1bbc37983ad0156 0x12b42a0836307be 0x197c05186cb04be 0x1c637d809700d6) (w 0x1bbc051c64100d5 0x234436584ab0157 0x80c2a086f50406 0x1c637d80710dea)) (q (w 0x2aa056c3cb0dfd 0x1541a540ab83fa 0x7f4377816700d6 0x80c37a86f3075a) (w 0x2d600d850280ab 0x2ac36580550dce 0x1c4035865f0992 0xeb40fe86ef07be))) (q (q (w 0x15610186f50de6 0x30424980ad0de9 0xa042ae806b0de6 0x1542a080a30d96) (w 0x15c27f407180e2 0x36437382bb004e 0x97436586f30426 0x150403886ef0962)) (q (w 0x25c035865f00aa 0x2f405b40558dfa 0x2c37940578836 0x1bf2038c0550dfa) (w 0x30426040978592 0x1abc10486e90a8e 0x1bcc37a83ad012e 0x1ac258854107f2)))) (q (q (q (w 0x209437586fd00aa 0x1aa038c0710dde 0x1b2c02a855b0256 0x1bcc37e84c900e2) (w 0x1c600d88fa80ab 0xaec164818b0d5d 0xa6402a86fb0dfa 0x15603586f301f6)) (q (w 0x1ca035c3ef00e1 0x3741e94071862e 0x28e138822c812f 0x6600c801f03b5) (w 0x7e2a18545073d 0x562055c2250669 0x7742d28563002e 0xf4c2c7813f0742))) (q (q (w 0x23a056c7b704ce 0x5c41c1837d05b2 0x6412180ac811f 0x663db89590146) (w 0x1b1a051c2650efd 0xa8418040ad8576 0x12c43182a8816f 0x54050404b930a)) (q (w 0x15342a28024802b 0x28617782aa804b 0xc5a05dc0bb0355 0x14e404940bd85b2) (w 0xc7424e845f0656 0x2ac2a84093875a 0x152055c1ad067a 0x95c15840bf84b2)))))) (q (q (q (q (q (w 0x31603b8985068a 0x1b2063c15311d1 0x258a036c25b02a6 0xb6403840c98832) (w 0x1c61408555038a 0x219c3dc877509e5 0x1532065c5390656 0x1a442340cd8832)) (q (w 0x1cc05e855480d3 0x2f61bc893880e7 0x27c067c83303a1 0x257c1c080a50106) (w 0xaf400a409f8a3e 0x7e2b3801e802b 0x1432052c3690179 0x183205ec5150436))) (q (q (w 0x117c3e180d58196 0x3a60cc830481cb 0x1152076c0590615 0x4c36840238046) (w 0x83402a40138e06 0x884111858e81f3 0x41e0f9805481ff 0xd62084c2dd0609)) (q (w 0xb243ce410b8502 0x1b1405b879e821b 0x32c2f240b7821a 0xb0c3ce41138772) (w 0x15205bc0b70e82 0x94c02a411b84aa 0x4960d48054823f 0x15203dc07b00a9)))) (q (q (q (w 0x1e402a412784a2 0x4a60fb805480f3 0x152095c24700a9 0x1fc02a407580ea) (w 0x4ce422805480ff 0x15209fc1d900a9 0x83c02a414391ee 0x52e1eb8054828b)) (q (w 0x1520a7c24900a9 0x1402a415184ea 0x54e4828054800b 0x152044c08900a9) (w 0x7ec4264159864e 0x46008805482cf 0x1520b6c29100a9 0x1a7402a417b8762))) (q (q (w 0x4d609a805482ff 0x1520c1c23500a9 0x48402a418b848a 0x4c609880548243) (w 0x1520b7c16f00a9 0xb402a408d811a 0x15605d8054805b 0x51a05dc1fd0b79)) (q (w 0x2a43d68801009a 0x186c03480d1099e 0x594195829b0a0e 0x13624e831d036e) (w 0xeb422f831d0225 0x6241de851e80d3 0xf52054c4ab074a 0x434840d18aba))))) (q (q (q (q (w 0x1b82089c7030e12 0x343c44147816e 0x51c353806b0a26 0x2dc029827b0cfe) (w 0x51c02185c4828f 0x2405180b700a6 0x10e2ad879f0abe 0x43436282c7029d)) (q (w 0x1e7c02187110012 0x102021c55f0ab6 0xc418140418592 0xc604082fb006a) (w 0xd4c17a8187070e 0x244c4c2895b054e 0x97c00182e3018a 0x104011800391a2))) (q (q (w 0x26140e740358012 0x256c06280c70512 0x38c2de828b0aaa 0x3c16f405385c6) (w 0x3dc0638554801f 0xcf4276800f11d2 0x14c17183351022 0x3cc045826c801f)) (q (w 0x1641dd40b791d2 0x204400784ed0202 0xd401182e3016e 0x9a01ac0090082) (w 0xb2415d86ad01ea 0xcf40c483348083 0x31e4c280ec80b3 0x262a076c35b0d51)))) (q (q (q (w 0x274061868b01ea 0x1dc062854081e7 0x1a34079869a818b 0x1063f0804081e7) (w 0x1b5c06cc19f01b1 0x1bc07980410cde 0x10613280ed018a 0x30423b803d01b1)) (q (w 0x1061478040807b 0x1b8c20e80850d59 0xf8c19d839700d2 0xcf4063826505ca) (w 0x3b636d833b066a 0x2d61f583ad0169 0xcec1cb845f0039 0xb2c024839a803b))) (q (q (w 0x8406e83eb003a 0xcec1cb845f0656 0x68c06a80ea803b 0x1a340768265017e) (w 0xe5c22f86db003a 0x7619d8335067a 0xb8c076896d0201 0x1b34007801d0d9a)) (q (w 0x5c44a7401d803a 0x261446880fb070e 0x39426181e48093 0xcec1c386a106a2) (w 0x1240258081091e 0x3144c282a904ca 0x7412f88d1095a 0x33c0f5401d8676)))))))) (q (q (q (q (q (q (w 0x12404d894e8093 0x3144c2818102ae 0xf2a025c25f095a 0x2dc27e8713006a) (w 0x26140c082630082 0x314088804b05f2 0x1f84051404b8676 0x206025801d09fa)) (q (w 0x75c16582390609 0x99c24e819f01de 0x1afa05fc1b7052a 0xa40618047106e) (w 0x34c14a819f04ca 0x2fc04e80b30aae 0x7419d8335067a 0x1ddc35040298096))) (q (q (w 0x7419e80bf0052 0xa619d804b066a 0x740e9800f0d21 0x20604080290096) (w 0x81c19f844306f5 0x14d41f183ad09e6 0x1834433831d0656 0x27607586150b2e)) (q (w 0x99404e81050e15 0x127419e80290102 0x12c19a801d033e 0x22c147401d8676) (w 0x2141a6402985ce 0x10408b875d0572 0x12e14a81d3003a 0x19bc27e80d90145)))) (q (q (q (w 0x7438280290d36 0x7ba014c5531022 0x10402c40818956 0x20438281d30052) (w 0x154c09682e70116 0x312014c01d1022 0xa436b84ad013e 0x22c0408811003a)) (q (w 0xa62a9812d05ce 0x7436b826f0095 0xd4428f84ad00ee 0x22c04087050052) (w 0x9c16582e7025a 0x7413f88110aa6 0x2dc3824029930a 0x3a020c01d0082))) (q (q (w 0x31a007c2e3018e 0x12e014801d00c2 0x16ec34d829d012d 0x6dc23086210096) (w 0x1043ae800f0e0a 0xa40d684dd003a 0x54196400f83a6 0x5625581fd011e)) (q (w 0x1ee405480350e25 0x1484261891f0c1a 0xbe427e82a9074a 0x14c2558029035a) (w 0x3c4c2801503a6 0x1b8c03586cc801f 0x196c029868d0db6 0x1bc154819d0062))))) (q (q (q (q (w 0x2614071801504ca 0x560078029035a 0xc024809b0b89 0xaa42568029035a) (w 0x3c36b8765130a 0x1712001c01d002a 0x543b2800302e2 0xc1a001c985003a)) (q (w 0x98c0968555010e 0x1832001c9850006 0x134075811304e6 0x3e1d68021033e) (w 0x17400182071341 0x5627e80030012 0x1aa434683e3001d 0x194c34d86a10d3e))) (q (q (w 0x67c04e400f8d2e 0xf2c02e800f0916 0x2ac2a084ad0222 0x13f40018009002a) (w 0x74161878a803b 0x2405581110796 0xc0fc84fd0006 0x741618764803b)) (q (w 0x7600184fd0012 0x10542f281410205 0x6940cd80cb098e 0x117c18e80e500d2) (w 0x1b8c36c83e3013a 0x1b5c32d86d30db6 0xf2c02e800f003a 0x2ac24584ad0222)))) (q (q (q (w 0xc00480150a82 0x1e02007c0bb09fa 0x616186a90002 0x5600184fd0012) (w 0x7e200ec5bd0806 0xff42ba40298006 0xacc00440318f16 0xd0201ac4fd0006)) (q (w 0x68c0bd80470196 0x24c3714041832e 0x2416183e10eca 0xa400784fd0006) (w 0x741e08335067a 0x23404483368093 0xb1c35c811b005a 0x123c034402d8582))) (q (q (w 0xb61f08419005a 0x123c19580410139 0x12b40168765063a 0xcd411b833d0092) (w 0xc00483c107c2 0x5400e800f09fa 0x3e01a80270052 0x2400782c30061)) (q (w 0xe00a84fd0006 0xc007c0230f41 0xb1c09888f48007 0xf1c09c8342802b) (w 0x7c200ec0db128a 0x2b435986c905ba 0x1ac35f40238006 0x20842a0868b07f2)))))) (q (q (q (q (q (w 0x1ac4014c6bd0cae 0x12c4363802306ae 0x1b1400586bc8047 0x1b1c01186b90006) (w 0x5bc26680e48047 0x9fc11486bf0d7a 0xb740398071075e 0x126405686b30d92)) (q (w 0x1b1401183630d72 0x772011c6b50006 0x5435a4017802e 0x1a2c3f086bc802b) (w 0x7f2016c0230d5a 0x1ac412e85410052 0xa600a802d0d72 0x23d446582390211))) (q (q (w 0x132431e86b10052 0x1ad436480030d8a 0x1ab400a868b0546 0x1ad4364860f0046) (w 0x87400c40158d8e 0x118c0d8858f031e 0x660cf82670f6e 0x143c10b82190b1d)) (q (w 0x5f400a402381fe 0x163c3f789588053 0xb612081b5059a 0x1cca018c1770029) (w 0xd616180090016 0x1ebc32480c90e95 0x13242ad85ad0ada 0x185c2d180188083)))) (q (q (q (w 0x8bc01283ab0c1a 0x13242ad802102aa 0x22c405c84190936 0x3e200cc19f0082) (w 0x292012c18b024a 0xc7443040498246 0xa5a025c45f091e 0x894007404d861e)) (q (w 0x16608380a080a7 0x1640b485270089 0xbfc1c48239001e 0x17603c815b089e) (w 0xba4175816902d9 0x57c00740618d6e 0xafc17c883f0286 0xe14026833480d3))) (q (q (w 0x2441cc8285061e 0x9ec13382f7039a 0x1543ce81430596 0x1a40f1813f0106) (w 0x464012827d033e 0x1e4094800102fe 0xd7c1b080110c66 0x5441f80890586)) (q (w 0x4617c82bf0582 0x50c008810f0e25 0xbe441f82c3057e 0x141b780328023) (w 0x16c291800586d6 0x1fc0ac865105da 0x1843198079001e 0x9600a808903c6))))) (q (q (q (w 0x111c2e883c30621 0x180c02e8593067e 0xe342e185b50baa 0x1d941f6831d0466) (w 0x126c01681c103aa 0xdac1b78033032e 0x11408e805b1272 0x18cc03c8347025e)) (q (w 0x3c02c808d02d2 0x103c3c080490f46 0x5404481e30d06 0x44012871304ce) (w 0xb0417c883f0002 0x1e74120829f057e 0x9613e82c30006 0x4640228059001d))) (q (q (w 0x78c012813f026a 0x5400082bf0112 0xb0c17c883f0582 0x4dc02d8004804b) (w 0xaac0a58169008a 0x3c08c807b00b2 0x78c16588230a46 0xdac49c40058112)) (q (w 0x47c09780a7023a 0x1d4033813f02e6 0xab2016c08903c6 0x3c0af8059059e) (w 0x440028025005a 0xafc17c883f0002 0x616080150586 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65),(1,241),(4,12885819456),(5,563012082338537545),(6,7933005275287042326630),(7,254),(9,7084238822330750910504),(10,1277980),(11,19948973290745842756616198),(12,284361177800766266844692000731852844910502091964858372),(13,103064173140964010541391878),(14,1186378350422754708341137731275094258158468929740072621143587314335750),(15,309522187094500574044067250180),(16,119),(17,7464694295657967330057755998740527),(19,1523770),(20,106113677393948),(21,421999318527433372772442546082577045831684),(23,1148536115030319257),(24,88520954478620),(26,900825486979768405),(27,10330573028832560971783),(28,215421515808933400127878594564),(29,65139108669730006770340270708363567123),(30,3800412124738604048409),(31,84628386437721897362989078),(32,93394131760208621045358628),(33,131950053400673),(34,11678236816),(37,32644797555237673706790982),(39,8782736475870869931911225108758545),(40,3122235010845991046696866956687952678718963718),(41,14967038048),(43,34155733455309676285730824),(47,32644797555238773553963030),(50,110512261234745),(53,37782510923167361879187462),(54,594283460402916228907131527265),(62,986407080079966400),(74,14497161318),(76,131403519107230),(78,46245249986945493599068196),(87,104465886945382),(88,963874786412781720),(90,3210116314929654079494),(94,111225898279994892218925103),(102,114852675792889672121458773),(104,1049460773465284777),(107,8117432171532125413440),(109,2150175607069896720337866078683142),(115,968384431072108646),(116,106115154444432),(120,118210252169363),(133,92919001038944),(136,13423403111),(144,119859318120492),(147,106114751733804),(149,106114751782956),(152,106115422691372),(153,102816619552812),(157,84628054283738580041015316),(162,106114751643692),(166,38690238463187844099244073),(168,1044928032014377004),(169,104466155331628),(174,1049406888602738713),(176,106390084321065884673318929),(177,4612194978517299306521),(179,1572909),(184,106114550341728),(193,106115154313260),(194,106113677795424),(201,129359785628260273341407268),(217,3837319130832603258905),(220,51509674088281491799233474916081860612),(234,7674750865950683234406),(238,1783450743219552262),(243,100065759690809),(244,1044953324540182630),(252,1572948),(254,14564270176),(257,14564384864),(259,14563876960),(261,121509793472608),(275,93696104703966974746763283),(277,855786745819889767),(294,12544348970109601751060),(295,130855172620390),(302,15638012006),(320,15637749862),(321,3457018435987082428662476434018429380078149670),(329,100066832883737),(333,3984960638517342969894),(360,51343216404663848929828644010869293062),(361,93696104717478324525588505),(362,19345137664821423367127046),(364,140202699120736),(368,1080992017096704103),(391,140203773485158),(394,3652860692343604428804),(395,106114751733918),(396,140203772993638),(401,118210990497894),(407,118210990096486),(409,8560181062994285052006),(410,14362935495),(420,905319193217540233),(421,108863933456486),(433,13490266208),(434,10920940896236622626824),(435,381130873757634925763728994176211452297222),(436,121510732996704),(446,990910679237263456),(457,12396644407632368042000),(458,1049456922959487078),(465,1841997538375368710),(467,973128469445687182570593730596),(479,3394597273062768787461),(486,102816619552937),(493,316950432973853923354006028313),(546,3579060210200169750553),(585,34155954825252360077647892),(586,1603350194404778025),(591,1387155418232799237),(593,126033911292098154231791636),(594,1648378493627318318),(624,108203030288100962167349295),(660,1531271707766628372),(696,3514709),(697,3547417),(707,3481969),(712,3514649),(713,1396149973103861782),(715,3514697),(721,3547433),(728,3547445),(740,99139628415845147576139784),(748,3514711),(758,104465886863513),(771,3514721),(785,864780198695960640),(829,1787965339372404740),(858,1573020),(933,13134590746619298521124),(983,3481957),(984,1032480683002407275170045272084),(987,3383607),(1008,46734143463449),(1018,3449189),(1048,12544200349122673451028),(1052,13490266265),(1055,1573050),(1065,103367511432038939215175702),(1069,105565330546729),(1074,1053962173263904832),(1075,3383639),(1082,93696104717478324525719593),(1089,1387199398697910292),(1094,1531277205324767261),(1097,13134590746618426368036),(1112,169328482000916),(1117,12886425725),(1121,106114214789265),(1152,118210252169375),(1158,68174620205081),(1167,195720318345257),(1173,12281241623),(1176,1603343596932366372),(1182,2596457951153457591195981700079636),(1221,1523837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2182644 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3a002c0030085 0xf8c02f4011805e 0xb63f0803c804b 0x6a017c0d70d69) (w 0x123c04e401b87ca 0xde01b80508067 0x3a015c19f0055 0xb8c007403d85da)) (q (w 0x12616e800e8087 0x3a026c319001d 0xb94007405185e6 0x166173800e80ab) (w 0x3a02dc30f001d 0x154c007405d85b2 0x1862aa800e80bf 0x52007c551001d))) (q (q (w 0x5e400a406782ea 0x1be0b5801480d3 0x52038c3690029 0x14c1ea40158416) (w 0xf405840738406 0x19a41e0806b0e06 0x48431140758d2a 0x6e4270836680ef)) (q (w 0x24f203cc48d08be 0x1194113838b003e 0x88c011821f0a22 0x8409d82d50432) (w 0x66c13383bf0576 0x18bc2c685b507b6 0xfbc3d8860302c2 0x7e06084190992)))) (q (q (q (w 0x7c2c980d3065d 0x1634301816100f2 0xefc39d85b50c36 0xfbc03582bb0f62) (w 0x19a434a80650182 0xd8c20c80050e5e 0x99c00487430992 0x544311401f9072)) (q (w 0x1cec0788901008a 0x1d401e83cd02a6 0x1c0c41c883f02ce 0x12c41b18743003e) (w 0xa2c1e78060803f 0x14c068854080cb 0x2c3a1406b8406 0x1ccc004806b00eb))) (q (q (w 0x124c1a5406b803e 0x304035873b066a 0x1ae00f87330012 0xd2c012892b0535) (w 0xf0419a87430992 0x1c0c03586950026 0x7c39981d30012 0x6ec1c780168027)) (q (w 0xa6c02580df01c2 0xf8c019832b004a 0x1d0c00584c90216 0x19a439d80b50d2a) (w 0x7c39980090e5e 0x80c2a040138026 0x2414087430016 0x2e009801f0e66))))) (q (q (q (q (w 0x4c005811100e5 0x1ccc0048075003e 0xf4030400b803e 0xec18a401380a6) (w 0x93448f874b074e 0x16b443385710f5e 0x126c01085a70b5e 0xf943f080c1033e)) (q (w 0x3f409e8852802f 0x152c05e803903ba 0x15c431883931062 0x1fd44338573009e) (w 0x178c30686170c2a 0x14cc135867b0e96 0x5c45882790e06 0xf940d98321063e))) (q (q (w 0x126c010872f0cd2 0xa8c3f080c1033e 0x2c368800902c6 0x1c5c0098702802f) (w 0x252009c26904ce 0x9e42d687af123e 0x7f400b873b0026 0x3040cf800902c6)) (q (w 0x1b443f087330546 0x1d0a009c7430016 0x4e00480130992 0x3c12780530669) (w 0x1c40d7886500b6 0x2cc0178283002a 0x1edc2d885a31162 0x1ccc449860d0c2e)))) (q (q (q (w 0x67c16480310042 0x216c24d87430992 0x11c2e4400f8e06 0x2cc207811506fa) (w 0xeb41f185290772 0x15c400783950e76 0xc7444986150b2e 0x81c2a0825d0e66)) (q (w 0x13240cf82c90062 0x1b44004849b0e86 0x3e00986950016 0x81c00182e10a81) (w 0x2c00780130d2a 0x99c24f802a802b 0x5e334870310b6 0x1c5c00fc03d0455))) (q (q (w 0x5419d80170576 0x185c3db85b10b46 0x1d0c00784950c1a 0x2c36880090936) (w 0xf841e2400f8026 0x2f439d824301b6 0xca419185310a2a 0xd543a589310712)) (q (w 0xc7c3fa858703aa 0x534324864b0636 0x843978669019a 0x4c34a84030936) (w 0x10640c985d90992 0x1b440cf800f000a 0x5612e80090016 0xf14315842b0745)))))) (q (q (q (q (q (w 0x1cec252824307c2 0xc8c2868515017a 0x7541aa83890652 0x100c24d80210cd2) (w 0x64c2ec80130d2a 0x97400780050832 0x1fd431885430a5a 0x132400a852b0e96)) (q (w 0x2400586d1033e 0xc8c0088332804b 0xc6c1dc83e10e76 0x97400a852d004a) (w 0x4c34a8063000e 0x1420c81930ae2 0x2c368819f001e 0x7c00b40078012))) (q (q (w 0x183430b87b70b46 0x10441f8007092a 0x1b440cf80090936 0xcec00780130016) (w 0xd43a140078e86 0x7439d4011801e 0x24c40d7824303d2 0x161c011836503be)) (q (w 0x192c3db85a30fea 0xedc321864f0c92 0xa544588019076a 0x126c010872f0cd2) (w 0x176402084c90676 0x67c20c81930c0e 0xd2200ac31f0642 0x1c0c099803d0bda)))) (q (q (q (w 0xc6c0128047002a 0x97400586d10012 0xaec007800502ce 0x4c34a883f0e86) (w 0x1f403b40158022 0xf8439d832301ce 0x540a6852d0772 0x1420c81930ae2)) (q (w 0x243a18167107e 0x3c00586d1033e 0x1c00986950806 0x7c45d40058022) (w 0x16c42d180170e86 0x126c30686170f6e 0xcec00586d10012 0x1e00280130022))) (q (q (w 0x1400384950e85 0x7e400586d10012 0x1e15b8026800b 0x112004c04300c1) (w 0x17a005c05900aa 0x144144400f8086 0x4e0c288c28023 0xc14183812b02e1)) (q (w 0x1a40a280e8802b 0x20c200bc18300de 0x17a00cc0c10036 0x1340b8401b8092) (w 0xc2402e8144803b 0x51200fc04900c2 0x19c186830700b2 0xa402483068047))))) (q (q (q (q (w 0x6c00e801e804b 0x60008004803b 0x2002c1c30021 0x7c4c540118046) (w 0xa400886a90057 0xa401540118002 0x21d401b402b8002 0x164406e83e505a6)) (q (w 0x169c2d7878b0f6e 0x3043b288b1001a 0x1b8c3c0802d121a 0x8400f80270056) (w 0x401482f90526 0x4613d801101f6 0xac00fc0170e25 0x1a008c0010022))) (q (q (w 0x460088001004a 0x8609882b9004d 0x9600880010d52 0x1e2c1d683e505a1) (w 0x743b28027001a 0x9407d802d0fc2 0x1b8c000827b1162 0x7600880c30d06)) (q (w 0x7438980430029 0x4400082c90f02 0x2a008c011058a 0x4c00840158026) (w 0xc12009c0010016 0x44000805d062e 0x5403040138026 0x4600880010026)))) (q (q (q (w 0x262009c0030f39 0x18418383050292 0x1c00ac0490036 0x5401340078002) (w 0x1a400540158576 0x1b8c0938305061a 0x1e2a005c001000e 0x11143b2800d801a)) (q (w 0x5c35487e1005a 0x74c3c0801f0046 0x1c00080110016 0x16c444181ec8017) (w 0x223402b85ef008e 0x643c583f90eca 0x1a0c0f3871304ce 0x574009841b0186))) (q (q (w 0x19403640138d52 0x2405780050516 0x15040098043001e 0x1aa40ae8003024e) (w 0xb400c800c8007 0x1b8c35486830e26 0x14021828a800b 0x1d942c6803f01a6)) (q (w 0x67c151890d0946 0x1c00080030dc6 0x1aa41f7841b0186 0x2c01087810022) (w 0x2001c0070002 0x3002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h50 h63 h89 h92 h105 h113 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2182644 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1105,(R u124 Z2268 124),Z3757⟩,⟨(R u71 Z320 71),Z1364,(R (R Z2642 u113 113) u123 123),Z3932⟩,⟨Z571,Z1640,Z2863,Z4034⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),Z3386,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1148 7),Z2370,Z3792⟩,⟨(R u71 Z368 71),(R u26 Z1406 26),(R u124 Z2678 124),Z3952⟩,⟨(R Z647 u69 69),(R u50 Z1732 50),(R Z2911 u128 128),(R Z4056 u106 106)⟩,⟨(R u50 Z880 50),Z2054,Z3512,(R (R Z4167 u63 63) u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1200,Z2435,Z3868⟩,⟨(R u26 Z456 26),(R u30 (R u26 Z1512 26) 30),(R (R Z2748 u113 113) u125 125),Z3973⟩,⟨(R u7 Z723 7),Z1842,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z4075⟩,⟨Z947,Z2170,Z3614,Z947⟩⟩,⟨⟨Z181,Z1227,(R u57 (R u50 Z2493 50) 57),Z3902⟩,⟨Z512,Z1585,Z2813,Z3995⟩,⟨Z776,(R u101 Z1901 101),Z3284,Z4109⟩,⟨Z999,Z2224,Z3670,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1115,(R u101 Z2311 101),Z3763⟩,⟨(R u71 Z330 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2646 u113 113) u123 123),(R Z3938 u63 63)⟩,⟨Z579,(R (R Z1656 u94 94) u128 128),Z2875,(R Z4041 u106 106)⟩,⟨Z811,Z2011,Z3427,Z4143⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1165 71),Z2383,Z3824⟩,⟨(R u1 Z389 1),(R (R Z1494 u89 89) u94 94),(R u124 Z2682 124),(R Z3958 u126 126)⟩,⟨Z682,Z1765,(R u57 Z2922 57),Z4061⟩,⟨Z902,Z2059,Z3564,Z902⟩⟩,⟨⟨Z155,Z1212,Z2457,Z3876⟩,⟨Z477,(R u30 (R u26 Z1519 26) 30),(R u50 Z2764 50),(R Z3979 u63 63)⟩,⟨(R u71 Z740 71),Z1850,(R u30 Z3167 30),(R Z4085 u106 106)⟩,⟨Z958,Z2194,Z3619,Z958⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1242 26) 57),(R (R u50 Z2562 50) u58 58),Z3909⟩,⟨Z525,Z1590,Z2837,Z4001⟩,⟨Z785,(R u101 Z1932 101),Z3327,(R Z4114 u106 106)⟩,⟨(R Z1020 u92 92),Z2230,Z3710,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1126 u94 94),Z2330,Z3778⟩,⟨(R u7 Z340 7),(R (R Z1393 u89 89) u123 123),(R u50 Z2651 50),Z3943⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1672 1) 37),Z2883,Z4046⟩,⟨(R u65 Z840 65),Z2031,Z3437,Z4149⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1172 71),Z2411,Z3828⟩,⟨(R u65 Z424 65),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u124 Z2693 124),Z3963⟩,⟨(R Z701 u94 94),Z1791,(R u57 Z2926 57),Z4066⟩,⟨Z919,(R u57 Z2074 57),Z3570,Z919⟩⟩,⟨⟨Z159,Z1219,Z2468,Z3881⟩,⟨(R (R Z492 u90 90) u106 106),Z1564,(R u50 Z2771 50),Z3984⟩,⟨(R u71 Z748 71),Z1866,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4094⟩,⟨Z969,Z2205,Z3651,Z969⟩⟩,⟨⟨Z284,(R u57 Z1251 57),Z2594,Z3916⟩,⟨Z535,Z1595,Z2850,Z4006⟩,⟨Z794,(R u101 Z1937 101),Z3337,Z4125⟩,⟨(R Z1047 u5 5),Z2238,Z3716,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),Z2341,Z3784⟩,⟨(R u71 Z362 71),Z1399,(R u50 Z2659 50),Z3947⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2892,Z4052⟩,⟨(R u50 Z868 50),Z2050,Z3505,(R Z4160 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,Z2427,Z3835⟩,⟨(R u26 Z450 26),(R u30 (R u26 Z1506 26) 30),Z2722,Z3968⟩,⟨(R u7 Z710 7),Z1817,(R u57 Z3013 57),(R Z4070 u106 106)⟩,⟨Z932,(R Z2138 u58 58),Z3578,Z932⟩⟩,⟨⟨Z164,Z1223,(R Z2485 u128 128),Z3898⟩,⟨Z499,Z1581,(R (R Z2800 u114 114) u126 126),(R Z3990 u106 106)⟩,⟨Z765,Z1870,(R (R Z3263 u123 123) u125 125),(R Z4102 u63 63)⟩,⟨Z993,(R (R Z2219 u105 105) u123 123),Z3656,Z993⟩⟩,⟨⟨Z290,(R (R u26 Z1312 26) u58 58),Z2626,Z3925⟩,⟨Z545,Z1606,Z2857,Z4012⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),Z3353,(R Z4132 u106 106)⟩,⟨(R Z1072 u69 69),(R u124 Z2257 124),Z3724,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1106,(R u124 Z2269 124),Z3759⟩,⟨(R u71 Z321 71),Z1365,(R Z2643 u113 113),(R Z3935 u126 126)⟩,⟨Z572,(R (R Z1653 u92 92) u94 94),Z2865,Z4035⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),Z3388,(R (R Z4139 u63 63) u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1149 7),(R (R Z2376 u106 106) u126 126),Z3801⟩,⟨(R u71 Z369 71),(R u26 Z1408 26),Z2679,Z3953⟩,⟨Z652,Z1751,(R u57 Z2919 57),Z4057⟩,⟨(R u50 (R u26 Z882 26) 50),Z2055,Z3515,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1201,Z2437,Z3873⟩,⟨(R u26 Z459 26),(R u30 (R u26 Z1513 26) 30),Z2753,Z3975⟩,⟨(R u71 Z733 71),Z1843,(R u57 Z3110 57),(R Z4077 u126 126)⟩,⟨Z948,Z2188,Z3615,Z948⟩⟩,⟨⟨Z182,Z1228,(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨Z515,Z1586,(R Z2830 u63 63),(R Z3997 u126 126)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z3319,Z4110⟩,⟨Z1003,Z2225,Z3691,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1121,(R u101 Z2317 101),Z3764⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2647,Z3939⟩,⟨Z590,(R (R Z1657 u92 92) u128 128),Z2879,Z4042⟩,⟨(R u1 Z814 1),Z2025,Z3432,(R Z4145 u126 126)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1167 71),Z2389,Z3825⟩,⟨Z410,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u124 Z2690 124),(R Z3959 u63 63)⟩,⟨Z683,Z1773,(R u57 Z2923 57),(R Z4063 u126 126)⟩,⟨(R (R Z914 u90 90) u114 114),Z2061,Z3566,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z156,Z1213,Z2458,Z3877⟩,⟨(R (R Z489 u90 90) u106 106),Z1553,(R u50 Z2765 50),Z3980⟩,⟨(R u71 Z742 71),Z1853,(R u30 Z3174 30),(R Z4086 u106 106)⟩,⟨Z961,Z2195,Z3620,Z961⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1244 26) 57),(R (R u50 Z2563 50) u58 58),Z3910⟩,⟨Z526,Z1591,Z2839,Z4002⟩,⟨Z787,(R u101 Z1933 101),Z3328,(R Z4115 u106 106)⟩,⟨(R Z1021 u92 92),Z2232,Z3712,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1127 u94 94),Z2332,Z3780⟩,⟨(R u7 Z341 7),(R u26 Z1395 26),Z2653,Z3944⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1677 1) 37),Z2884,(R Z4048 u126 126)⟩,⟨(R u65 Z849 65),Z2033,Z3439,(R Z4151 u126 126)⟩⟩,⟨⟨Z87,(R u71 Z1174 71),Z2414,Z3829⟩,⟨Z440,(R u30 (R u26 Z1501 26) 30),(R Z2696 u114 114),Z3964⟩,⟨(R Z702 u94 94),Z1799,(R u57 Z2927 57),Z4067⟩,⟨Z921,(R u57 Z2080 57),Z3572,Z921⟩⟩,⟨⟨Z160,Z1220,Z2479,Z3895⟩,⟨Z493,Z1565,Z2777,Z3985⟩,⟨(R u71 Z749 71),Z1867,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4099 u126 126)⟩,⟨Z970,Z2214,Z3652,Z970⟩⟩,⟨⟨Z285,(R u30 (R u26 Z1299 26) 30),Z2615,Z3919⟩,⟨Z538,Z1597,Z2853,(R Z4008 u106 106)⟩,⟨Z795,(R u101 Z1939 101),Z3339,(R Z4128 u126 126)⟩,⟨Z1051,Z2241,Z3718,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2342,Z3786⟩,⟨(R u71 Z365 71),Z1400,(R u50 Z2660 50),Z3948⟩,⟨Z631,Z1712,(R Z2906 u128 128),Z4053⟩,⟨(R u50 (R u26 Z873 26) 50),Z2051,Z3508,(R Z4161 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1189,Z2430,Z3854⟩,⟨(R u26 Z452 26),(R u30 (R u26 Z1507 26) 30),(R u101 Z2729 101),Z3969⟩,⟨(R u7 Z713 7),Z1818,(R u57 Z3014 57),Z4071⟩,⟨Z935,(R Z2140 u58 58),Z3579,Z935⟩⟩,⟨⟨Z178,Z1224,(R Z2486 u128 128),Z3899⟩,⟨Z500,Z1582,(R (R Z2804 u114 114) u126 126),Z3991⟩,⟨Z768,(R u37 (R Z1888 u5 5) 37),Z3278,(R Z4105 u106 106)⟩,⟨Z994,(R (R Z2220 u105 105) u123 123),Z3658,Z994⟩⟩,⟨⟨Z293,Z1341,Z2627,Z3926⟩,⟨Z546,(R u30 Z1609 30),Z2858,Z4013⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),Z3382,(R Z4133 u106 106)⟩,⟨Z1076,Z2258,Z3752,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1108,(R Z2271 u106 106),Z3760⟩,⟨(R u71 Z327 71),Z1384,(R (R Z2644 u113 113) u123 123),(R Z3936 u126 126)⟩,⟨Z576,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2869,Z4038⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),Z3390,Z4140⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1161 71),(R (R Z2380 u106 106) u126 126),Z3811⟩,⟨(R u71 Z370 71),Z1411,Z2680,Z3955⟩,⟨Z679,(R (R Z1762 u106 106) u114 114),(R u57 Z2920 57),Z4058⟩,⟨(R u50 (R u26 Z884 26) 50),Z2056,Z3519,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,Z2439,Z3874⟩,⟨(R u26 Z460 26),(R u30 (R u26 Z1517 26) 30),(R u50 Z2754 50),Z3976⟩,⟨(R u71 Z736 71),Z1844,(R u57 Z3111 57),(R Z4078 u63 63)⟩,⟨Z950,Z2191,Z3616,Z950⟩⟩,⟨⟨Z183,Z1233,(R u50 Z2557 50),Z3907⟩,⟨Z522,Z1588,(R Z2832 u63 63),(R Z3998 u63 63)⟩,⟨Z778,Z1905,Z3321,(R Z4112 u126 126)⟩,⟨(R Z1017 u92 92),Z2227,Z3707,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1123 u94 94),(R (R Z2325 u105 105) u125 125),Z3775⟩,⟨Z334,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2648 50),Z3940⟩,⟨(R Z593 u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2880,Z4043⟩,⟨(R u1 Z823 1),Z2028,Z3433,(R Z4146 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),(R Z2408 u63 63),Z3826⟩,⟨(R u65 Z415 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u124 Z2691 124),Z3960⟩,⟨Z685,Z1787,(R u57 Z2924 57),(R Z4064 u63 63)⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 Z2067 57),Z3568,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z157,Z1215,Z2460,Z3878⟩,⟨(R (R Z490 u90 90) u106 106),Z1558,(R u50 Z2766 50),Z3982⟩,⟨(R u71 Z745 71),Z1854,(R Z3179 u58 58),Z4088⟩,⟨Z964,Z2201,Z3644,Z964⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1245 26) 57),(R (R u50 Z2565 50) u58 58),Z3913⟩,⟨Z529,Z1592,Z2841,Z4004⟩,⟨Z788,(R u101 Z1934 101),Z3333,Z4118⟩,⟨(R Z1022 u92 92),Z2234,Z3713,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1128 u94 94),Z2335,Z3782⟩,⟨(R u7 Z342 7),(R u26 Z1396 26),Z2654,Z3945⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1678 1) 37),Z2885,(R Z4049 u63 63)⟩,⟨(R (R Z859 u89 89) u113 113),Z2048,Z3469,(R Z4152 u63 63)⟩⟩,⟨⟨Z88,(R u71 Z1175 71),Z2418,Z3830⟩,⟨(R u26 Z443 26),(R u30 Z1502 30),(R u37 Z2703 37),Z3965⟩,⟨(R Z703 u94 94),Z1813,(R u57 Z2928 57),Z4068⟩,⟨Z922,Z2126,Z3574,Z922⟩⟩,⟨⟨Z161,Z1221,(R Z2482 u128 128),Z3896⟩,⟨Z496,(R Z1577 u63 63),Z2783,Z3986⟩,⟨(R u71 Z751 71),Z1868,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4100 u126 126)⟩,⟨Z973,(R (R Z2217 u105 105) u123 123),Z3653,Z973⟩⟩,⟨⟨Z287,(R u30 (R u26 Z1300 26) 30),Z2616,(R Z3922 u106 106)⟩,⟨Z540,Z1598,Z2855,Z4009⟩,⟨Z796,(R u101 Z1940 101),Z3351,(R Z4129 u126 126)⟩,⟨Z1054,(R u124 Z2255 124),Z3721,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1143 7),Z2348,Z3789⟩,⟨(R u71 Z366 71),Z1402,(R u50 Z2663 50),Z3950⟩,⟨Z635,(R u50 Z1726 50),(R Z2907 u128 128),Z4054⟩,⟨(R u50 Z877 50),Z2052,Z3509,(R Z4163 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1191,Z2432,Z3861⟩,⟨Z453,(R u30 Z1510 30),(R u101 Z2736 101),(R Z3971 u106 106)⟩,⟨(R u7 Z714 7),Z1822,(R u57 Z3015 57),Z4072⟩,⟨Z940,(R Z2141 u58 58),Z3610,Z940⟩⟩,⟨⟨Z179,Z1225,(R Z2487 u128 128),Z3900⟩,⟨Z503,Z1583,Z2806,Z3992⟩,⟨Z769,(R u101 Z1891 101),Z3279,Z4106⟩,⟨Z995,(R (R Z2222 u105 105) u123 123),Z3663,Z995⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1359,Z2630,Z3930⟩,⟨Z569,(R u30 Z1610 30),Z2859,(R Z4015 u126 126)⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z3384,(R Z4135 u106 106)⟩,⟨(R u30 Z1091 30),(R u124 Z2259 124),Z3754,(R u30 Z1091 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1109,(R u101 Z2304 101),Z3762⟩,⟨(R u71 Z328 71),(R (R Z1388 u89 89) u92 92),(R Z2645 u123 123),(R Z3937 u63 63)⟩,⟨Z577,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2873,Z4040⟩,⟨Z806,(R u101 (R u71 Z2000 71) 101),Z3401,Z4142⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),Z2382,Z3823⟩,⟨Z386,Z1487,(R u124 Z2681 124),Z3956⟩,⟨Z680,(R (R Z1763 u106 106) u114 114),(R u57 Z2921 57),Z4060⟩,⟨Z891,Z2057,Z3563,Z891⟩⟩,⟨⟨Z141,Z1210,Z2456,Z3875⟩,⟨Z467,(R u30 (R u26 Z1518 26) 30),(R u50 Z2758 50),(R Z3978 u126 126)⟩,⟨(R u71 Z739 71),Z1849,(R u57 Z3112 57),Z4080⟩,⟨Z952,Z2193,Z3618,Z952⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1239 26) 57),(R u50 Z2560 50),Z3908⟩,⟨Z523,Z1589,Z2834,Z4000⟩,⟨Z782,(R u37 Z1911 37),Z3322,(R Z4113 u63 63)⟩,⟨(R Z1018 u92 92),Z2228,Z3708,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1125,Z2329,Z3776⟩,⟨(R u7 Z339 7),(R (R Z1392 u92 92) u123 123),(R u50 Z2650 50),Z3941⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),Z2881,Z4045⟩,⟨Z833,Z2030,Z3434,Z4148⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1171 71),Z2409,Z3827⟩,⟨(R u65 Z418 65),(R (R Z1497 u94 94) u125 125),Z2692,Z3961⟩,⟨(R Z699 u94 94),Z1788,(R u57 Z2925 57),Z4065⟩,⟨Z917,(R u57 Z2070 57),Z3569,Z917⟩⟩,⟨⟨Z158,Z1217,Z2461,Z3879⟩,⟨(R (R Z491 u90 90) u106 106),Z1559,(R u50 Z2770 50),Z3983⟩,⟨(R u71 Z746 71),Z1865,Z3257,Z4090⟩,⟨Z966,Z2203,Z3645,Z966⟩⟩,⟨⟨Z188,(R u57 Z1248 57),(R (R u50 Z2567 50) u58 58),Z3915⟩,⟨Z531,Z1594,Z2843,Z4005⟩,⟨Z790,(R u101 Z1936 101),Z3335,Z4124⟩,⟨Z1023,Z2236,Z3715,Z1023⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1135 7),Z2340,Z3783⟩,⟨(R u71 Z361 71),(R u26 Z1397 26),Z2657,Z3946⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z2886,Z4050⟩,⟨Z864,Z2049,Z3477,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1177,Z2420,Z3833⟩,⟨Z444,(R u30 (R u26 Z1505 26) 30),(R u37 Z2712 37),Z3967⟩,⟨(R Z704 u94 94),Z1814,(R (R u57 Z2929 57) u58 58),Z4069⟩,⟨Z926,Z2132,Z3577,Z926⟩⟩,⟨⟨Z163,Z1222,(R Z2484 u128 128),Z3897⟩,⟨Z497,Z1580,Z2795,Z3987⟩,⟨Z758,Z1869,(R (R Z3261 u125 125) u128 128),(R Z4101 u63 63)⟩,⟨Z992,(R Z2218 u105 105),Z3654,Z992⟩⟩,⟨⟨Z289,(R u30 (R u26 Z1305 26) 30),Z2618,Z3924⟩,⟨Z541,Z1604,Z2856,Z4010⟩,⟨Z797,Z1957,Z3352,(R Z4131 u63 63)⟩,⟨Z1058,Z2256,Z3722,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1146 7),Z2359,Z3791⟩,⟨(R u71 Z367 71),(R u26 Z1405 26),Z2666,(R Z3951 u106 106)⟩,⟨Z644,(R u50 Z1729 50),(R Z2910 u128 128),Z4055⟩,⟨(R u50 (R u26 Z879 26) 50),Z2053,Z3510,(R Z4164 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1195,Z2434,Z3866⟩,⟨(R u26 Z454 26),(R u30 (R u26 Z1511 26) 30),(R u101 Z2742 101),Z3972⟩,⟨(R u7 Z722 7),Z1839,(R u124 (R u122 Z3092 122) 124),Z4074⟩,⟨Z945,(R Z2143 u58 58),Z3613,Z945⟩⟩,⟨⟨Z180,Z1226,(R u57 (R u50 Z2490 50) 57),Z3901⟩,⟨Z509,Z1584,Z2807,Z3994⟩,⟨Z771,(R u101 Z1892 101),Z3280,Z4107⟩,⟨Z996,Z2223,Z3665,Z996⟩⟩,⟨⟨(R u71 Z319 71),Z1363,(R (R Z2641 u113 113) u123 123),Z3931⟩,⟨Z570,Z1631,Z2862,(R Z4016 u63 63)⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),Z3385,(R Z4136 u106 106)⟩,⟨Z1103,(R u124 Z2266 124),Z3756,Z1103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
