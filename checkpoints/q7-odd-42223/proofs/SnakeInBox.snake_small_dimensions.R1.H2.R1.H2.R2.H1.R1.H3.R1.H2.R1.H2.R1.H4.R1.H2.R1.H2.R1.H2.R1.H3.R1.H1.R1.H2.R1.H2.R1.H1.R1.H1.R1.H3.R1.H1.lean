import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 139654083887216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217785703672605851654) (lf 59930162339885)) (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 14430150867) (lf 1024085)) (node (node (lf 10330320810210796666888) (lf 11543740460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 16846119067) (lf 3227907)) (node (node (lf 12819095707) (lf 1597564) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 8302034753247350751392) (lf 3522871))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 96768366002312) (lf 1695949) (lf 62129856897071)) (node (node (lf 1234000593027235859) (lf 139648178307096) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62125695672361) (lf 121510599237781) (lf 17181909238)) (node (node (lf 972861642219094152) (lf 12214829110) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279021593) (lf 123709890977949) (lf 3211535)) (node (node (lf 53330676293657) (lf 14362001487) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866551) (lf 1612349146718330950) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 14027432133) (lf 1974385)) (node (node (lf 117108257235091) (lf 10469998620) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 9076798002144061571270) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 69825498701855) (lf 3473689)) (node (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (lf 11806208975238511067168) (lf 66527500754985) (lf 3391829))) (node (node (node (lf 253969) (lf 14362402902) (lf 253969) (lf 253969)) (lf 90673421238059478307602444) (lf 1827023) (lf 1153054011731837136)) (node (node (lf 84023517546408279781031942) (lf 136350717116456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388627) (lf 1008925627905638552) (lf 141304358969585)) (node (node (lf 8117414157133615939732) (lf 1695939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 9371950412022486253726) (lf 3424553)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 581699) (lf 16846266603) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 57727649128487) (lf 44535120453641) (lf 130307900350637)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 14430134419) (lf 16712130775)) (node (node (lf 10330428900450345582600) (lf 12214362166) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1107986125593821334) (lf 68725987057755) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 1695816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96111964126363120197550110) (lf 9445746396616225063072) (lf 3178813))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (lf 96768366002312) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 990910679573217428) (lf 17114816747)) (node (node (lf 32437673631771) (lf 12482838586) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 123709890863261) (lf 3326223)) (node (node (lf 123705863954589) (lf 15301640271) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 135255904018630) (lf 3408201))) (node (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (lf 1053944579064430763) (lf 15906480325) (lf 62129722695761)) (node (node (lf 10537345173) (lf 105564391079976) (lf 10537345173) (lf 10537345173)) (lf 132504104607913) (lf 9076798002144061472918) (lf 141304358887615)) (node (node (lf 33537319477269) (lf 116561118134336) (lf 33537319477269) (lf 33537319477269)) (lf 35738221912093) (lf 105785658228184424664121374) (lf 3244315)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (lf 141300197744829) (lf 66527500738601) (lf 3473751))) (node (node (node (lf 9961593105864873607174) (lf 15301927012) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062952877965025450) (lf 62127843418185) (lf 1153054011597390000)) (node (node (lf 100615985488019) (lf 102266124582956) (lf 100615985488019) (lf 100615985488019)) (lf 1540274) (lf 6376104027) (lf 141304358904001)) (node (node (lf 4228128799) (lf 14362894422) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 53332689952801) (lf 3162411)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 16846250155) (lf 3391845)))) (node (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 12101532526851584983048) (lf 130307497500845)) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 51132995510293) (lf 17114783927)) (node (node (lf 88520954929289) (lf 13893025846) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558553) (lf 68725987057749) (lf 3424517)) (node (node (lf 53330676293663) (lf 15301640264) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 1933541) (lf 3408193))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 1925339) (lf 140203907735783)) (node (node (lf 1220629) (lf 13892812828) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 1761367) (lf 16846119099)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029098) (lf 1008927827197264028) (lf 3195157)) (node (node (lf 123705863938201) (lf 16107044943) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751483038) (lf 1108016365720617126) (lf 3539273))) (node (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 26941055131685) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 954848893111279762) (lf 11274936360) (lf 954848893111279762) (lf 954848893111279762)) (lf 8855234388183685070992) (lf 119311441764505) (lf 140204310257855)) (node (node (lf 85837127663781805736230924) (lf 126456722931776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11658900736126696652828) (lf 123710025195679) (lf 3391773)) (node (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728417) (lf 62129453998121) (lf 3211615))) (node (node (node (lf 1695889) (lf 16643981319) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 62127843385361) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 13892943916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1540244) (lf 14967087323) (lf 141303956119745)) (node (node (lf 6375596059) (lf 15302418532) (lf 6375596059) (lf 6375596059)) (lf 35738356211759) (lf 1585320401457250336) (lf 3391789)) (node (node (lf 127005875314855) (lf 15301836900) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 62129722712109) (lf 3506535)))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (lf 89464347826474012186542088) (lf 745551) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 121510330785989) (lf 2039929)) (node (node (lf 119307817394313) (lf 125356540198966) (lf 119307817394313) (lf 119307817394313)) (lf 66524279136281) (lf 68725987057693) (lf 3383707)) (node (node (lf 53328528777233) (lf 1015880) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117039) (lf 1892455) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318601250) (lf 6241787981) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 188022327394326) (lf 69826438225983)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (lf 9224227823600260169882) (lf 53332690034775) (lf 3326231)) (node (node (lf 123708011454609) (lf 1015887) (lf 123708011454609) (lf 123708011454609)) (lf 96716463925156082222497824) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 59927477755949) (lf 778319) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 1466531) (lf 123709622493337) (lf 9445881521099733975230)) (node (node (lf 121506840682645) (lf 139650862661696) (lf 121506840682645) (lf 121506840682645)) (lf 12685107357) (lf 140202699612375) (lf 3178789)) (node (node (lf 30239321546787) (lf 136353804124246) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595480224) (lf 7315742763) (lf 3342687))) (node (node (node (lf 1695903) (lf 17046683655) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 132506252353741) (lf 1024121)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (lf 1396149973103861782) (lf 14967070931) (lf 1157564758318907584)) (node (node (lf 10805829783) (lf 16107724912) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 123710025179297) (lf 3408183)) (node (node (lf 127005875364007) (lf 15436054630) (lf 127005875364007) (lf 127005875364007)) (lf 125358017388738) (lf 68727060930637) (lf 3539307))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 16644014200) (lf 1384489) (lf 1384489)) (lf 98531217821735768159698950) (lf 68726792233005)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 14698586323) (lf 827477)) (node (node (lf 10330428900450345598996) (lf 139649520484396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3252619)) (node (node (lf 14966579355) (lf 17046683715) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 9445746397716005191840) (lf 3359035))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (lf 11812544678) (lf 1679555) (lf 69826572574767)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 119311307415701) (lf 140754200477912)) (node (node (lf 972865490711134344) (lf 139650191573046) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531963) (lf 121510733455517) (lf 3244303)) (node (node (lf 53330676293649) (lf 14362992726) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866543) (lf 1612349146718330918) (lf 3227975))) (node (node (node (lf 83572548509830) (lf 11543830572) (lf 83572548509830) (lf 83572548509830)) (lf 129204361715875) (lf 15906513101) (lf 62129856946257)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 8191327264458147414166) (lf 141304358985967)) (node (node (lf 18143888236565) (lf 12885491776) (lf 18143888236565) (lf 18143888236565)) (lf 33539064438813) (lf 69825364451415) (lf 3490073)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 11806208974138999439392) (lf 57731273269289) (lf 3359063))) (node (node (node (lf 647185) (lf 15033171975) (lf 647185) (lf 647185)) (lf 103915728511147) (lf 1958095) (lf 1153054011731837104)) (node (node (lf 118207768879251) (lf 11275305000) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 1117015867454570648) (lf 141304358969569)) (node (node (lf 8117414157133615939724) (lf 14227767363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12684992669) (lf 1843297) (lf 3457321)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (lf 1614019) (lf 15906726059) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (lf 57728185999399) (lf 44535120437257) (lf 132507057823949)) (node (node (lf 11879456909) (lf 10201137176) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 14698569875) (lf 16712130743)) (node (node (lf 88520954929301) (lf 13087719478) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220062870) (lf 53332555816989) (lf 3350935)) (node (node (lf 1318945) (lf 14227767368) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 1876069) (lf 3277119))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (lf 11812544648) (lf 1925327) (lf 110621361578709332567638062)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 972894631594852500) (lf 17114816731)) (node (node (lf 32437539397651) (lf 13893058618) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 121510330736797) (lf 3457297)) (node (node (lf 106113677910169) (lf 15302516836) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 135255904018598) (lf 3424585))) (node (node (node (lf 24740152582149) (lf 12885426183) (lf 24740152582149) (lf 24740152582149)) (lf 1053944578930204834) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 11274838056) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 9076798001593970114710) (lf 141304358756543)) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311917) (lf 105785658223678075989245982) (lf 3277083)) (node (node (lf 97867944738979) (lf 136353669906516) (lf 97867944738979) (lf 97867944738979)) (lf 141300197744817) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (lf 1062946280693907596) (lf 62128917192781) (lf 2056439)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (lf 12617924756) (lf 6241869851) (lf 141304358772929)) (node (node (lf 6375612447) (lf 15033172035) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 1585320401457348688) (lf 3309867)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 55531042054213) (lf 1126030764565946538) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (lf 89462576903014139050622984) (lf 12101532530700077023240) (lf 1080994218401956012)) (node (node (lf 14026940553) (lf 117657945423896) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 1531274456545656852) (lf 16577781975)) (node (node (lf 119307817394327) (lf 116560447045686) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023607) (lf 53332555767837) (lf 3449251)) (node (node (lf 18143888220177) (lf 15435874376) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 15839568068) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 58827831877675) (lf 1053962173398220994) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526761) (lf 52232641372183) (lf 1144052309766652090)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 995415378645057692) (lf 3211543)) (node (node (lf 123708011454621) (lf 16107823216) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588483047582) (lf 1108016365720617126) (lf 3195211))) (node (node (node (lf 42334217674757) (lf 589831) (lf 42334217674757) (lf 42334217674757)) (lf 59926672416811) (lf 1695823) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 13892911144) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 136904298930391) (lf 140203773386943)) (node (node (lf 103914654638235) (lf 131954281152576) (lf 103914654638235) (lf 103914654638235)) (lf 12953559227) (lf 140202833862871) (lf 3522845)) (node (node (lf 55528088969221) (lf 125358687682646) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305052832) (lf 66527500509225) (lf 3244383))) (node (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 62128917192721) (lf 2056371)) (node (node (lf 7896026202252887867526) (lf 116559775957036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 14832853203) (lf 141303419248833)) (node (node (lf 4228112407) (lf 15435874371) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 1585320401323032608) (lf 3522861)) (node (node (lf 100617059360931) (lf 139653278580836) (lf 100617059360931) (lf 100617059360931)) (lf 97926681115943859833552900) (lf 68726792478765) (lf 3539303)))) (node (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (lf 89464347826477860678582280) (lf 876623) (lf 69826572574827)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 121510330785941) (lf 206716307046456)) (node (node (lf 720660063086346376) (lf 126456051843126) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953443865) (lf 68725718556701) (lf 3178761)) (node (node (lf 53330676293661) (lf 17046683720) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117023) (lf 61029942616103) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (lf 102816082665643) (lf 7315529805) (lf 8855513644349823500462)) (node (node (lf 46730922074117) (lf 126454307012636) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 1540282755446259734) (lf 210015244632158)) (node (node (lf 120409073868947) (lf 12483264570) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 69825498701915) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 1695868) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238779568176) (lf 62129454243913) (lf 3440973))) (node (node (node (lf 112711552966797) (lf 14227767303) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416781) (lf 909391) (lf 141303419347153)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 1466515) (lf 136903762026649) (lf 9445881521099197104318)) (node (node (lf 121508719763613) (lf 589891) (lf 121508719763613) (lf 121508719763613)) (lf 103916399599773) (lf 140202699579551) (lf 3227943)) (node (node (lf 56627600613411) (lf 14362312790) (lf 56627600613411) (lf 56627600613411)) (lf 1153027620231053472) (lf 7449960491) (lf 3375457))) (node (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 123709085556881) (lf 991333)) (node (node (lf 18143619768329) (lf 126455380754476) (lf 18143619768329) (lf 18143619768329)) (lf 1396146674501730326) (lf 16846151899) (lf 1157561459784024256)) (node (node (lf 12819112095) (lf 16643981379) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 123710025113761) (lf 3424567)) (node (node (lf 6715398561535624495238) (lf 139653412798566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 68727060930605) (lf 3211631))))) (node (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 139654620758136) (lf 57727112241189) (lf 57727112241189)) (lf 963883583311200390) (lf 132507057873125)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 14295916691) (lf 17114800375)) (node (node (lf 10330428896601853558792) (lf 102266795671606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1107989974220161190) (lf 1810525) (lf 3285391)) (node (node (lf 12819095703) (lf 17047249022) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 9445746397716005126304) (lf 3391803))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 96768366002312) (lf 1794253) (lf 69826438324327)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 121510330671253) (lf 16712122584)) (node (node (lf 972865490711117960) (lf 105565599039546) (lf 972865490711117960) (lf 972865490711117960)) (lf 1414164371881812010) (lf 123709890928845) (lf 3260687)) (node (node (lf 87046200935750735069642768) (lf 15033172047) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866527) (lf 1612345848116068390) (lf 3342663))) (node (node (node (lf 92368641532038) (lf 12214255623) (lf 92368641532038) (lf 92368641532038)) (lf 129205167022243) (lf 14027432077) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 94569274638376) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 9076798002144061571222) (lf 141304358985951)) (node (node (lf 15944730714125) (lf 12885549120) (lf 15944730714125) (lf 15944730714125)) (lf 68723570860077) (lf 69825364418591) (lf 3522841)) (node (node (lf 1306066984232058915) (lf 125358553464916) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691421873) (lf 62129454227529) (lf 3408215))) (node (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (lf 130304812916909) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 1117015867454554264) (lf 141304358969537)) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864795044787617948) (lf 53332690051153) (lf 3506473)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 16846282987) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (lf 57727112241161) (lf 12101532530700077023300) (lf 132507057823917)) (node (node (lf 14026940557) (lf 10201194520) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 8043744303020015894674) (lf 17114783975)) (node (node (lf 84122774184073) (lf 12214403126) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3391749)) (node (node (lf 18144022470681) (lf 14362001480) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405487) (lf 13134568226422339960868) (lf 3350935))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1794243) (lf 132507192090855)) (node (node (lf 12013756563) (lf 13087506460) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 990909030104334484) (lf 17114816699)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 1008927827197329612) (lf 3490065)) (node (node (lf 123708011454623) (lf 15435874383) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751548590) (lf 130857387475110) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 12886007872) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 14295441557) (lf 13087604776) (lf 14295441557) (lf 14295441557)) (lf 132504104607889) (lf 123709622509781) (lf 140204578693311)) (node (node (lf 51131384569877) (lf 123158187999296) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311901) (lf 123710025195735) (lf 3326235)) (node (node (lf 24741763391523) (lf 14228095060) (lf 24741763391523) (lf 24741763391523)) (lf 106115557105825) (lf 66528037642313) (lf 3539287))) (node (node (node (lf 1302673) (lf 16107044871) (lf 1302673) (lf 1302673)) (lf 1062952877763674252) (lf 62128917192777) (lf 2023635)) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (lf 1458324) (lf 6376087579) (lf 141303956250849)) (node (node (lf 2080595991) (lf 15033983072) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 1585320401457348640) (lf 3326251)) (node (node (lf 127004935774371) (lf 131956697071716) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692805) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (lf 89464347826477860678582308) (lf 12101532530700077006856) (lf 1067481769849749676)) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (lf 62125695688749) (lf 119311307530437) (lf 16577781943)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 31339772715033) (lf 68725987057741) (lf 3482023)) (node (node (lf 35736342732825) (lf 16107044936) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 1876164) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 40133852209157) (lf 40133852209157)) (lf 58827831894059) (lf 1679437) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 188022797295686) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 9224227824150619963546) (lf 1008927826794610844) (lf 3227927)) (node (node (lf 106113677861009) (lf 16643981391) (lf 106113677861009) (lf 106113677861009)) (lf 9371806279240076607646) (lf 62129454243941) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 1105992) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 33538393350181) (lf 663631) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 116559507521576) (lf 30238247673875) (lf 30238247673875)) (lf 1499315) (lf 136903762043033) (lf 9445881521099734106334)) (node (node (lf 103914386186389) (lf 136352327729216) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 123710025162911) (lf 3178785)) (node (node (lf 10773348923200854310916) (lf 126458199326806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1153027620231151792) (lf 108807751488355205487820872) (lf 3277151))) (node (node (node (lf 1433735) (lf 1015815) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 101553901283135817486237712) (lf 1728691)) (node (node (lf 7896026205551489900678) (lf 117659287601196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 16846135515) (lf 1157564758855909600)) (node (node (lf 6375596055) (lf 15436636262) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 141302345490653) (lf 3309873)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 68727060930661) (lf 3228009)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347826477860678565896) (lf 876635) (lf 62129856929839)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 117112149942421) (lf 141303956299993)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 68725718491165) (lf 3195149)) (node (node (lf 35736342700049) (lf 14227767375) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309487) (lf 57731273252903) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 10201653272) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 5167947789) (lf 9372026984762365821102)) (node (node (lf 10182981046450943836164) (lf 131951865233436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106114751766697) (lf 119311441748119) (lf 210015244632126)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 69825498701911) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 17046683727) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779568160) (lf 62129454243881) (lf 3178833))) (node (node (node (lf 112161729937549) (lf 14228185172) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307651620) (lf 1712335) (lf 141303419347121)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 136904298930329) (lf 9445881518900173848766)) (node (node (lf 121508719730837) (lf 1597512) (lf 121508719730837) (lf 121508719730837)) (lf 12953559213) (lf 8265145767599913156766) (lf 3375401)) (node (node (lf 30239724216359) (lf 139652339056726) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620096835744) (lf 1630363545496281130) (lf 3408225))) (node (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 132506252353681) (lf 991317)) (node (node (lf 31337759301641) (lf 131952938975276) (lf 31337759301641) (lf 31337759301641)) (lf 11437260579666835849238) (lf 14967070875) (lf 3162371)) (node (node (lf 14966595743) (lf 16644595832) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 123709890961569) (lf 3473719)) (node (node (lf 8486285992611741450374) (lf 136355548954736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 62129722466349) (lf 3285391))))) (node (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 17046683772) (lf 26940786663433) (lf 26940786663433)) (lf 1035941177349128326) (lf 132507057873069)) (node (node (lf 82209907429036952849055752) (lf 105563317338136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 14698602707) (lf 16712130791)) (node (node (lf 10330428900450345598984) (lf 105565330604086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1107989974220161174) (lf 53332555817045) (lf 3293443)) (node (node (lf 14966579351) (lf 647240) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 9445746397715736690848) (lf 3522875))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (lf 11342758024) (lf 1925325) (lf 69826438291503)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 990910679573217476) (lf 17181909208)) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (lf 1414164371881811994) (lf 123709890928797) (lf 3293455)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 92369178402950) (lf 12214919222) (lf 92369178402950) (lf 92369178402950)) (lf 1053937981860438178) (lf 14832738501) (lf 62129856716849)) (node (node (lf 14295408787) (lf 100066832859176) (lf 14295408787) (lf 14295408787)) (lf 106114751733905) (lf 9076770979996205891734) (lf 141304358985919)) (node (node (lf 51129237069845) (lf 13893107776) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3195163)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 62129454227497) (lf 3424599))) (node (node (node (lf 647215) (lf 15301640199) (lf 647215) (lf 647215)) (lf 846773498580123788) (lf 53331750395977) (lf 1153054011731607728)) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (lf 12685041813) (lf 1794139) (lf 141304358904033)) (node (node (lf 2214846487) (lf 14362001475) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 53332690051105) (lf 3522857)) (node (node (lf 88859811120685952352403462) (lf 15033401440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728707) (lf 16040943787) (lf 3539297)))) (node (node (node (node (lf 106663500726406) (lf 3252619) (lf 106663500726406) (lf 106663500726406)) (lf 31339370061861) (lf 12101424440460528091144) (lf 132507057627309)) (node (node (lf 10805715081) (lf 13892780056) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 1744981) (lf 17114783959)) (node (node (lf 119307280507029) (lf 12214460470) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 53332555767885) (lf 3416479)) (node (node (lf 35736342749209) (lf 15033172040) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 15839568068) (lf 3375425))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 32438747504683) (lf 1925315) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 10469572636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 990910679573102740) (lf 16846250171)) (node (node (lf 10404368998033204142098) (lf 117660227125306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7010609527555859234970) (lf 1008927827197329564) (lf 3522835)) (node (node (lf 106113677893785) (lf 15436734566) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751548574) (lf 135255433986214) (lf 3490121))) (node (node (node (lf 42334217707533) (lf 1105987) (lf 42334217707533) (lf 42334217707533)) (lf 1417261) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 14295474325) (lf 11274879016) (lf 14295474325) (lf 14295474325)) (lf 7084346957107568115856) (lf 136903762043093) (lf 140204310388927)) (node (node (lf 85837127663781805736280084) (lf 125357211287616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 140202833862875) (lf 3375389)) (node (node (lf 24741763391493) (lf 139652204838996) (lf 24741763391493) (lf 24741763391493)) (lf 141300197728433) (lf 66528037642281) (lf 3391835))) (node (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (lf 1062952877965025420) (lf 53331750363153) (lf 2023603)) (node (node (lf 6715326495144419672198) (lf 11543314476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12617924756) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 4228112411) (lf 15301640259) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3375405)) (node (node (lf 100617059377319) (lf 136354743648356) (lf 100617059377319) (lf 100617059377319)) (lf 46734412128261) (lf 68727060930667) (lf 3457383)))) (node (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (lf 89464347790445215167578120) (lf 647245) (lf 1957999)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 119311307530389) (lf 16577650871)) (node (node (lf 88520954912905) (lf 123157516910646) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136297) (lf 53332555702301) (lf 3547567)) (node (node (lf 53328528777241) (lf 16643981384) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 15839568068) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616866) (lf 5436448837) (lf 140203773485287)) (node (node (lf 15944596496389) (lf 123155772080156) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 188022797295638) (lf 2089087)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 9224218816401005428890) (lf 1826911) (lf 3277079)) (node (node (lf 123708011454617) (lf 16644694136) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 57731273498697) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 1695751) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416805) (lf 647239) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 117659019165736) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 136904298930389) (lf 9445881521099734106302)) (node (node (lf 103914654638229) (lf 12885917760) (lf 103914654638229) (lf 103914654638229)) (lf 12685107373) (lf 140202833862815) (lf 3359011)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 1153027620231151776) (lf 7449976939) (lf 3318163))) (node (node (node (lf 1433759) (lf 1106044) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 101553901350691461298487312) (lf 137455463973042)) (node (node (lf 7896026205551422750854) (lf 123156845821996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973103861798) (lf 14832853147) (lf 1157564758855778496)) (node (node (lf 10805829787) (lf 16107044931) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 123710025212065) (lf 3359031)) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (lf 116561924366530) (lf 62129722662957) (lf 3441003)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 1812127763) (lf 10201563160) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 121510599237829) (lf 140754200477912)) (node (node (lf 972865490711134356) (lf 136351656640566) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524816023577) (lf 123709890978005) (lf 3162383)) (node (node (lf 53328528744465) (lf 14228774996) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 10470088732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 100344827939109294114897932) (lf 9372022478413690945710)) (node (node (lf 10268876947) (lf 136349911810076) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 119311441649815) (lf 210015244501054)) (node (node (lf 981886983952629915) (lf 12885450816) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 53332690001951) (lf 3424537)) (node (node (lf 1335331) (lf 17047347326) (lf 1335331) (lf 1335331)) (lf 11806208975238779502624) (lf 66527500755017) (lf 3375445))) (node (node (node (lf 112161730035853) (lf 14362001415) (lf 112161730035853) (lf 112161730035853)) (lf 90673421238059478307651596) (lf 1695943) (lf 132507057660081)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 1117015867454570708) (lf 9408965512754617893054)) (node (node (lf 8117288054694580748428) (lf 1695811) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953559197) (lf 9371954918371161129118) (lf 3408169)) (node (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 565315) (lf 16040960235) (lf 3440993))) (node (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1008921229322190992) (lf 1024101)) (node (node (lf 84626873552489231146975240) (lf 136350985551916) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1396149973036613654) (lf 14698569883) (lf 3195139)) (node (node (lf 10671579287) (lf 1015875) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 9445746397716005191888) (lf 3506487)) (node (node (lf 8486322024707362447494) (lf 16107143280) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 98530627489893313900199942) (lf 68726792429613) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea504c66f05d1 0x27f419e8369054a 0x15b2505c93911fe 0x15ca506c50b0a72) (w 0x12da28bc46b0a2e 0x168a507c0df0a7e 0x168a508c1e50c42 0xd741744a1383c2)) (q (w 0x285e3bb82f8942b 0x1c2250cc6791331 0x199a384c0030e16 0x164250dc47d0596) (w 0x19e44cb4a1d8bda 0x14ce2188532943f 0x107c380880f0f69 0x2c41774a218006))) (q (q (w 0x1b403783aa9447 0x1f0641287c0944b 0x1c02513c7170f31 0x1c0e00187018e06) (w 0x1a437f881f0e41 0x4ac0948a298006 0x28ae0a8814f00a2 0x204c516c8150f25)) (q (w 0x28c64188776945f 0x28d617b8a338f1e 0xc3c14e81e10772 0x28e641887ea946f) (w 0xbb251dc0410455 0x28fe16a8a3d819a 0x208a520c4db0d45 0x29163c88a43904a)))) (q (q (q (w 0x1642523c6850d41 0x71c1004a498c1a 0x293628c856c9497 0x1ca6034870b0e51) (w 0x33c17747a58f4a 0x1c7c40e871a949f 0xbba01fc069007e 0xc4083471b8676)) (q (w 0x12142544a518316 0x12042604a538182 0x295e418878e94ab 0x1f1a52cc4830ced) (w 0x297641a8a5b902a 0x7c42d74a5f896e 0x1dee40a877a94c3 0x1afc17c8a63906a))) (q (q (w 0x2996188837501ba 0xb6c533c2d9001d 0x29ae38b883a94d3 0x15b2536c1950785) (w 0x1f0c25b4a6f8a7a 0x29c0774a718e32 0x20544094a7382fe 0x29d616a83069027)) (q (w 0x20d253bc2d505d1 0xf023f6c7ed102a 0x20c44174a798636 0x29f633a82e894f7) (w 0x29fe289819b0ad9 0x1a923c0c7170f01 0x19d41764a818d12 0x1afa542c4a91507))))) (q (q (q (q (w 0x20ba3ccc79914d6 0x14f45324a5794ae 0x1a24345898d121a 0x2a1e52b86bc94d7) (w 0x2a2616d80c705d5 0x2002533ca6705d1 0x193435d8a8b94f6 0x2a3e5218802951b)) (q (w 0x263a548c6c50ced 0xdd429e89430de2 0x1a144cd86bd0d76 0x1a2c4868689131a) (w 0x2a4e4cc8679132e 0x65418883750779 0x14644c786f11286 0x2a563c788210d6a))) (q (q (w 0x1bb44a18a6b131d 0x2a4c30f89950dde 0x243454a8719105e 0x1a1c345899b1326) (w 0x17b425186a50d0a 0x222c45785910b2a 0xba406680cf0676 0x1a044c58a6905da)) (q (w 0x19e44cb867f1322 0x20be4ae88551332 0x131a534c5df0b51 0x20943ee4a6b8902) (w 0x136c3524a939046 0x1f8e3f287e2952b 0x2a662b68a978f2e 0xbb254dc6870d41)))) (q (q (q (w 0x1a7a54ec0c705b6 0x149c2544a9f89ae 0x2a8e3c783bc9543 0xbe2552c6090b21) (w 0x374553c3bd1466 0x2aae24a85949553 0x1a7a556c6870d3d 0x19bc3504aaf8d0a)) (q (w 0x20bc559c2ed1563 0x2ade33782ec956b 0xc14184818501e1 0x2aee16a82ec9573) (w 0x107c390881f0f65 0x20c439d4abd80d2 0x2afe08187778eee 0x1afa560c82f0d41))) (q (q (w 0xd4c4948ac386fe 0x20d408183111286 0x1f1c38c87130e76 0x65c29e84b70f86) (w 0x20c44004ac581ba 0x2b2626b86a6958f 0x26344868ac5131e 0x1a14344868b1336)) (q (w 0x33c44588af1582 0x20bc55a80b1019a 0x2b0616c82e8956b 0x2ad442a895d14cd) (w 0x133c3514a67953a 0x19bc1754ab58d12 0x28c43ae4ac5819a 0x2b3616c82ee9597)))))) (q (q (q (q (q (w 0x28da567ca7b0fb5 0x1a044cc4a3786d2 0x299e5338ad19316 0xeea569c68b0d45) (w 0x1b8c4e54ad5950e 0x48256bc9c3139e 0x19cc1744ad9819a 0x249c424800e95b7)) (q (w 0x249e24280ae9093 0x2b7642e899f00f9 0xba24b2c965001d 0x15442814adf85ae) (w 0x2b8e15e822095c3 0x2b9616d80bf05d5 0x1dc2573c0c7124d 0x207c3a34771904a))) (q (q (w 0xf02574c7330e8f 0x1a3c2624aeb945e 0x1f7a577c55315db 0x120c25447138e26) (w 0xd3c1a1893a95e3 0x1fa641287e895e7 0x1d4a57ac2b700f9 0xe4c18147538e2e)) (q (w 0x9fc0bd807c95ef 0x2bee3f2882a95f3 0x2bf60f582df0605 0xe4c57fc66f0615) (w 0x1f257bc1ef15ee 0x1f742b94b01871e 0x7ac16f83089607 0xc1c3358332960b)))) (q (q (q (w 0x2c265338996960f 0xce2517ca2f0785 0xda41dc4b0b8d5a 0x2c3e38a8816961b) (w 0x1d42588c1f1044d 0xa1403e4751904a 0x2c5611e82689627 0x1f258bc68b0d49)) (q (w 0xe2c1834b1983de 0x1fae56387ea9637 0x1f2563c2c90455 0x208258ec3990736) (w 0x13ac2b74b1f94f6 0x1a04501456f89da 0x1c3e3878b029643 0xc1a08ec0cb0239))) (q (q (w 0x5ec5894b038742 0x2c4e0bb8333066e 0x2c02591c53d0d7d 0x1c2c3dc438d871a) (w 0x2c0611e83368e17 0x1b62592c37f12b1 0x72a593c5530d1e 0xe9403e4b2983ae)) (q (w 0x1a4418343a38746 0x2cae19e893a874b 0x107a1cec39d0661 0x1a5c1834b2d8f66) (w 0x2cc630f864a965f 0xcca1cec23b0739 0xe7403e8131073e 0x2cce1bf82f8873b))))) (q (q (q (q (w 0x2cd614582810451 0x60e0c184fd0abd 0x1f227ec81f0dfd 0x16aa59bc2cd0576) (w 0x166c35e4b3983e2 0xae403e4b3b85ee 0x2cfe2f28676967b 0x1f25a0c3750775)) (q (w 0x19e44604b4381ca 0x2d1e1fa84a6968b 0xf6a5a4c35315bd 0x1f0a5a5c1b5058e) (w 0x1bbc35047c39062 0x7842e18218969b 0x2d4624e83f6969f 0x2d4e011802505f5))) (q (q (w 0x1bc16183b507b5 0x2d5e0f082f696ab 0x2d662e8846d0825 0x1cfa5adc2d50611) (w 0x1f943a14b5d945a 0x40c5b0c81916bf 0x71c1264b638d36 0xdec17b424d8506)) (q (w 0x1c143db4b6583ba 0xcf41dd4705883e 0x2d9e0e7821c8f6f 0x8825b4c1eb0609) (w 0xb2433441118222 0x2db626e86a296d7 0x65c5b7c03d0211 0x2dce073830696e3)))) (q (q (q (w 0xef25bac4d50d49 0x1ed420f4b77832a 0x2de619f8b768f6b 0x15ca5bdc0eb0611) (w 0x28b43d54b7d88da 0x68420a83c116ff 0x28b43b04b8188da 0x86a5c1c3c1145b)) (q (w 0xda40f08b571596 0x2e1e05c8b70970b 0x1d825c4c44b0b2d 0x28b410e4761902a) (w 0x28be517869a9717 0x7c41824b8d8336 0x1c5638a8762971f 0x2d5a3b1cb0f0ec5))) (q (q (w 0x285a587c7930ef6 0xf6a38cc71901ba 0x3341754a1786ce 0x2e4e1fe85a09723) (w 0x28ba390c72100d1 0x1d125cac2a5063e 0x205439f47178e2e 0x1d0e57d87428e7f)) (q (w 0x15ca3a2c4a30b29 0xad403e4afb832e 0xff42d24b978586 0x2e6e06e82f89733) (w 0x86a5cec1eb1571 0x134c3514b9f83ae 0x28a25d1c6f11743 0x2e6a5d2c0d901aa))))))) (q (q (q (q (q (q (w 0xc441b483b91466 0x2ea61ac82e8974f 0xbc25d5c66b0609 0x1f7c2b94bad86be) (w 0xbb433a84aa975f 0x2ece33a82ee9763 0xf0a5dac46f0825 0xbba5dbc10716ba)) (q (w 0x107a5dcc2d706ae 0x120427147b98f72 0x1a925ddc4ad095e 0x45c0214bbd8d0e) (w 0x1c3c4114117811e 0x1c4c3e3470f88da 0x1e9a3e3c56d0e27 0x16a2411c4b50f86))) (q (q (w 0x1e7a5dfc68d0c62 0x1bf4001479f901e 0x14e425a46fd903a 0x2f0e2f382469783) (w 0x2f1606985370989 0x14be29a84250a5d 0x14d634686310b55 0x27b25e3c46d0ca5)) (q (w 0x199a2ffc5ff0bf6 0x14ca5e4c46308ba 0x19ac36d4533884e 0xb1c57a46db8dba) (w 0x233c2e089928dbb 0x174c2df88dc95eb 0x19c436a4af595ea 0xe541c9807c9797)))) (q (q (q (w 0x2f3e06984b6979b 0x13ce27984f10981 0x2c625e8c1ef0609 0x2c66183830501ca) (w 0x199a5e9c2330649 0x19cc1974bd58c62 0x1ff4392432f866a 0x1c960eb82f6866b)) (q (w 0x130e261866d0991 0x1326230845d0b0d 0xed23fec6370dad 0x164a1dac06f00da) (w 0x1a4c2d54bd78c1a 0x1c7c40e875497b3 0x75c114475580d2 0x15142a18abc8453))) (q (q (w 0x1abc120833097b7 0x3b4183424185ba 0x411b4bdd8d2e 0x14dc2604001825e) (w 0x107c385876c97bf 0x29ec408470b846e 0x1ecc40f87fa8edb 0xeb220fc41f0c52)) (q (w 0x1d221d6c3af00ee 0xebe09780030e02 0xcc2380c23f0395 0x8f419847498d5e) (w 0x1fee07583068f67 0x1e0a57cc09515f1 0x1e6c3c347839062 0x2f860f082188f0f))))) (q (q (q (q (w 0xbea37fc6ff0005 0x1ab436f4be381ba 0x13f43994be58d22 0xcd403444fd8006) (w 0x2f9e06e84b6866b 0x29ca5f4c5530b05 0x11840c14a738056 0x45e01481168307)) (q (w 0x11a5e1c2871785 0xac07940478052 0x101e1f2840681e7 0x101231fc4630c7d) (w 0x11842ae440587ca 0x158623085608abb 0xfe231ec4630c79 0xf9c24643f987c6))) (q (q (w 0x157e230855e891b 0x7ea100c02d0401 0x118c31d41fb805a 0x7f601681fc8c77) (w 0x292a0ffc02d03fd 0xac07a4a4b8506 0x3be01580ee81eb 0x3c207bc02b01ed)) (q (w 0x117423f40f18056 0x10e014804288ff 0xfda022c0290089 0x1a2c53a43f787c6) (w 0x2f961d08be494eb 0x11da070c02301c1 0x9c1ff447788aa 0x1006013840087ff)))) (q (q (q (w 0xfc2201c0270805 0xf7c1f943f187be 0x152622c854887e7 0x152a2a3c4590a8d) (w 0x116c314454b88b2 0x11d622a84748c53 0x79a315c45b0c55 0xf8c5a841e7804a)) (q (w 0x2c1e16e8b0696a3 0x28da01fc021007d 0x19f45904a37867a 0x2c4e03c8b1297d7) (w 0x107a5c2c30f1709 0xb741ce441f88b6 0x2d560368b54873b 0x28aa5d2c0231749))) (q (q (w 0x1c1c0014a2b8686 0x1c1e386801c8007 0x1a200ec7110039 0x1c7c034470d8e46) (w 0x1a639380688e23 0x21a38fc72d010d 0x1cbc05040878e56 0x7163ab81c48143)) (q (w 0x13ba21fc7bb087d 0x1fe42ee44ef8f9e 0x17763fb85dc8e47 0x1eb20e2c8310389) (w 0x20243f747279012 0x1cb640488068e57 0x1eba043c809010d 0x1f943e5472f8fca)))))) (q (q (q (q (q (w 0x1c7e3f2871e8eaf 0x1c1a3c2c8250f09 0x20942774707904a 0x1eae40a87aa89df) (w 0x1dca00ec8150039 0x1e6c3b347738f36 0x2863cd80a08ecf 0x1c423b4c81d0ed1)) (q (w 0x207c38e4711903a 0x1cc640f87308e3b 0x2cb237fc81f0dfd 0x203c3d1479b903e) (w 0x1cd640787348f47 0x1fd23adc80f0eb5 0x1f5c00147ad901e 0x1a63eb80688007))) (q (q (w 0x1d3239cc78d0e71 0xf8c007474d8f1a 0x108e211800e87c7 0x3a1f3c3e7001d) (w 0xf94007442f885e 0x10b6216800e87cb 0x3a3c6c961001d 0x23b400747af92ba)) (q (w 0x1f2e466800e8f77 0x3a3e7c985001d 0x22b400747d792e2 0x1fbe4ba800e8fcb) (w 0x3a3fac969001d 0x242c00747f79282 0x201e4be800e8ff3 0x3a404c889001d)))) (q (q (q (w 0x25b4007480f9302 0x3e4bc800e902b 0x10ca005c00b0865 0x2144219400d801a) (w 0xffe1f083fe8867 0x100a200c3e10801 0x115c1ff440387c2 0x100622b840087ff)) (q (w 0x1e32201c4570805 0x117c203478d90b2 0x101622f8404880f 0xf9240ec02d1495) (w 0x216421943e5805e 0x1ebe42a87ae8867 0x1f2a3ddc8430f75 0x21ec3e747cb9082))) (q (q (w 0x1f5e43487d68f9f 0x1fba3f2c83f0fc9 0x21843fa47ef90d6 0x207e42e89648feb) (w 0x1fe23fbc84d0fed 0x21cc40347f9908e 0x202641e8808900f 0x2052407c877101d)) (q (w 0x21bc007481590ca 0x20960398b12801f 0x29821cec35b0739 0x2c3fb48318d2a) (w 0x8f43c6807c907f 0xf8c256423b8476 0x210e09d842c9083 0x10b442182e5066d))))) (q (q (q (q (w 0xb8c19b48518d62 0x13dc358885110ab 0x4e428f8ae090a3 0x12b2430c4830d62) (w 0x10b243dc44d0892 0x2c2a172c2e505c6 0x101a444c2dd0742 0x22b626184c50d26)) (q (w 0x1d2611e87490019 0x1f62466c2bd07a5 0x1b9c33448ed8e52 0x17bc55e490b88fa) (w 0x29c07b49418536 0x18dc2d4495d82fe 0x77417b49618d1a 0x7640e6821292cb))) (q (q (w 0x134237871e92d3 0xb4603682d092db 0x25945d281d905ed 0xdc4ad898712e3) (w 0x40c0848033007a 0x1e3c3c98a310e7e 0x2d740844975877a 0xa7401e83c312f3)) (q (w 0x25d41b488e91252 0xc924bac0b9032a 0x11241fb497d8462 0x26162ca85911303) (w 0x292e343868913a9 0x2b86187831110fd 0x100a585c2a50ca5 0x862589c4570f4a)))) (q (q (q (w 0x86a596c1d9039a 0x2fb65d281dd0522 0x10541f0845707da 0x1d743d38b2d0826) (w 0x1d844024bef807a 0x194a5f9c65317e3 0x1cfc5d74bf58542 0x1d5c25c4baf88da)) (q (w 0xff406e8bf78efe 0x27e44ed837f16ae 0x1a143438689140e 0x4143bb8b3297f3) (w 0x2ff60ec8ba497f7 0x201a5ffc22f1451 0xeba600c00d0016 0xc9c35f823109da))) (q (q (w 0x141c2a54c03864a 0x11bc3e985730ae2 0x25a406c8ba50e06 0x25a65b28a2a8fa7) (w 0x25a2602c03d17f5 0x1c540a88b2d009a 0x1cf43a08a310ea2 0x144c0cb8b710e76)) (q (w 0x25a601e80b9062a 0xc544cc8bf90d41 0x27fc2e8896897f3 0x255c37886ef13ce) (w 0x266443a897f1372 0x25a649d88c117f2 0x24ec4b483431181 0x2fe60ee8bfc92d3)))))))) (q (q (q (q (q (q (q (w 0x25c25acc03d16b1 0x25c25fec96b134a 0x15cc249845507be 0xcc01b8bfd0a26) (w 0x2ff605c81090206 0x301e006800b0fc9 0x3026006800b1091 0x1e4c39f8b6f1331)) (q (w 0xc544b88b329817 0x2ebc5c3497186fe 0x1eda5c3c1970a26 0x28c45ab47b7853a) (w 0xc9c3c28790975f 0x303614e833d0776 0x15ca607c2d90ced 0x11b45b784150922))) (q (q (w 0x16aa248c03d0ba2 0x29ec35e8c118c2e 0x6842484c138f1e 0x1eac3f18490982b) (w 0xc3b58236982f 0x8de2358abc8007 0xfb43a087270821 0x30c17543ed8212)) (q (w 0xfb260dc2db1833 0x8244b88b130176 0x3645ab8b9b0552 0xda417b81dd1666) (w 0x304c1e043ed807a 0x2e6c52581a107da 0xda417b81d716ae 0x304e16c880e87db)))) (q (q (q (w 0x2b60b082eb015a 0x30c60ecac1101d 0x30861b180ad183f 0x65405c8c0b16f1) (w 0x227c5708c211182 0x16544f84c0b86d2 0x2e021f5c3e907d6 0x2e0601e82ab0ba2)) (q (w 0x25c2605cc0b1399 0x27fa030cc0300c2 0xfb42488a070dc2 0x21d44e681a11332) (w 0x1eac39f89b912fe 0x27e43cb87e30f26 0x1edc3c78a3116ae 0x1d343ec43ed86d2))) (q (q (w 0x364276812f0a8e 0x2ccc60686bf01aa 0xfb44f386e3140e 0x1e3c5188b9b14f6) (w 0x292c34f83690f6e 0x1e3c5188b9b16ae 0x50444f83690f6e 0x2ec03087d287db)) (q (w 0x684083810901aa 0x134c4cc89e7007a 0x21d44e6814107da 0x29ec14e89b912fe) (w 0x1f8c3c987610e7e 0x1e0c19e89650f2e 0x1e3c5188b9b13b6 0x18644f83690f6e))))) (q (q (q (q (w 0xcf403089751181 0x227c49d8c0b1202 0x201a030cae1139a 0x2c4178433d8186) (w 0x1860308a0287db 0x188c17b8a630d79 0x176c000449183ba 0xc9435f86bd09da)) (q (w 0x1dec3c28835064e 0x3441f40018ef2 0x17444a147d3928e 0x2ec30d8a208fb3) (w 0x2dbc35e85070a1e 0x1f843a088370ae6 0x1a0c4a7450788da 0xc540cb8bfc907f))) (q (q (w 0x13413049658ac6 0x8c40e24975853e 0x2ff62438676838b 0x2af2601c68313dd) (w 0x1af430d854108e6 0x15cc3bd853b106a 0x1f6c4b285170ada 0xc54248873b0f7e)) (q (w 0x265a3dfc513032e 0x174410e49658ba2 0x7421f4c0b807a 0x11ac287805307de) (w 0x25c439480330f72 0x7618a8b3301b2 0x21c027804b1441 0x67c23981090e82)))) (q (q (q (w 0x72027c2a1006e 0x3540278971039e 0x42200ec3151666 0x2af2029c037033e) (w 0x21f7c53b0a82 0x1e243b5874b06a2 0x15043888069066a 0x1efc41a80530d7e)) (q (w 0x1dfc518877b16be 0x618a837f0922 0x141c35f85670925 0x1ea43938a7b0f82) (w 0x174423684150f4e 0x7644cc803d07d6 0x459982f701aa 0xc544dc897f10ea))) (q (q (w 0x281c1bf86ef13fe 0x255c37889e70dca 0xd462e889988003 0xfbc2fe846b0ca6) (w 0x14c35f86bd0c36 0x1dec3968b5f106a 0x25fc43a877d0efe 0x2fba1f5c2a11372)) (q (w 0x14e18a873b00a6 0x7402785fd07dd 0x1afc35e853b0c36 0x1744236805314f6) (w 0xbdc06a81d91332 0x21d400083eb1666 0x1bc44f389b912fe 0xdfc37789ff0922)))))) (q (q (q (q (q (w 0x255c18a86e5140e 0x7650183ed0003 0xd7c00080b91181 0x65018957003a) (w 0x2e6c5ab8a4b0d41 0x266406e8c04803b 0x13e18a84d313b6 0x276c35f8a5d17cd)) (q (w 0x1a8c2c186890a6e 0x72027c37f009e 0x1a24350401d862a 0x20d435f853d13b6) (w 0x13c4f3801d0ef6 0x2b200ec93b06fe 0x2c405c88c106be 0x25a460f8164809f))) (q (q (w 0x2c74161808b1202 0x21dc4dd83dd07ae 0x255c027801d140e 0xd7c4b48900803b) (w 0x764ab801d06ba 0x2012027c1e10b49 0x1e8c20040538f56 0x400e408b8e1a)) (q (w 0x273444f893b1406 0x187c35e400180c2 0xfa41fd840c803b 0x17b430b858f0b52) (w 0x1c9c39686530ca2 0x2b63f1857280c3 0xfae237846707dd 0xfb61dd8a570039)))) (q (q (q (w 0x185c326440186de 0x297425a443f8bda 0x18f2248c6bb08d7 0x141e2d485af0516) (w 0x1eac39f831b1829 0x143e3cb87e30f26 0x202a2b3c33b14ed 0x157c260474b8fc6)) (q (w 0x1c5c60b476b81da 0x194440688051016 0x143c1e0478988da 0x1efe18d82ab0342) (w 0x2444006800b0ff1 0x6840ca88b692d3 0x2fbe34586a092e3 0x614602c0a301e1))) (q (q (w 0x18ea606c3050612 0x34c0824c158bbe 0x75c17683090162 0x2c8a60bc2d50436) (w 0x1c5c60b4c1f86de 0xde43864c218ece 0x185c2d44c2386ee 0x1dae3b584c6984b)) (q (w 0x309e342868b1245 0xc32614c5b3135d 0x305a615c1d701a6 0x2de2616c03d0ba2) (w 0x2a2c3264c2f86de 0x16f430f8a8c9863 0xe0e1c186be951b 0x79a619c61f0d75))))) (q (q (q (q (w 0x17445e34c358eb6 0x30e61af8a76986f 0x194430f806113f1 0x11b42b987e10e5a) (w 0x65c28989990ba2 0x1a0c4f88c391182 0x1a2c44f86f113ce 0x1d84616899880c3)) (q (w 0x159c1dd87930e7e 0x1844ab831b06de 0x29da030c68b113e 0x24044ab8c2d86ba) (w 0x18603082a10556 0x6841e1850f1331 0x279c18d82ab0ace 0x281c37286e312ae))) (q (q (w 0x2734350889f00c2 0x186490868b1276 0x2fba287c395166d 0x2c41764c398dde) (w 0x1e4c39f8b6f1877 0x279c1b781a1077a 0xb5437086ed140e 0x1a8418d85671332)) (q (w 0x1844ff8c3912ae 0x227c49d8a030d16 0x12e2000c0011242 0xdbc00e406181fa) (w 0x30f616d82ee81fb 0x1a7a5d0c6891741 0x44714c3f8d12 0xe0431186bc8003)))) (q (q (q (w 0xe0e2a083828c47 0x310622d84590d75 0x5ae0b4816b0d7d 0x40a27ec4fd01c1) (w 0xeea621c18f02ea 0xef2622c29706d6 0x15c2623c18f06da 0x19da624c45508b2)) (q (w 0x204c34d4c4b87ce 0xaac575869a989b 0x840834aeb8b9e 0xf410c4c4f8046) (w 0x314e1b787b698a3 0x1c0c390861d0f69 0x30c404461d8dfe 0xcfc0cd83bc98ab))) (q (q (w 0xa8415588ea98af 0x316e0eb85a298b3 0x317601b81930211 0x1e4a62fc3e90b2d) (w 0xef2626cc53189a 0x2c4074c618342 0xbe2631c9bb001a 0xb6c6094c6586fa)) (q (w 0x319e33e89cc9827 0x30ac10d40018002 0x31ae01e899898d3 0x41a0f3c1e70435) (w 0x70410d4c6b98d6 0x63c1de4c6d843a 0x31c62e9899898df 0x74e01981d30439))))))) (q (q (q (q (q (q (w 0x41a639ca491201 0x6743864c6998d2 0x7563ac81d498eb 0x1d6617b8bf905f1) (w 0x2fe60e681d90429 0x1c0c5b3c03316cd 0x143c1eb4bf997f2 0xe4084450f87ba)) (q (w 0x31e633e88d498ef 0x2af263dc2a51189 0x31f64d4896f10ce 0x22925a9cb531089) (w 0xe9263fc35f06ba 0xd8c47b43a5872e 0x6741e14c81916e 0xb643e74c838552))) (q (q (w 0x1af2643c2db190b 0x19e40004c8986fe 0x322e16d88088003 0x16aa646c2d91011) (w 0xb644244c8f83ee 0x324e1748c9185b6 0xeea647c695191d 0xf0a64ac29706ee)) (q (w 0x326614e8c978342 0x75264dc2f50435 0x36463241d58dfa 0x3276061881e98cb) (w 0x15b264fc5191165 0x2c720b3c16702ea 0x2c761eb83dd0586 0x1652201c4030825)))) (q (q (q (w 0x30c3f74ca187d2 0xb6c33b4ca39176 0xdec386448b8916 0x298c00e4ca586fa) (w 0x32a61bf8ca796ae 0x2e6a655c6e5148d 0x32be5918cad94c6 0x6340a74cb186fe)) (q (w 0xb64403418d8252 0xc6c4834cb385b6 0xaac5364cb5862a 0x32de1b18a7694db) (w 0x1eea60cc3631831 0x275265cc8a51836 0x1dfa5d1c9e11746 0x2fdc17d4cbb8eae))) (q (q (w 0x2c761ae8b1c997b 0xc6c05c819516dd 0x16a414581fa997f 0xbaa660c6870b5e) (w 0xd741ee4cc386be 0x1a242704cc5858a 0x2e92663c6a70d42 0xbec10d81cf053e)) (q (w 0x170c0f08b4f165a 0x2c455d4b4f807a 0x32c2665c1091993 0x14f435d4ccd862a) (w 0xff462f8410999f 0xcec6494cd18b86 0x334e39f87de9927 0x2a2e35d8a8b0c95))))) (q (q (q (q (w 0x29525a7c315169d 0x3345dc4cd58aa6 0x33663c08b5699af 0x78418785a50fe6) (w 0x1d5c25b4cdb8b86 0x37417e8cdd8efe 0x36c06b8a2899bf 0xb7c17083e299c3)) (q (w 0x339612281ca99c7 0xc1418381f91685 0x2dc0844b43979a 0x153c2c140338066) (w 0x5e40774ce78a3e 0x77c3d283fe99d3 0x1c823d2c5a30b42 0x5440b780570e3a))) (q (q (w 0x3740814057829e 0x2c6e16e8b1a82df 0xf042d1872b0f29 0x29d4184836703ae) (w 0x10243284ceb85aa 0x1cfc39685a10212 0x1e3c3c987951472 0x33b61ab82e88813)) (q (w 0x1bb434f4cef85ae 0x2cf61658b3c99e3 0x2f9a679c1c7048d 0x1eca5f3cb9b1976) (w 0xa0c67947b385c6 0xa2414586d69977 0x1a242678a5499e7 0x33de65b88ea99eb)))) (q (q (q (w 0x194c67cc72d0f29 0xcec1744cfb877e 0x33fe1a08c9299fb 0xdcc680c1910779) (w 0x341601e84149a07 0xf0a683c6791275 0x14dc4564b8b9716 0x32441764d0981a6)) (q (w 0x343616c83e29a17 0x343e1768bb105b6 0x1642688c3fd1979 0xdcc5144a6994d2) (w 0x12a422383f89a27 0x345e39387e09a2b 0x1d2e2b9874b0ca5 0x3466499867f1275))) (q (q (w 0x1a9a68dc7930771 0x1d5c3f84d1d89ba 0x2d5c51983c09a3f 0x336e1fe8cda9a43) (w 0x72691ca7b1645 0x1bb4492893706ea 0x1ad428c89310de2 0x1f1452d8a43106a)) (q (w 0x24bc06e83fd0972 0x1a24482893d126a 0x2c5c49486850d0e 0x16542f684a30d4a) (w 0x33445488850b22 0x24ec340892d019e 0x342c64882e90676 0x24b60cb81029253)))))) (q (q (q (q (q (w 0x24a435387451a15 0x2e72494cd19130a 0x120433b492f85b2 0x24a46838938973b) (w 0x11b40cd874a9253 0x2c3c5a0474b8a26 0x324615583751273 0x2612683c2ab1681)) (q (w 0x1ddc0824d0b891e 0xb1c1ee4d1985f6 0x1fc43ab84b49a4b 0x1682694c5a11a4f) (w 0x68453c4d2b8fd6 0x34b62fb864c94f3 0x34be23685d10ca1 0x1e3a698ca3305f9))) (q (q (w 0x18fa699cc6114e2 0x110433486610502 0x11cc11b46618b1e 0x34d61fe846a846f) (w 0x129a69bc1a30781 0xa3c1114d398902 0x12fe25f85ae9a77 0x15c269ec1f116b5)) (q (w 0x28c0774d3f952e 0x131c26081871a83 0x351623685709a87 0x16946a3cd1f0975) (w 0x352e1a583ba9a93 0x12ea5d8c0cd1761 0x2aba6a6c6bf14ba 0x187c5c94aaf8dca)))) (q (q (q (w 0x353e0668d0e9727 0x16d46a8c61f0b41 0x355638984b49aa7 0x355e2dd83fd0825) (w 0x356600e87ed0b4d 0x1a926adc4dd0d49 0x75c2d34d5d899e 0x35860518aba9abf)) (q (w 0x2cc26b1c1971499 0x41a6b2c46d0b76 0x29d26b3c3bd16ba 0x18843284d6981a6) (w 0x1f0c25a4d6b8b7a 0x12461fe84909adb 0x15726b7c4d7162d 0x2af26b8c6db0d56))) (q (q (w 0x1a9a29cc53f0a72 0x1b945204d738de2 0xc3c6484d758d0a 0x35de37686a69923) (w 0xf0a6acc61f1ab1 0x1a9a6bcc2a90346 0x32c08f4d7b89aa 0x75c1114d7d835e)) (q (w 0x1a143718b6c9aff 0x1a1437086a09b03 0x7430f8c309b07 0x33c5d98aa09b0b) (w 0x1c0a6c3c3631767 0x326c0834d898166 0x105264dc7170ece 0x326a029c65300a6))))) (q (q (q (q (w 0x2ec37f4c9b862a 0x2b2c17e40b5816a 0x1a1c2d74acb8436 0x30c661886bc9b17) (w 0x36363ae8a3105ed 0x22b2550c0cf1541 0x1bb45d04d8f81a6 0x3741fe84b89b23)) (q (w 0x3656278855e9b27 0x29ac6a181870952 0x1204267868919ea 0x1afc567856c9b2f) (w 0x366e0f082fa9b33 0x7ea6cec7571b25 0x1c5c41d4d9f8512 0x36860d08b23020e))) (q (q (w 0x1df46d1c72b0b49 0x369e51387cc9b4b 0x36a652d88350d7d 0x122407781850db1) (w 0x154c26084c30ce2 0x344606e8d109b57 0x3ba6d6c6f11741 0x1f0c25d4daf830e)) (q (w 0x36ce66981069b63 0x28a60ee81d91451 0x2e6a2a4c7d10a91 0xff425d4db58eee) (w 0x25062fc89409b6f 0x2af26dcc4cf1501 0x1bc0214dbb8c4a 0x1a1437186a09b7b)))) (q (q (q (w 0x37062da8d849b7f 0x2a7a6e1c7c31b25 0xbea6e2c6e30d0a 0x133c25442298452) (w 0x24c0214dc78902 0x372e23286669b93 0x37362a986e70da9 0x88a6e7c44b07ed)) (q (w 0x3940914dd18592 0x1bf43ce83f09ba7 0x2d0e34a8b428dfb 0x5260a4814d0ae5) (w 0x39c34b84d114d5 0x1f4072830a829b 0xc2e16382b7179a 0x15b26eac46d0ad5))) (q (q (w 0x293a6ebc50b0a76 0x2e6c44c4dd986c6 0xd0c1934ddb96ae 0x11462288b889bbb) (w 0x118c3478bcb0995 0x2ff25c4c45f08c2 0x72a5e5c6ab0d1e 0x230a5fec2850512)) (q (w 0x318a6efc93d068e 0x14f46944de18d62 0x2bfc1814d2987fa 0x2bfe2ef85908607) (w 0x1a1c534ca690a0d 0x301e4588c069bc7 0x274c0cb853d1499 0x1f8c33f889713be))))))))) (q (q (q (q (q (q (q (q (w 0x35841844de59072 0x2c426b0c1f105aa 0x1a9455c8de7822a 0x7c416a83090056) (w 0xc246b084bf1bd3 0x12fe35281f105aa 0x18f25bdc2e116f5 0x1b2418480ab167e)) (q (w 0x2ae1708305051a 0x2461118091044d 0x48a364c2df07c9 0x7dc1844b3f808a) (w 0x1aac36c4d6185be 0x5fc0784deb8a9e 0x68418d8b6e82ff 0x1ad409689409bdb))) (q (q (w 0xc1a4a0c2af029e 0x16d42d140e981d2 0x37be1bf82fe8b47 0x199c14585df0c7d) (w 0x1d0c0804df18cd2 0x118c23086d48e87 0x3a6074807c9be7 0x1fda6fac36305e1)) (q (w 0x37e60e48df785b6 0x3a61708bcd01d1 0xdfc6f78a631645 0x144c6cc4dfb81ba) (w 0x327e0618c9e9bfb 0x37fe4a486ef1391 0x38064a686ef13c5 0x380e37286ef1401)))) (q (q (q (w 0x248a702c38b07a9 0xf8a703c9590622 0x382625484a7018e 0x382e3fb86ef001d) (w 0x275a706c37f0039 0x254a707c94b0dde 0x254a708c6ed0de2 0x384e70189590dc2)) (q (w 0x38564ab86ef13fd 0x385e4a782a511f1 0x38664a882a511f5 0x386e4a482a511e5) (w 0x27fc70ecd83140d 0x2f3e3e18bce9c3f 0xba4710c2d90ff1 0x30c45c4e239836))) (q (q (w 0xd641754e258fae 0x38a61bf8b229c4f 0x2b7e19d8adf19fd 0x322a6e0c5f51b81) (w 0x19a2645c2e91582 0x189c35e4e2b8892 0x75c2d14e2d86ee 0xd9c40083051472)) (q (w 0x17d42da8dc10c9a 0x29c0bf45a38c3e 0x5fe16f8b68814f 0x3a5b4cd1f0971) (w 0x21bc26780c7125e 0x370634089c890df 0x247416a82ed10de 0x1adc70f8e130622))))) (q (q (q (q (w 0x21be34286a50dc2 0x12fc36584070995 0x29405184e114ea 0x1b8c3428005018e) (w 0xb5417680d1014b 0xc1270fc6850d4a 0xb4a717c1ef074e 0x203a169c2230122)) (q (w 0xb4c0f58c9d0d02 0x1b843728e1f06c6 0xbb405282e91c5e 0x387e34286a505aa) (w 0x38c655c8029044d 0x203c2ca867f0fad 0x133c2518e3103d6 0x1a9417680a51c3e))) (q (q (w 0x2222052c68505aa 0xc444864e1f814e 0xc444ab4e319286 0x2a4c35a4e339242) (w 0x65c28c8a938ae6 0xb6c06182ec9c6b 0x388616d8e209c6f 0xbb434087451225)) (q (w 0xc4433f89191c42 0x16542fa894e9c73 0x33c25188ab1c6a 0x38f634089489c77) (w 0x1fda71dc46d1c76 0x38ec17682db05b2 0xd1c4554e3b8d4a 0x2b046fb82e89c7f)))) (q (q (q (w 0x38e44a68e3b0676 0x21bc0528e311c66 0x1b8c37286850d4a 0xac0168308814b) (w 0x345668a84aa90df 0x2a4e28c819b1525 0x33fc1a58cef1101 0x33c64682ec9c73)) (q (w 0xd9471b86811122 0x28745494e3b913e 0x38ea720ce3908da 0x390443e836306b2) (w 0x225433f88971916 0x222c44f88871136 0x1b9437086e3014a 0x11b471a40a5948e))) (q (q (w 0x36966d282fe9917 0x33ee0d0846d19f5 0x38d648983111291 0x38ee48b83111299) (w 0x39064a583111229 0x177630c82330bb9 0x390e4a883111235 0x37c423e80430455)) (q (w 0x391616482230592 0x195c6f8cdf10445 0x3926049822a9c8f 0x18fc2138e4b88fe) (w 0x393414582229c9b 0x392a723ce470cd2 0x391c33186670886 0xb2454d8e451c8f)))))) (q (q (q (q (q (w 0x391a725c0a50dde 0x1a0c44b4e47814a 0xc4448c4e4d9122 0x38d43418e4f929e) (w 0x135c7258bef1c9a 0x1652726c6a71c8e 0x37c423c8e4d07ee 0x1a9c0528e4709ae)) (q (w 0x6141824df19536 0x36a425a4e478612 0x5541d681890a6e 0x331c06883590352) (w 0x221c450888306ea 0x227c6f286be82ab 0x22542ca887d0a7a 0x55426b84a3019e))) (q (q (w 0x221c44183fd06ea 0x222c45088931132 0x38ca079c0f30d4e 0xc4448c81558cfe) (w 0x16dc06e8d488313 0x14f40c4894f120e 0x135c2518e3b0b2a 0x1a04719418987fa)) (q (w 0x381c72181891c6a 0xbb40798e311c82 0x29410080091582 0x2a6c6f882b90d4e) (w 0x2fbc35086890cde 0x10c11340f39c96 0x37c416580f30313 0x223c188891081e7)))) (q (q (q (w 0xc4441e41a9928e 0x62215cc84d108e 0xae459e80f303ae 0x37c41658bef0352) (w 0x19742c840f39c96 0x1a0444842b98456 0x14f469a8b22875b 0xeb46cb8893198f)) (q (w 0x222c41e8599080e 0x3cc44f86ed112a 0x220c725888706ea 0xfda6a4c0a51142) (w 0x16542d48405099e 0x1a942c886550c16 0x19fc44b4da98d0e 0x352444c8da91bcb))) (q (q (w 0x3526079889f107a 0x133c063892f1011 0x2c5c55d86811122 0x3524345889f107a) (w 0x2e662db8b98907b 0x15ca6a4c7130975 0x132a6d4c46f0346 0x6226f8c48901d6)) (q (w 0x39360f581898122 0x2bc0618dfd1181 0x101c6f885370306 0xc2418381f106ce) (w 0x684407848901d6 0x255c43b8e4d05aa 0x2943408a0713ce 0x20f407986ed1c96))))) (q (q (q (q (w 0x327c0574e518d16 0x37c429b81831b32 0xc1c0f88367080e 0x207c24480eb0612) (w 0x21740d082d51c9a 0x273c4e68dff1386 0x19040528d5d1ca2 0x1a2c41e80f30dda)) (q (w 0x358c1fe8d548307 0x1f943f7885d8a7a 0x37a43fa88150f5e 0x1a2c06380cf0f9e) (w 0x2aea64fc6ed1576 0x138464f880f018e 0x1bb40528b171c9a 0x60e0c1883d01e6))) (q (q (w 0x24ba64fca430d69 0x16dc2d2492f8012 0x1fe41888e0a9abb 0x17b42c88e4e9bd3) (w 0x1f7452186b50cfe 0x22aa6f8c5191ac6 0x24a2728c8a70622 0xd1c1748e5385ae)) (q (w 0x2c8a6f8cdf10676 0xb646f44e55963e 0x39440678e3705da 0x36e4720853d1be2) (w 0x37a43408e349bd3 0x60c7038e331c76 0x392c07986ed107a 0x254a079c0a50c82)))) (q (q (q (w 0x10420c1c91d0622 0x1fc4397875700c2 0x187c2dd83e90b42 0x390472183fd0b2a) (w 0x38d426b8db9177a 0x38cc33f8e4f1a16 0x60c70386f91c62 0x2602030c0f3014a)) (q (w 0x2acc2ca85910946 0x187c69441838d4e 0x554727483d8b76 0x1302030c0610306) (w 0x316c18241558cea 0x2f7403e49819472 0xbc2024de9979a 0x2ae64378ab8880b))) (q (q (w 0x29a6f8ca5d199d 0xb741824e078d2e 0xb844034e318716 0x38ee3e184b89c6b) (w 0x12044ec4e4187fa 0xc6c5364e439396 0x392e56087ce94db 0x274a728c7930781)) (q (w 0x1f3a72bc991107a 0x39664df800d0016 0x344472dc1d70311 0x1a1c4fd8c271336) (w 0x3e4342868913ba 0x35cc34580f900c2 0x23c0224e5d89ae 0x32022c11f0242))))))) (q (q (q (q (q (q (w 0x3442090c51f0a4a 0xc544cd8e5f83c2 0x228472e8e6191ca 0x309c33782ed019a) (w 0x1a244ee868713f6 0xcec5044e5d8d0a 0x39965ae81029cc7 0x228406e831116f2)) (q (w 0xda417680b1019a 0xd5c4ac893d0336 0x2774613866f06ba 0x1ad2733c6850d12) (w 0xbe2734cc9704b6 0xd4c49e8a2b06f6 0x5440268e6912b2 0x28c43a88a430f26))) (q (q (w 0x40c39d873d0e7e 0x14644de88791306 0x17ec6454e69832e 0x2804736c99b1cd7) (w 0x39a418a88e501e6 0x1f3c45081bf01ba 0xbb405880c7019a 0x309c3378e671206)) (q (w 0x39744f4868913ba 0x282434288c31cc6 0x1032613c685140e 0x24b272ec46d0b76) (w 0x18142c8492d81ba 0x2adc0678c269cc7 0x399e0678ab6984f 0x2614734c68313e5)))) (q (q (q (w 0x1a146138e6f939e 0x34c0c5811e984f 0x36d66da81029ce3 0x101a739c681140d) (w 0x1abc6f04407805e 0x30064db8c009bc3 0x3152604c92b1811 0x33c64e4c558192)) (q (w 0x38067088e00993b 0x20925bdc69716f5 0x9c589482580da 0x306616d8c189627) (w 0x16c2672c2e319c9 0x1a3c6e645b18d0e 0x18607c80609b9b 0x397a708c6911c5d))) (q (q (w 0xc6c6414e2f862a 0x324e1a28c929907 0x35aa5c9c5b51725 0x1c49742998532) (w 0x1d261718748925f 0x1daa0ccc19912d9 0xc74575476b8d2e 0x2bae5258ba292db)) (q (w 0x3a237ec3df0df9 0xd3454940e9800a 0xfbe22c83ee9527 0x2f6a5d1c30f1a41) (w 0x8c6704bdb88b2 0x28a60128a2899c3 0x8da29cc4590a71 0x1a54055423788aa))))) (q (q (q (q (w 0xfae22c83ea8157 0x1d62690c53d1a65 0x116c30e4759862a 0x2fe618a8bf88c3b) (w 0x39123c4c5d10f11 0x16ec2044d338de6 0x33ae3458cea8813 0x16b24a0c33f1281)) (q (w 0x30226b5c02d005e 0x391635686a90d56 0x2e0225fc695097d 0xc6466f4b818636) (w 0x1986305866099bf 0x1a7a710c2d51c41 0x181c6314e5f984e 0x75c608460f8c1e))) (q (q (w 0x12046a18d149823 0x2e0e5c1821a9ceb 0x1dde083877705f9 0xda436c86ad1251) (w 0x1a0c4f84e7786ce 0x123c73dc9851cf3 0x307660d8c1c9cfb 0x2e943d084710805)) (q (w 0x41c05d80b501ba 0x76439f87ab0212 0x2e0c3c981e103ba 0xaac01e831b0782) (w 0x1d540d240b58ba2 0x182c3028c628177 0x76634685a8834b 0x100e37884d715a5)))) (q (q (q (w 0x1aca3aac0c91c4d 0x1e86625842f085a 0xc140e582850761 0x1a2c6ad43b19c8e) (w 0x356e29e8d989707 0x1a6a713c5190336 0x145435a4e7f863a 0x3a0e3cc8c609d03)) (q (w 0x3a164f983751231 0x1cde19a873701c1 0xd64743c2d7149d 0x3a2e33f89189d13) (w 0x247a42ac6af10a9 0x1a044894e8d8cf2 0x1a044904e8f9242 0x3a4e16b82ee9d23))) (q (q (w 0x41a74ac0690ffd 0x248274bc19f006e 0x110c3314e8d9d1a 0x110425744438cce) (w 0x3a663b68b228883 0x173c34d87631815 0x1ac41728b008ec7 0xbda580c35b026e)) (q (w 0x28e42d24e9b86fe 0x2ed601d8bb49d3b 0x3a7e4f986e113d9 0x28144f286e713f9) (w 0x248c37189169d43 0x2564371894c9d47 0x3a9e26a84049d4b 0x3aa64f685cb1329)))))) (q (q (q (q (q (w 0x3aa42e385d11321 0x3aae308800c9d53 0x14f41fe80dd1a99 0x235c46388dd10fe) (w 0x27e26a6c8d9119e 0x2ff41d94ead907a 0x21543578181073a 0x164006838d0746)) (q (w 0x2c041ad82e300b6 0x3aaa02cc23d000e 0xaac4f1439d8c12 0xe7413643b391b2) (w 0x16c02c874890ab 0x1660038b0106b6 0x273202dc2e31bb1 0x8f402c88551cf2))) (q (q (w 0x16c1ad80071602 0x308e61a8c228e93 0x2f7a140c2810c79 0x29ec6a98c3307f6) (w 0x39f44e64bdf9472 0x354e34089c4986b 0x2c0411e805910aa 0x1d2402d835b000e)) (q (w 0x236a02cc7490cfe 0x19fc4f6405b8cfe 0x1d2633f894e86b7 0x271242ace2f1329) (w 0x2382580c6810cfe 0x39f646488c70626 0x1012755c4d30809 0x135c72f4eaf9b72)))) (q (q (q (w 0x27ac72b89de9d63 0x3ace3c287789caf 0x26ea75ac67f1355 0x16a275bc9b70cf2) (w 0x35417d4eb98d0e 0x3af653b89109d77 0x2b024dbc679136d 0x19740c14ebf86a6)) (q (w 0x6545d34ec18446 0x3b0676089b69d87 0xd9c1b48e450dbd 0x3b1618f83ba9c8b) (w 0x10ac2108ec10c29 0x10a760c9b31376 0x1a94340899f09b6 0x197411580710d16))) (q (q (w 0x118c75c4ec797de 0x3340214ec988be 0x3b2e0388681133e 0xbb476582b90305) (w 0x1ec763820105b2 0x10ac21086151d92 0x3adc76089b31376 0x72c3c642b991a6)) (q (w 0x183475a860e9d83 0xae64d984290572 0x26cc214867f0c1d 0x10ac21086148c1f) (w 0x1232307c60f0b16 0x19dc17684a3097a 0xc140fe80090b2a 0x1ec58b82d514ea))))) (q (q (q (q (w 0x12363458ec90852 0x14f464b8da70969 0x268c447898907fa 0x1a044cf8cf5152a) (w 0x267a25ec45f08c2 0x223c54a86158d02 0x269c4df84bd0636 0xd2c5e486ed0dc2)) (q (w 0x30e44a382cf053a 0x80c03d80710d16 0xb3e76489af11e2 0xc3c1ba8a351681) (w 0x262225ec29d0696 0x185426d888f1c5e 0x1a9c35086891346 0x78425e89470dde))) (q (q (w 0x360c4df8ec9135e 0x69447882cf1222 0x10a430789ab0c1a 0x132215cc2b91366) (w 0xae475b42cf836e 0x12f63478daa8573 0x30a2307c0cf1759 0x117c23181d703c2)) (q (w 0x14f46db49b38cd6 0x2f261b48c56946b 0x26ba5b9c69716e5 0x118c7224da78b52) (w 0x16426d5c4610842 0xdd474142b98572 0x3916691878e9b6f 0xae64dd82b91d69)))) (q (q (q (w 0x1b6c6f986ad0755 0x1ec03c846108c6 0xb3e26e82ce9d8f 0x3b1e4df8c271d8d) (w 0x26ba765c1c703f5 0x3b3e41e8ecd9d92 0x26ba768c6811375 0x29043438c27107a)) (q (w 0x268c15c8ed1133e 0x223c768c9891af6 0x3b4e5f78911062a 0x251c345830f1221) (w 0x3b4c4d382cf16da 0xc545f789109da7 0x1f9a769ced3111e 0x3b444d34ed59842))) (q (q (w 0x2d244944ed1859e 0x301a76ccccd1daf 0x34640cb80b1175a 0x10ac21080dd0eee) (w 0x330c6034edb8852 0x267c0778b870146 0x3b6c4d18cf51712 0x37cc1b386731366)) (q (w 0x118c4df8c270db6 0x1e421584610842 0x2444769845f0852 0x262401e82b917de) (w 0x132a4d9ced1111e 0xd7c60d80ef14fa 0x33d44cf8b87180e 0x10ac23084210d12)))))))) (q (q (q (q (q (q (q (w 0x3b4c22f842900f2 0x2624768888f17de 0x3b644d140ef8572 0x24444d389b301de) (w 0x3be768888f17de 0x24444c48e2f1d99 0x3bc5d089a317de 0x30a2077ced1111e)) (q (w 0xb6448881fb1c5e 0x117c03d846305aa 0x57417649b38406 0x19bc4d9415d85d2) (w 0x2624447815d1367 0x1184264858509ba 0x5765d089a308ba 0x26cc174815705d9))) (q (q (w 0x5740d8888f1312 0x35120abcba11346 0xdd435c89111daa 0xd9c3c486db137e) (w 0x174401e87bf0342 0x30fc26a8989111e 0x118c3448cf5133e 0xaac769845f08c2)) (q (w 0x57615c80ef128e 0x268c15c8ecf1311 0x2fbc763815d82ba 0x55e0ab89a701de) (w 0x135c4c480b5133d 0x223c0dd81950992 0x114c03c807116da 0x55c603895f10ae)))) (q (q (q (w 0xae421084290856 0x2fbc4888ec706ea 0x269a05ac0ef128e 0x2fbc76380b502ba) (w 0xd344dd40b581de 0x2d434389af1922 0x301c5f789111d8e 0x1084077894702ae)) (q (w 0x2d615c84290856 0x19bc15c8cfd1921 0x244434389af184e 0x20f44c440ef8d16) (w 0x251c37889a702af 0x1a244d789a301de 0x2d415c8687184e 0x19343f58a1281df))) (q (q (w 0x187c2de82a10bf6 0x57450a88f082bb 0x1b944df89bb0572 0x1e320d8cecd016a) (w 0x6c4229c2d905b6 0x369a22ecebd0363 0x1acc24689ab0b46 0xa8453b83c906a6)) (q (w 0x10a4215846311e2 0x3bc10182b908be 0x2d437289bf1376 0x6c60d8891105aa) (w 0x6c60d8835d08b9 0xb5c3c6823b0395 0xd0460389291832 0x1c42158421069a))))) (q (q (q (q (w 0x8ee42c842900f2 0x26fc6d58b0f0775 0x7fc11d8c9108bb 0x24441878ec9135e) (w 0x3bc101807b14ee 0xae40d889470556 0x57422e423b9376 0x244418782b90556)) (q (w 0x26ec478834b14ee 0x6c44a380ef0476 0x353c447415d9d9a 0x135c4df84010636) (w 0xaac05a88590dc6 0xcec15c81b1128e 0x8ee76489af02ba 0x15cc602864319d5))) (q (q (w 0x290c3f18abb0d6a 0x3b0c3c887971222 0x1e4447831b14da 0x26bc2de833b0556) (w 0x33d44d182b91d92 0x66c28c845f08c2 0x1a044cf823b134e 0x301c0d889471256)) (q (w 0x10a4215815d06c6 0x136c6a740798842 0x1a044cf885900f2 0x28dc55d891080f3) (w 0x26fc37189a70342 0x2a54447831b0802 0x1e44788365019e 0x2d44958681133e)))) (q (q (q (w 0x6c44a382ab01de 0x3b244d7815d0676 0x1b8c4df40798572 0x193428c861f134e) (w 0x1e54521872d0d6a 0xee211dc2b90f22 0x24440cd830f1b56 0x26fc3718be5134e)) (q (w 0x20a4396864d0c3e 0x2a544cf851b0d6a 0x17ec11d8a6d111e 0xd641ab8c0711e2) (w 0x1184210846300f2 0x3bc05a84290856 0xcec0d889470556 0x3b244d785bd02ba))) (q (q (w 0x1a6a03cc9bb0572 0xbc205aca311022 0x381c18140ef8192 0xd34536415d860a) (w 0x1e603c8eb68363 0x9aa11dc0c91759 0x147435a426b8bda 0xaac1dd445d8bf2)) (q (w 0x13263098590891b 0x16444d5451b942a 0x1efe1a98a768f13 0x12d23f5c1c105f5) (w 0x434110485787fa 0x7ac0e5830904c6 0x32405f83650f1a 0x1e446982ed05d2)))))) (q (q (q (q (q (w 0x10c110410d85aa 0x1c43c681cb04c6 0xb5403c88d305d2 0xb5417483b706ca) (w 0xd8c1248ec080e3 0x10ac18480a300e2 0xb5417682e900f6 0x1852038c3b7021a)) (q (w 0x1c40f5878d018e 0xb5403c88d305da 0x1a2c4db40718646 0x1e22038c07100f7) (w 0x2f944df82d50b46 0x184c03d846308c2 0x33bc47882a50c82 0x10a421080711812))) (q (q (w 0x16ca038c2b90856 0x118c03889af03e2 0x1e4469807b08be 0x1ee22982ec80e3) (w 0x132203cc07911a5 0xae4320842b0842 0x165425183f6821b 0x26dc03d86a50842)) (q (w 0xbdc06681a884c7 0x88c34081d7133e 0xba441d82650f02 0x26bc1ba801d021a) (w 0x3b2455b8c270b22 0x98c33782b9076e 0x26dc03c80711222 0x28c3d040719d6a)))) (q (q (q (w 0x244453a817f05aa 0x1adc42c836706fe 0x1c44a38b491256 0x33c458407980f2) (w 0x1ad43408519133e 0x744198a43143a 0x1a8437889a700f2 0x19bc28d407980f6)) (q (w 0xae4320842b0842 0x26fc03c8071128e 0xae47648cab135e 0x1e675a8071128e) (w 0x117c2308cf50c29 0x1ec0ab89a280f7 0x1b5203dc2b91d9a 0x26fc61386e515b6))) (q (q (w 0x1c44a3846108c6 0x1a8203cc0790676 0x1e403d89a70de2 0x26aa086c071128e) (w 0x1f243958b930306 0x43434589111b26 0x36b44d18ecd0572 0x262437882cf111e)) (q (w 0x251c03c807b134e 0x353a038c9b700e2 0x1c44dd407989a2 0x1ee0d788cc80e3) (w 0x2e6a086c0d30605 0xabc1e141578632 0xff472e41a98346 0xc4c1b483ba84c7))))) (q (q (q (q (w 0xb3e53d801c8573 0x3372184c64b1002 0x1a1c54a44218a7a 0x276c6e389cc8853) (w 0x14ac2918c628857 0x15c2229c9cd1182 0x27fa22fc56d0872 0x382230c9010c1a)) (q (w 0x27e04f812f15d2 0x19da231c7150431 0x2f146a244c989f6 0x1ac4600451b8206) (w 0x14ae1fa86770d5e 0x1f22d1c1cb100d 0x1c41c6407d80e2 0x18560388b36871b))) (q (q (w 0xe8a3c4c0711631 0x1c457c43a380e2 0x21660388bcc8f1b 0x2e5a006c0710019) (w 0x1c4005488f80e2 0x143e038850e8017 0x2d0a458c0711679 0x1c458e48cd80e2)) (q (w 0x23c60388de891a7 0xc2a074c07101d1 0x1c4090430b80e2 0xe76038839c8243) (w 0x16236ec0710db9 0x17a40e5405980e2 0x15cc274854a80e3 0x24466d784c08bd3)))) (q (q (q (w 0x24ae0d08d3f0779 0x325a4a3cb290435 0x1b8c4f3495f854a 0xd9c1814989940e) (w 0x1bc437289e8933f 0x5ce0b981069347 0x269e4f986e313bd 0xc0a4d1c9a31d49)) (q (w 0x33cc0fe49ab805a 0x26ae01589aa935f 0x131a4d9c63500f9 0x30024dbc02b005e) (w 0x173c51749bb8906 0x28de16f8e34937f 0x29f635682dd0ced 0x2ae24dfc2ab137d))) (q (q (w 0xb745814adb83ee 0x2be63188dcc95d3 0x2c0e1fa86110b25 0x2c66005800d0fdd) (w 0x10cc005800d07c5 0x338c69c4b1d87ea 0x11042c44b298cee 0x2c1f28a548883)) (q (w 0x48629284cd0242 0x19da364c2e10d91 0x2c742ca4b378912 0x1f25a1c6ab167b) (w 0x1b242d74b6d83de 0x1aa433b46c983e2 0x12aa5c4cb1d170f 0x182c6004b979a86))))))) (q (q (q (q (q (q (w 0x27e0b6809e978b 0x4825e6c6370b65 0x7c40c441218a3e 0x28dc3fd8806980f) (w 0x28de58e858e8ff7 0xf0a604c2ab1a5d 0x7dc2d74c29952e 0x32462928c00987f)) (q (w 0x330e37086e313c5 0x33761b8829b0775 0x3002697c00b1011 0x300269fc6110c12) (w 0x1f2302c60b0c0a 0x1b7a6c9c1b50356 0x1ff26d3c6ab0ab2 0x7c418547fd8d52))) (q (q (w 0x36ae2e98e7e8617 0x326d6c6090b2d 0x34ba6d7c6a90d56 0xc6c46b4d2f801a) (w 0x31c6254dcd9296 0x2b6e0048ada9bd3 0x307a6f9c2d50761 0xdbc52bcc5714ae)) (q (w 0x38d634088d49c0f 0x1f5a752c0c91575 0x2d6c0fb8eb58d06 0x3ade34a80bf021e) (w 0x2aea75ec68113b5 0x3ade7538de31d6e 0x1cb432985f51399 0x11b40cd8d450fc2)))) (q (q (q (w 0x22cc29e8ea90556 0x270446a89c9138a 0x136c6f184d51d6e 0x273a75bca671d4e) (w 0x378c75b8ec19cd2 0x205275bcea709b6 0x1a5405f810f1ac2 0x3ade7528eb71576)) (q (w 0x378c75b883f1291 0x273275bc4db1d4e 0x19542c84ec39c4e 0x1a54764c5a91d8f) (w 0x1a0473c4ecd97de 0x39e458089cc9cf3 0x3a9c26d8ecd1cf3 0x3b3e34089e69d9b))) (q (q (w 0x1a044ab4ed19386 0x3ade7668eb69da7 0x280a766c33b05e1 0x1f9c51383bf069a) (w 0x66c4fe82ab16fa 0x3b564f2851312aa 0xbb476cc0bf100d 0x137c0738b5b03ee)) (q (w 0x3b6e16a8695091e 0xd9c3ed8bcf060d 0x14f45018e27149a 0x3b6c4e584d113b2) (w 0x66c50282d50d2a 0x27944aa8ea5117e 0x379c5ad4bcf9d6e 0x1a545e78b5b83e2))))) (q (q (q (q (w 0x358634a8d60979f 0xfe26f3c55f0995 0x307c49d4eb78896 0x2c8c4b34edb93b6) (w 0x115c045496794f6 0x3b7629e84b48117 0xbc271ace3511c5 0x66c4524edf86b2)) (q (w 0xd5c1dd83bd053a 0xf9c6f34ee18676 0x379e05f83e5085a 0x238a771c31d1dc1) (w 0xbc47718ee58cf2 0xd9c437839f1bce 0x289c16a80e7060e 0x2fc3d0439f9036))) (q (q (w 0x66c5a24de785da 0xe7c6f34ee3877a 0x1f2a1cfc2d510de 0x379e05f87af1b56) (w 0x2aea633c67918cd 0x270a1cfc39f1bce 0x2f3c1cf8de78cfa 0x39c6b084d11d4a)) (q (w 0xa741e1439f8d2a 0xd347714ee7863a 0xbb405f87e5101e 0x206c5138bcf063a) (w 0x1a5418383671ac2 0x2c8c46b4ee385aa 0x1a5418383671dc6 0xe7c4088a7b05aa)))) (q (q (q (w 0x43c176439f9d4a 0xe7e16a839f1d4b 0x1a6c771c67918e1 0xe7c7728ee9863a) (w 0x19e4503439f979e 0xe7e5e7839f1dd7 0x2f3c776c67913cd 0x2fc3fb439f873e)) (q (w 0x255a5e7cd611576 0x3a945e74d618cf2 0x2d6a1cfc39f05aa 0xeea1cfc39f0d2a) (w 0xa745c64b5b853a 0xaa405d4bcf8692 0x270205dc3bb077a 0x22ca752c9d909b6))) (q (q (w 0x23ca777c8bf09b6 0x13444e54ef1853a 0x19e44e64ef393b2 0x276a77bc4d11deb) (w 0x2fac77b8ef98cf2 0x22ca779cbeb1de6 0xcec4e6834d01de 0x3be16a833b1722)) (q (w 0x2e4660f83591251 0x293448083571db5 0x2e445a2819b1dce 0x3bc77a80cd05e2) (w 0x206453d8a270fc6 0x12c477488111036 0x11ac60f40ef8a7a 0x14f41ac8b919252)))))) (q (q (q (q (q (w 0x66c6aa8a4c9def 0xbc477b8eef1df7 0x272c4cb80cd07fa 0x14f407789f71406) (w 0x3be1cf8beb1de6 0x3af26fec19b1bf9 0xff476e4ef389aa 0x20e44fc89990eae)) (q (w 0x1d544948c1f0d02 0x1f1c76e4ef785aa 0x23041fe819b0a26 0x3bdc34089f91332) (w 0x2e42779cef30a7a 0x1d5629e82d50eaa 0x27343aa8efb1165 0x262c4e3853d07fa))) (q (q (w 0x135426d8ef31d4a 0x3be1cf80ef0d32 0x136c71a47559dca 0x3be077875511c2) (w 0x3bc4e884d11bcd 0x12c424784de8eab 0x379e51e89c29723 0xb544f287551722)) (q (w 0x136c768475581de 0x2522077c0ef0eaa 0x3bc16a867d147a 0x2e463408e148eab) (w 0x250c4a4883d0d42 0x1a2c26d894b1de7 0x25443aa895509aa 0x3be1cf80ef129a)))) (q (q (q (w 0x1d56077867d1409 0xb543aa8a3d139d 0x136c737475581de 0xc0a077c0ef0eaa) (w 0x21023aac9ab16da 0xff4208484187ce 0x2db62688c669357 0x19e477bc67b13e1)) (q (w 0xb5451e84de9df7 0x1a044604b6d96da 0x3bfe51f89ca9dfb 0x2db65b68f0197d6) (w 0x27b2781c0bf1029 0x2c143fa4e579cae 0x135455d80bf021e 0x37f43f24f058d16))) (q (q (w 0x29d45828367103e 0x136c05f80c9021e 0x37f629e8abb0d16 0x3c146fe8ef312a1) (w 0x136c34580ef073e 0x16ec6a84dfd96da 0x8ac45889e31aa3 0x45425c87c90e56)) (q (w 0xff443280d301ca 0x3bce26a89d1131e 0x3bcc5828f031575 0x2db43458dfd13c2) (w 0x1f21cfc0ef073e 0x37f611082b3057e 0x1f3a0e0c1c10b49 0x2aec05f810f160a))))) (q (q (q (q (w 0x3bc1cf8b6d0d16 0x216042857081df 0x1a6a1cfc3491dcd 0x238a3b6cc1f0eda) (w 0x2c844e54b6d8d02 0x27ba779cc671dcf 0x314c47a4f038cfe 0x3c1e51f8ef29e0b)) (q (w 0x2402776ceed13c9 0x19e44fc4f0986ae 0x31e60668c789e17 0x72a786ca3d1dcd) (w 0x20f447e4f0f845a 0x1002788c8f511de 0x20f44574f138556 0x275a78ac8bb117a))) (q (q (w 0x351a78bc9d51e26 0x34c0eb8b9907fa 0xb543458a75060a 0x3c1c0778b169a8f) (w 0xec419581ca81df 0x2702195c1eb02fe 0x19f44e443b18cfa 0x7ac1b3810c9e0f)) (q (w 0x300e60189ca821b 0x238278cccb305dd 0x204278dc8d50cfa 0x19f44894f1d975e) (w 0xdbc4824f1f923e 0x75c2d64f2186ea 0x20e04180849e47 0x21619d8b5b1901)))) (q (q (q (w 0x265a5adc29d1a95 0x3c9657a89f70b86 0x81c1e085690d7d 0x59c5898411081a) (w 0x37d447942079b52 0x289c4e6856996b6 0x262c2e98e7f1036 0x39fe77380c90cfa)) (q (w 0x3c8476fc0c91dbd 0x255273fc0ef1cfe 0x39fe73f8f279ac2 0x39fc794cee511c1) (w 0xc3c18e891e9cff 0x241c18b89549e57 0x39fc73e8f2b9e56 0x3af44e04e7d81de))) (q (q (w 0x39ee3408e7a9cff 0x2c8c41d8a270ad1 0x32473f8e7b139a 0x15a626a8e8f06ea) (w 0x15a475eced31291 0x15a671a8e7d01de 0x15a471a830f1d1d 0x15a67688ebd01de)) (q (w 0x174c3b68e891209 0x136c48f8915121a 0x3be44ec476d89a2 0x39f626884db120b) (w 0x3ba61ba8e991dd1 0x24a44fe83411a0d 0x341e7818bb91492 0x20ec5138b5b11fe)))))))))) (q (q (q (q (q (w 0x39f47748a031646 0x136c065876d06ea 0x136c0778f291e56 0x3a24492476d8ad2) (w 0x204453d8b2306fe 0x250c79585d30d36 0x241c46489551296 0x134426d80ef0eda)) (q (w 0x2d9405d476d8ad2 0x23dc66b89310682 0x279c35f8b5b0a8a 0x206c5188a7b144e) (w 0xc3c2e9869b1022 0x27944e8898f06ea 0x218c48b88d9129a 0x136c268876d134a))) (q (q (w 0x3bc07c81410ad2 0x15a60778f1e8177 0x27241e08a491de1 0x66c40d896d144e) (w 0x262c45989c51b56 0x3bc795867d0cf6 0x1db605d856906ea 0x16aa4b6ca4911fd)) (q (w 0x28c434987258e4a 0x2b543c789f70c2e 0xa741a483c11746 0x3b54601896d06ea) (w 0xdd40778f2b132e 0x22fc0cd89cb0ad2 0x27624b6c0bb0eda 0x144c0cd896d1ab6)))) (q (q (q (w 0xdd43b689cb117e 0x3bba2b4c0bb0ad2 0x356c4ed476d9dfa 0x25b60cd85130d02) (w 0xdd44b68ec31381 0x1a6426a876d1d1e 0x15a605d80ef0ad2 0x3c6c26a8d5b11ad)) (q (w 0x228c1ba85130336 0x3bc2b488c711aa 0x26144a745698176 0x3b442b48ebc8edb) (w 0xdd474c8daa8ad3 0x3bbc45188b5115e 0x2934490496d914e 0x14f46d588190fc6))) (q (q (w 0x66c48f8915121a 0x3ba47138a029747 0x25b45d18375120a 0x15a424784d109b6) (w 0x136c79480ef0176 0x15a426d8f270ad2 0x2ee2b484db1dda 0x1fd20aac66f02a9)) (q (w 0x78474d456985b2 0x122407188ac920b 0x25b60778e908913 0x1eda5d1c0ef1226) (w 0x3b7c4944c03950e 0x3a6c53186be99af 0x335e0f08cd714c7 0x2a026adc30f06ea))))) (q (q (q (q (w 0x2ef44fc4e7d8176 0x2ec6ad86811d1f 0x39fa6adcba31de6 0x3bcc6ad853d1cfa) (w 0x3260648df49ab7 0x20ec5138b5b11e6 0x39f64e6830f06ea 0x39f45918a811381)) (q (w 0xdd477980bb1ab6 0x3bf44594d5b9746 0x4f26adcd5b1cfb 0x1f6c53f41818302) (w 0x29fe1ba830f175e 0x29fc29e8a8113b5 0x271a53fc6811d1e 0x1e3c5188b57177a))) (q (q (w 0x29fc4e6834d077a 0x66c5d18375061e 0x38d477980bb1ab6 0x7741034a7f9d7a) (w 0xb6c16c87d6840f 0x2e8e16c87ca9503 0x356e480834111d1 0x39fe5ad8c531275)) (q (w 0xbda74cc359149d 0x1cbc3f182f9040e 0x20645188a7b144e 0x36ac78e88111036) (w 0x14141f489990ba6 0x19e406684a90956 0x342435f420786ea 0x28c453d82f91d7b)))) (q (q (w 0x24a462b88be9d87 0x2d6c47f8bb91bb2 0x3346598ec30f1e 0xdd410388731406) (w 0x2ec0778f2b1d1a 0x3ca453f84810962 0x22c1048d36840f 0x12d46d5869b03ba)) (q (w 0x204c17b8b57141e 0x20d451387810eae 0x14f4591883b1072 0xdd433c887513b6) (w 0x8b9d1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033849),(1,2150098839976533167854894152990724),(5,128657491853459),(6,128657491853475),(7,131952268165232),(14,1720444884228038718),(25,84626873593025476553809925),(31,193140408490553001469529890820),(33,10201727113),(34,972869888757645460),(35,11275534473),(39,13208337187766832390185),(41,279807093712908632553433726984),(43,212522434585259103273066868442397856799337966311882756),(44,102815948365981),(45,125355600879656),(48,9187343339902711832601),(52,14942214005766452543494),(56,1130532711032996003),(60,118211795427462),(61,58337681405925716353327257),(62,95668115996806),(65,1585320401456996369),(66,6490925727431421430447720355930140),(67,128451320029296518781566984),(69,5030567475053239218345810407653417),(72,11342758033),(79,3320801272524366372887),(80,1950072933779144723),(82,1148554805519777849),(83,117658147291287),(85,77682339423882621876486291),(86,1932097572630560800),(90,170982179143736),(93,76775054664260658004172927),(100,11611119769),(112,10256777044239291965458),(116,9076667379610173989008),(119,1144037463540818073),(120,963857191877664914),(121,1121528809709043769),(122,963870386419859607),(123,963870386419851410),(126,14093884491596093202491),(134,824251651480608791),(136,6494015113553058668695),(139,10805747849),(142,65289853292827638014066824),(144,74357571995958167096451285),(164,12986944721039938265109),(166,968391031162069145),(170,999917878962077875),(171,11437526309087750840345),(174,7010587004609114628248),(179,1585320401322631191),(181,210015244001311),(183,84628017358724685541613588),(185,84627131914996503032307720),(191,1107989974220087459),(192,981889732597473426),(193,17181909221),(196,11342758040),(198,703177749821822150881258446868),(204,1062181872851422762905601449992),(210,1085497817693896828),(212,96718234970215894344990737),(216,96718677764131256136867865),(224,13208337187766832242723),(226,15237276342003666550819),(233,732891939054749633958316810245),(234,247607956756579826726766428164),(236,140203706343622),(243,402943173672859391873706630938115130540040),(253,819750800968704162),(254,1035923583082487970),(255,1035927981531660455),(256,1035927981531652258),(259,42208019458414909025922075718197190721),(276,93698245035230814376747030),(283,2292174757820739162940200003551238),(285,12953297049),(288,8670825501939333521581),(294,128655344099495),(305,99136086636484344456749124),(309,792728653582663789),(320,1144046262788374705),(332,13577312601638340780073),(348,96718529974003136775774256),(359,1860056472676524094),(360,8855234388183685071007),(361,8855301942178095636646),(370,120409074065542),(385,104465886920854),(388,314470926191660845255937884222),(389,609136321915757308587025834118),(405,628947895979280484594301083811),(407,855787295844155546),(410,14794640053176776130566),(414,1116981778567045240),(424,68177305083945),(429,131956697178224),(449,1720444883153936415),(454,869299743993495686),(462,1067479020399337635),(463,96718529973994889230417949),(465,1148522920890466438),(466,1148524020133937302),(470,116558434115608),(471,1825580282690812405835944039596036),(472,117661972242518),(473,8855446054062535483441),(474,1144019321196298385),(497,108312768168070),(498,13355991186),(499,116009349562502),(501,2576128492272047016320048250077190),(502,314470925933212750347397169200),(503,2576128492272046993798200480104454),(504,11953868503918762827780),(505,11953940565911115702276),(507,14228750533),(508,15302492357),(511,179226167279687),(512,314470925933212749247818432560),(513,1121520016569147575),(514,1753287),(515,1884359),(516,53337565515532903215138764243354198036),(527,277332120402588647808542720046),(528,1400689309610860566),(529,112710814679174),(532,136904701550745),(533,9187469421997560873044),(534,120407396073606),(535,129203489095814),(537,128657491853447),(543,13577880128860883583024),(544,633893310309008310702890549396),(545,1153054011731583152),(552,15369609357),(553,1053963817161752604),(558,14020088508100255383581),(559,1585320401457225760),(560,1067479014090604588),(561,128452205509045803070816264),(565,210562785665094),(570,12396716465226405969936),(571,12396716473473078755344),(575,123159329734800),(580,8191327264454321791110),(581,137455464046739),(582,96718234826099057001693225),(584,4685968447312394641481),(606,633902377437122862257838407832),(607,136904701305001),(609,999917878962077846),(612,1108008118578200754),(631,1878052727834763290),(633,9076793500193768792262),(638,1744450650320982405170890815881220),(643,9372054006909886062790),(647,77380144655277889642823814),(651,12987016787980898795549),(653,32156158460481401055048555854187815827780611022868),(661,5030646717423805104011325402923128),(663,123160135106716),(665,129207449059484),(666,140203907670182),(668,2150175607069896720337866078683142),(675,12913153249393756520478),(676,14462814860124271362078),(677,12913288357382577635358),(686,1008928926708973726),(687,1144037465621479582),(688,1144036915530088606),(691,1499197),(692,117659757854806),(695,12986944727088527310875),(721,9150386794763239178360),(728,1121527164602728614),(750,126941380510144312243609645),(756,7140274776597630169522229465055262),(767,1080989263283986477),(770,9150670558377631498360),(775,14295769245),(778,1085473624947933318),(782,153826074712310752356334116195437035700228),(785,1720444884227678255),(788,13503521126143666995246),(789,13503584177088541573166),(797,1080995317913796782),(798,1144046262788374702),(799,1144045712696983726),(816,77380624486821880127070413),(868,1108012514208538793),(877,1153061708313116862),(878,869292046204256390),(894,207996898847158477818741964804),(895,14499438098204019703812),(896,1058443780578132131),(897,14647012050793696116740),(898,14794766178158820032578),(899,126033025614159698469126149),(900,15089733908562725355524),(901,2150158270771006118235230364327970),(902,14610172612439680614406),(903,14056927944257059758112),(904,14351918195407746891782),(905,2892119),(906,3481897),(907,3547417),(908,15237402452140289875993),(909,11946590269),(910,3219725),(911,129660245848911147956273160),(912,14462598659850004201478),(913,1945615519412215850),(914,93700827890201735207518263),(915,3481929),(916,15089787958356128956422),(917,3481959),(918,3481969),(919,3514697),(920,3219733),(922,3252503),(923,1744480360882367976155257424183302),(924,3350807),(927,3449113),(929,14056563113100126093320),(930,125908645748885),(931,3219739),(932,125357211492416),(933,2292179711696774761222180664901661),(934,3350811),(936,3416349),(937,3547421),(938,7010586999660775391376),(939,3514711),(940,6287740115727710018373574700695556),(941,3252519),(944,3449129),(945,299615644354943002531531620377),(947,3547433),(948,3186987),(949,628941247846624910751009652919),(950,116561118265408),(952,3416365),(953,3547437),(955,153521491862174761383691993096),(957,3449143),(960,3547447),(961,3383611),(962,3416379),(963,3547451),(964,609123930057148854766536884358),(966,105015240040582),(972,176480139853886),(973,14499618272979467206722),(975,3252549),(976,76775866181380615791853702),(977,3252551),(978,487302628425351562695454515688255405555718),(981,3449161),(982,3252585),(983,10872832072),(985,9224227824150619988131),(986,14610298737421724516418),(987,96716463925155532466659369),(988,15053020595190753755202),(989,94568872820780),(991,12953542839),(992,3416405),(993,3383639),(995,1544788004811014176),(997,92369849565224),(999,139648849559678),(1001,1053962173263904832),(1003,125355198398564),(1004,864753257909059625),(1009,3514721),(1010,89070912028700),(1012,3416421),(1013,11437233557518107828246),(1014,3137895),(1015,126454710026342),(1018,117658617004118),(1019,105563989098560),(1020,100066430959670),(1021,74962477582569659702722680),(1022,9445881518899972595902),(1027,136350314676344),(1028,89070643593240),(1031,10872832124),(1033,3449209),(1034,123156175143008),(1038,126456052408487),(1039,116559105376340),(1041,180875971715142),(1042,9224218816401005355167),(1047,2105416),(1048,127006882062505),(1054,4685981958111478079561),(1055,125357211164736),(1056,8117526748223207784582),(1057,986391133604241542),(1060,102265454215226),(1064,8154447272264659714182),(1066,72539681711468855488225305),(1067,1540287703718486089),(1068,869299743725060230),(1070,314474552710815723167764684825),(1072,1013430326977323167),(1079,135252212596871),(1085,1067470223769706644),(1092,1148520721598988442),(1095,869292046472691846),(1110,8191327264458147020934),(1112,1085464828318040198),(1126,69822587350213885338714246),(1129,9445881489758753128582),(1142,12949965645805820968966),(1144,64986884071755370049175686),(1154,93696436957031684236566569),(1157,9408924974859540627601),(1160,4990007617582793537179848369430674),(1171,7859114700806403817619),(1172,1523770),(1173,240188780329896536974230487065),(1174,693275741660924309344107044884),(1175,9076761955202013356184),(1180,2576121054959187167427561865478185),(1184,2329605747565473735624486010010651455923950755715811016710),(1187,6004034000720241481461170501394440),(1198,117659959255191),(1199,792315780876008606474164346905),(1200,140203505017030),(1202,1116958685869711401),(1203,15237974445029845393470),(1204,1053962173263822902),(1206,9371954901324367831094),(1208,1008892082800304153),(1210,742796666782169733297973993489),(1212,11843061914494528815112),(1214,11584834534455804010531),(1216,1022612828398217411366277152871),(1218,1876180),(1220,1157562001888608352),(1231,100616455241791),(1233,1157562001888378944),(1235,9482747975546706886752),(1237,99135754595085519187116040),(1239,633902378359595182176460923042),(1241,9408924976504311513222),(1243,1108004270019068039),(1245,9150639019984892297336),(1247,36574175300270155779874848),(1284,2023612),(1285,6490985163970432224637751780638775),(1286,12986944727088997072925),(1288,13208377720715449131055),(1289,13208364209916567019561),(1290,12953469101),(1291,1153027619291398207),(1292,991304),(1293,9445818464106471301265),(1294,1876077),(1295,16644022344),(1296,2150158270771006118228631549427716),(1297,12617924629),(1298,864796144299327633),(1299,3547457),(1300,1582191373794258791636246970105860),(1301,25942680003081725013854013281011702741382419578886),(1302,2629929),(1303,36573843258876829008003104),(1304,3383607),(1305,2629943),(1306,103367843513969610435665942),(1307,1062978170289602773),(1308,3383655),(1309,96768365895825),(1310,14295646361),(1311,14295687321),(1312,1153058410315030681),(1313,3416445),(1314,3121473),(1315,17181958393),(1316,16175112365),(1317,136905774383190),(1318,12987070831177568092189),(1319,117110606282909),(1320,10330901836137660358678),(1321,990910679572750483),(1322,9076798002144061595846),(1323,314466089639638481471925583901),(1324,1126035161471426738),(1325,3449175),(1326,3137879),(1327,210562785665046),(1328,1108012515215204521),(1329,38386863039905949941162022),(1330,4685896380920317272089),(1331,2039880),(1332,9372054006909684719814),(1333,9076770979996407218326),(1334,96718234826097956214775833),(1335,12987079838376689066016),(1336,227055460081686),(1337,100065961246871),(1338,136901949841558),(1339,1540279),(1340,96717644530288697490612249),(1341,3383679),(1342,1148553159004086455),(1343,628941247625155869633089101921),(1344,15302287460),(1345,1728660),(1346,120960776315028),(1347,176480139984958),(1348,14295728275),(1349,38387564232380474274332752),(1350,38387564223370525569056809),(1351,3121521),(1352,9482775007046586220722),(1353,4612172460518827106333),(1354,136905708183705),(1355,2892097),(1356,1445708813008863264),(1357,17181909223),(1358,1745043),(1359,1153058410315129045),(1360,1013428677710069917),(1361,15200409884801337065504),(1362,15772459181),(1363,19647332235249631732432918),(1364,215421214167891417464180047897),(1365,125908645748947),(1366,140754200355032),(1367,140204444418241),(1368,17181909171),(1369,17181909140),(1370,140754200223957),(1371,2023572),(1372,74356833937019841417511058),(1373,1499284),(1374,2150158270771006118235229424582662),(1375,11474127033020337799188),(1376,1540259),(1377,1720444882952609847),(1378,135803981758617),(1379,132504104542344),(1380,140754200305877),(1381,2109524120271635943892842774183944),(1382,12617801876),(1383,3137889),(1384,1736776),(1385,140754200232119),(1386,38387453349228757064810544),(1387,9482581286284998475860),(1388,972894627769270408),(1389,74357461265932685575217304),(1390,954858789118541908),(1391,8389140541),(1392,756688304644497463),(1393,869289847181066376),(1394,12617719955),(1395,959364587500781715),(1396,1148553157460549782),(1397,9187514482731369889878),(1398,9408839395470833500310),(1399,9408852906269715611798),(1400,990912329042010260),(1401,102258675392541),(1402,126455112474729),(1403,869295345141883030),(1404,9408965510005369086167),(1405,12986944727638283100185),(1406,855784545857069206),(1407,16040943845),(1408,15302557821),(1409,125908377247917),(1410,1107986124989816982),(1411,7010609527556194648214),(1412,983112),(1413,111225344855152482161532973),(1414,792301272401087145672706490400),(1415,11843273600171770306601),(1416,127005875314824),(1417,3763523139640452431888),(1418,8707709982337003790499),(1419,16711876791),(1420,1053968771273293926),(1421,1107991623756079254),(1422,1053968221517553861),(1423,3137917),(1424,16643981397),(1425,1720444883154165822),(1426,9371810715761507786807),(1427,9445881521098324631742),(1428,5071211533911136053717542293135494),(1429,837737704774410285),(1430,732891937394538162075562434568),(1431,968378385771675798),(1432,111225861386506744800010320),(1433,11437553315291949621270),(1434,131403384955016),(1435,1126035161202704531),(1436,1108016365720494249),(1437,945879886450996593096080687159),(1438,128658230165717),(1439,7969750132551123648656),(1440,96718751334932021089067056),(1441,1148555909394112725),(1442,10469974044),(1443,8449599696438547857613),(1444,1581243),(1445,9445602264932320223377),(1446,136905708413121),(1447,421999318507089066469463952974057493045273),(1448,116012168552597),(1449,170436516577287),(1450,633902074024941211750692552849),(1451,11437445230550160171049),(1452,99136086609449551411879961),(1453,96718677547956825762406441),(1454,2629913),(1455,3514649),(1456,3088665),(1457,36573843218329037118291988),(1458,11437247068867953811497),(1459,732891937394506636878170759173),(1460,197368176230422),(1461,9445818463005819019433),(1462,11274985512),(1463,84627500849882925092773908),(1464,693275741144415467583658205204),(1465,968378385771675801),(1466,136905708200089),(1467,96716463925156082222342169),(1468,96716463925155532466528281),(1469,118209782268051),(1470,12987016787981905764384),(1471,2695489),(1472,279803768023152512159233417241),(1473,136904298651801),(1474,257522660409556646080314417160),(1475,1148553160681996466),(1476,631423777423040927482622025906),(1477,2109531549120834369277268628602888),(1478,299612925157333124148669841437),(1479,9076838520244908998825),(1480,1157562000948764736),(1481,108203546837467422882717769),(1482,299615645498681674095508324377),(1483,4990007617582904271696285201252504),(1484,13208332683068834390054),(1485,11437373172956122243097),(1486,1126035161202991282),(1487,89466672332408328712167432),(1488,140754200305879),(1489,98417566171176),(1490,1582191373794443236556237485244420),(1491,215421214094099937019488895001),(1492,12550815901),(1493,1130507972357013670),(1494,12953297044),(1495,15237474509734327803945),(1496,118761551593625),(1497,1013428677709889693),(1498,99135754568056224639950865),(1499,160950341060645181805954252808),(1500,12550774932),(1501,74961665948361059875356820),(1502,16711999704),(1503,140203907670214),(1504,1540284404982276166),(1505,131403183644834),(1506,74962293214232306752635000),(1507,111225344855152483302449200),(1508,96717644530287048760156189),(1509,140202431144114),(1510,9408947492308324499622),(1511,299612925157333121948908331037),(1512,9076653868811560542377),(1513,11585037197538614534189),(1514,9445881516150924902576),(1515,132506520682669),(1516,130857387614374),(1517,2576128491667288936085706539925510),(1518,968378385771675807),(1519,8377244298097395597152884011884645),(1520,732891939128536614101445804040),(1521,11437373169657520111641),(1522,1148548761762881719),(1523,3468379733113595944985),(1524,77380661308244735987212448),(1525,2031701),(1526,221502996771234556521846212443086355590612596992049156),(1527,17181909175),(1528,3023145),(1529,10957874945921974403120),(1530,111225344855152482161369129),(1531,170979897163798),(1532,540417582215828345356596821566431277760518),(1533,314454603700608953585051533320),(1534,105015307264163),(1535,106179065807071620372715647736749119029252),(1536,1117021365079736440),(1537,314470017836881977325172138025),(1538,963857191877664917),(1539,127005875314840),(1540,111225344864155832655814697),(1541,732894658104826098746225098777),(1542,74356833937019841417511061),(1543,137455463973027),(1544,135255433273383),(1545,1466492),(1546,1080995318115123374),(1547,49187115527852721286989026297594978312),(1548,11611119763),(1549,12617752723),(1550,12617752700),(1551,14093884482798926438459),(1552,8782892480192695123028996668989448),(1553,172880391634971897449285331096375063085062),(1554,135255433986159),(1555,16712130686),(1556,13023694083003829846048),(1557,9076653868811559428119),(1558,12953510061),(1559,96718751334931471333040153),(1560,38387564232380474274070576),(1561,1720444884228038750),(1562,1736828),(1563,111225344855148633400934441),(1564,136905372475575),(1565,1458197),(1566,12617678995),(1567,1108012515215204515),(1568,25636626511),(1569,84628312547162811229478932),(1570,96716463916148333211934761),(1571,96716463916148333211803673),(1572,193520556695584),(1573,9224480020230516654214),(1574,314473343821745466103629717545),(1575,1261038684137005063),(1576,732891938021731961982089986073),(1577,96718751334931471333171241),(1578,89070979162136),(1579,96717644530288698228932637),(1580,864785694038827049),(1581,1612380483202383975),(1582,84626873593023827017891857),(1583,15839567941),(1584,96717644530288698296041497),(1585,128657491853436),(1586,11437247068867953680409),(1587,1736825),(1588,27040902729818920201233019762130330236936503107592),(1589,84629382417778443467038742),(1590,89464347826477860678557704),(1591,96716463925156082222358553),(1592,68177841954857),(1593,132506520092716),(1594,980472087565787576298069237766),(1595,84627500849877976820645905),(1596,756688860037980200),(1597,6346436628220253446184),(1598,564532698138107373520033136656),(1599,106115556016156),(1600,1008910226822627356),(1601,11806208974137992618001),(1602,139649990410366),(1603,17047117950),(1604,1720444884026351671),(1605,309519165960682791220285775897),(1606,98416492429336),(1607,130857387352227),(1608,74962034905764931726647416),(1609,102262970490925),(1610,96718751334932021089001513),(1611,96717644530287598515912729),(1612,792310943992116007042155880473),(1613,8782540868951955669640180626825224),(1614,89070979162196),(1615,1878069771338743868),(1616,1876037),(1617,1035916984737120284),(1618,119686534117683002794442758),(1619,38387564200829984893755433),(1620,38387564200828335626313769),(1621,17114800321),(1622,14130597807717716779033),(1623,38386973832962032150175769),(1624,38386973832960382882734105),(1625,16644464760),(1626,864791187838803993),(1627,12282339485),(1628,846771298817638428),(1629,128654404575399),(1630,3210048751589394792470),(1631,84627943648315082530856985),(1632,9187518989085145628834),(1633,1157565308677783648),(1634,1153054008711422112),(1635,4685936918815998287934),(1636,1499157),(1637,10331000870797630971912),(1638,38386973832960382815510553),(1639,1720444884026662999),(1640,812160000843639427809382047752),(1641,2892057),(1642,77078097811945552831226054),(1643,3184717155812528808339951640305705),(1644,15975344272682709868585),(1645,31133049917344037797814313),(1646,96718234826097957221621807),(1647,36573474423075646063558681),(1648,1764762774112797123438590556241924),(1649,108314177724550),(1650,129205166981283),(1651,77380661308244186231382176),(1652,819743653069250706),(1653,41375933421178235882858735701345042464),(1654,12550815917),(1655,1532077),(1656,1121531563320549592),(1657,9445881521099733590183),(1658,1121518367436087494),(1659,864791744305692716),(1660,3023169),(1661,18777536198219978401174215792364224537),(1662,1458237),(1663,102262970523709),(1664,96717644530288698296041503),(1665,96717644530287598515970079),(1666,99135754491495030840434713),(1667,435602639235893895696553970686373470330921),(1668,7969961829220125237271),(1669,1876053),(1670,108313909018758),(1671,118761551200390),(1672,31133049917339089525587993),(1673,106179065928810647463260142686384058056708),(1674,1026939476592181396),(1675,2892105),(1676,16926990787603447708549128),(1677,126939609415521811590152224),(1678,140754200305817),(1679,2941271),(1680,2576106206327918440218564139098134),(1681,1860056471602651198),(1682,9445602263832808652945),(1683,197368646131782),(1684,38387453524891685003911241),(1685,1661888742619406406),(1686,111225344864159682825420845),(1687,1053962173263577112),(1688,11843088949288445984790),(1689,76775681912124102904455320),(1690,1724935288440676425),(1692,990910679707459780),(1693,11342757937),(1694,1108012514208456854),(1695,9150652539580336939128),(1696,819742003801809045),(1697,609131789255712101706524459157),(1698,12987016787982039982112),(1699,616551570292523329056523608137),(1700,1589822351347335190),(1701,96718677547956825762431021),(1702,4665508870661730768784822532292648),(1703,118761551241350),(1704,13208440776058034790470),(1705,125358553669732),(1706,194070111248454),(1707,99136086636478846428848136),(1708,38387564205356125449076774),(1709,837764093053476908),(1710,13208332683067894841382),(1711,13208620918393929523270),(1712,12885893184),(1713,12987070831177568067609),(1714,111225861386506744732852297),(1715,160950945671164970507236982792),(1716,136901949841431),(1717,15973802119),(1718,227055460081734),(1719,136904298897591),(1720,633902378396452638231413375134),(1721,136904298922177),(1722,1148554808472903833),(1723,136905372737752),(1724,96717644530287598515855377),(1725,140754200223897),(1726,7969952812676565639318),(1727,11812544551),(1728,140204444491929),(1729,17114800369),(1730,38387564223371075928965168),(1731,1013428677709766813),(1732,982944339723124794798035222532),(1733,136904701427878),(1734,1337603177948045350),(1735,8191327264458146889751),(1736,136905372737751),(1737,869290396399902854),(1738,1144037465621504158),(1739,628948803854353926367921750168),(1740,4685909895569302077472),(1741,11437445227251558064150),(1742,15827770333838069653529),(1743,860287595661549730),(1744,2576106206327918440216363035443208),(1745,1914087023149891622),(1746,31435871654545605177688086),(1747,9408947493956786774206),(1748,12986944727637813633041),(1750,129207985799341),(1751,140204578537635),(1752,1860038328989564950),(1753,13023653535211940134920),(1754,215420307252143246413494665236),(1755,314466089897892897404146343961),(1756,16711868629),(1757,172881887523589297107181947861687311925254),(1758,11745296521),(1759,17114800353),(1760,131955623436400),(1761,15237474523479364001817),(1762,140204444491989),(1763,1121517267924459668),(1764,14026997897),(1765,1153054011731345489),(1766,7896071247040891789337),(1767,14228693133),(1768,132504104542374),(1769,7969817686545936883848),(1770,12987016787982040137801),(1771,12987079838376621506589),(1772,117109935153309),(1773,767592343199765657278906556457),(1774,11584834533905108541466),(1775,9371783744745506840637),(1776,138002401026172),(1777,9372067517708566831302),(1778,125354527137816),(1779,1008904183334305876),(1780,75566940483363176556175494),(1781,9445881518899301408958),(1782,84628386370172851560062996),(1783,11437553315291882373142),(1784,1544804498559213655),(1785,76775866208406613012037795),(1786,11611119764),(1787,105565130080320),(1788,105565130121280),(1789,38386973832960382815485977),(1790,6383334649110599893126),(1791,9482747966749674209344),(1792,1157562000948854848),(1793,1157562006384918640),(1794,9445602263834016800944),(1795,38386973832963681618952221),(1796,8117540287063797284998),(1797,9482747939264165445696),(1798,14093884491596093153335),(1799,9482747967849185853504),(1800,1148518522240229545),(1801,1157562001888510016),(1802,1157562001754292288),(1803,8412580083305594781745),(1804,8486367059600433004593),(1805,7822284272946888998961),(1806,136905371926652),(1807,77076917049169904617586839),(1808,1466422),(1809,103366308110390),(1810,1026909785482362908),(1811,38388006895679900658155549),(1812,14093884482798926389303),(1813,9445818447612454936752),(1814,1720444883556638767),(1815,3800421132487614603289),(1816,1107991623756079270),(1817,864791192335228953),(1818,14228455464),(1819,1286291),(1820,684615867199627288),(1821,227054990180374),(1822,116561118470208),(1823,7084252354570109820987),(1824,1860043276791914518),(1825,1117008714118381652),(1826,1445725305884565566),(1827,1107986125593821343),(1828,114910777647249),(1829,139650594390142),(1830,100616656674968),(1831,8412580088802280153113),(1832,15495557789980421390368),(1833,1466426),(1834,1715941283526795326),(1835,72544035706095531581235300),(1836,1144042962843959422),(1837,11342643239),(1838,99136086636484343517200452),(1839,140754200232062),(1840,76772988219047902739619865),(1841,16175161573),(1842,11843061914494528831508),(1843,16577634461),(1844,139653278580821),(1845,309519165554746328059786534937),(1846,5152044038000525467511848698093593),(1847,17047388286),(1848,972861642083934231),(1849,17046683733),(1850,609135416070086959987015729304),(1851,77380661402821417538936887),(1852,1867988),(1853,1736789),(1854,14228357148),(1855,792337844879021218978687459369),(1856,14020088505352818630716),(1857,314466089897892898503926415385),(1858,9371972910221762240575),(1859,117110606356637),(1860,14295720093),(1861,125356540403766),(1862,16644489270),(1863,136903694188646),(1864,12214509622),(1865,12617998484),(1866,13540261456164526620678),(1867,84628386293598462681464849),(1868,117110539174045),(1869,11437553315291949621286),(1870,1860043827621445670),(1871,9482747975546706985060),(1872,9482743415871583944800),(1873,9482747950257939415094),(1874,8006850782430895980628),(1875,136903761911961),(1876,131956697014313),(1877,136904298930375),(1878,69517920659344382482899017),(1879,16711852231),(1880,1153058408905744510),(1881,2580791),(1882,125355198398549),(1883,15302434957),(1884,136905171460294),(1885,11437233557518174855187),(1886,945851479941335501291022434327),(1887,12953542819),(1888,139653279285374),(1889,8377170021392622209718420572143671),(1890,96718529974004236354453529),(1891,141303419363557),(1892,9482734471901697843398),(1893,819750801170038951),(1894,1212477),(1895,15033172053),(1896,15034122336),(1897,12885598272),(1899,1581114),(1900,1116981778298609784),(1901,115460311817399991874101313),(1902,1540300898059345990),(1903,12550643865),(1904,6490839071026422297426845722148905),(1905,8121032745),(1906,11275280424),(1907,16644735096),(1909,17046683769),(1910,16644833376),(1913,2031828),(1914,14228070484),(1915,15301836921),(1916,14362288214),(1917,1867897),(1918,10469679132),(1919,1116993323170463828),(1920,136351724019832),(1921,136354743689336),(1922,6490900963493844782189860016816169),(1923,131955623403632),(1924,103916399198252),(1925,15436030054),(1926,136351388475512),(1927,97867676278827),(1928,72543445158030259979558956),(1929,314470925933212749247818432553),(1930,72544035381783024244547612),(1931,39881505357633039453359989452458885161),(1932,136352059523192),(1936,837769594772398143),(1937,130857387474983),(1938,1117019162700226601),(1939,16644571200),(1940,16644374568),(1941,1116998272918429737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c47f80cd1a0d 0xd341de4a0f86ea 0x289c5074d078336 0x27641ba8b231076) (w 0x3cac045891f1406 0x29fc07782071e52 0xcc40c083368117 0x14f43c78f048303)) (q (w 0x7845ab8a631462 0x283e3448a94840f 0x22a69bc8471a9d 0x335a6d5ca7f141e) (w 0x335e4ed8e8f0a7a 0xdd41038bbd11f5 0x2d6c76f89291bea 0xdd46d58cd70196))) (q (q (w 0x22c0778a7f1a6e 0x292c35242078176 0x28c453d8b2316ae 0x34dc1ba82070f1e) (w 0x29fc04580bb01de 0x335e7708e92840f 0x1a2424089b71a9d 0x33466b89289b57)) (q (w 0x295e4ed88c114ae 0x1e045998e710779 0x335c41d892919fe 0x341c45a80cd1646) (w 0x275252bc37514ae 0x29ec5918b57177a 0x36ac52b878f1462 0x3bc1038d3706ea)))) (q (q (q (w 0x81e0458a7f0176 0x81c18780ef1a6d 0x233a103ca7f0176 0x1d5c5de88dd10ae) (w 0x235c29e8b231072 0xdd404580bb141e 0x29fc10380ef118e 0x81e75e8b328117)) (q (w 0x343a507c53d1ba9 0x2ec066884d909a 0x3652045ca7f0116 0x101c67a84c7030e) (w 0x2a0a52bc6891b8e 0x336441d4a7f819a 0x19fc4ab4cd79646 0xc3c1ba8ca699b3))) (q (q (w 0x353c0458ed0994f 0x22e05d808b10ca 0x66c05dc3490779 0x34de0f685ae90cb) (w 0xa945be8a97077d 0x365665982ec9a9f 0x207a6d5c23307d5 0x2c2a6eacac115ca)) (q (w 0x2c2e2e285f708da 0x552738cf151169 0x19f4501415587ca 0x2dd63448b749d1f) (w 0x27e42c886551d71 0x1d5c37c8edd07fa 0x2c8c4f888390306 0x10144ed89990d06))))) (q (q (q (q (w 0x1a044b6837516ea 0x27124b6ced317d6 0x2fae4e6867f130a 0x20f4486496d92da) (w 0x3ae648d891d122a 0x39161ba8e450779 0xa451e80e31a19 0x38e0668125023e)) (q (w 0x552244c0050911 0x13c42448a3d05b2 0x111c178815b0a62 0x120425584a901c6) (w 0xae2071c0cd09a2 0x298c51381d71a76 0x3b7c76d893b1076 0x14f4722819b1182))) (q (q (w 0xdd450189db0626 0x55433c8d9482ab 0x343a0aac0cd1d9a 0x554746415b90e6) (w 0xae655b8a9482ab 0x3bc06680e302aa 0x2552071c96d0116 0x3344ab86790572)) (q (w 0xbb2071c96d01c6 0x2054077c2db017e 0x111e16c881482ab 0x25b651e848985b6) (w 0x38c4b680e31da1 0x14fc6d8878e81c7 0xbc24b6cd0301be 0x2a544e74d0d819a)))) (q (q (q (w 0x36c60718eea9a77 0x309c54a80e31cdd 0x38e0718db1140a 0x89259cc6951671) (w 0xbdc08481d70062 0x1e3c3c98a310e7e 0xbae16a82ea9b63 0x6421e829d00ad)) (q (w 0xf0c1de8c951906 0x1f043c981510926 0xc6c39e873f0ea2 0x2c478c40198172) (w 0x325616b833080af 0x1f2a722c56718c1 0x228c46280590186 0x394639f8e509d1b))) (q (q (w 0x151a75ec061118d 0x39941e0454791da 0x3b5633c89fc9ccb 0x227276ec67912f5) (w 0x30c4074ee18cf2 0x3bbe02c833c9dd3 0x32e2778c35914ed 0x8c39b4cb99582)) (q (w 0x2ea616b8ba88e6f 0x2482782c3591839 0x3bbc45f4f1586ea 0x30643fc4eef91fe) (w 0x3c6e47388a700b2 0x227219ec33d117d 0x280a78ec31b063a 0x312278fc89f063e)))))) (q (q (q (q (q (w 0x30744604f298fc6 0x3a6c60886bc983b 0x1e3c608ca3114f6 0x6743904f2d8f6e) (w 0x3cc60eb8e9a9e5f 0x2ee45b89710175 0x2e3a784cf091275 0x172c4cb4b8f8d2a)) (q (w 0x12e468f85a69e67 0xff46a84f3587fa 0x2c5c75588309e6f 0x16fc2e188e09d57) (w 0x3cee02081249e73 0x238279ecae11105 0xc4c4634f3f9e56 0x3cae1db8f2b1e7e))) (q (q (w 0x3cf679e80f31135 0x88a79fc68113fd 0xaac1f64f4183d6 0x33b477888a487db) (w 0x1a044fc4ced85ba 0x67401c8bb69de3 0x2e8e5d182e89e87 0x328e02c8ca31771)) (q (w 0x86a746ce8d1771 0x2e7c2d54f45807a 0x3d1e65b88b8973f 0x389602c8e251771) (w 0x23e27a4cf4711f1 0x2312712c8b91c4a 0x6465f4e8d9d1a 0x164421f85aa8033)))) (q (q (q (w 0x1cfc3b08c16887f 0x32fe77488c0982f 0x39ea774cca10821 0x31b40f34e7b891e) (w 0x31d60c78c7483cf 0x23ea7a5cc170f25 0x2462651c8bb1946 0x29244734f4d9c5e)) (q (w 0x104425986be9e9f 0x19827a8c7b11076 0x329c44c4661884e 0x30ba7a9c89b1106) (w 0x1fb45c94f5596ba 0x1a0448047ed803a 0x3d6634089f09eaf 0x3562797c18f1e5d))) (q (q (w 0x60a7adc5bb07fa 0x329c48a4f5d8dda 0xd047894f5f91ae 0x3bbe7778bb89ec3) (w 0xd347b1c8ff1252 0x3d9e1a583411ecb 0x1f2615cc2b020d 0x27da7b4c02b01da)) (q (w 0xa0c7654f6b8d2a 0x34763788d1c8507 0x30fa765c2d91bb1 0x1a345e64c3f8d2a) (w 0x1ff634687fc979b 0x369a574c69115d1 0x80c7924da78d1e 0x34de3438d369e4b))))) (q (q (q (q (w 0x29f27b6c35f1c45 0x19bc3644a7d8d22 0x2c561ab8b148d93 0x110275eccb51d79) (w 0xb7c56d44418a4a 0xc2e34a830a95b7 0x26fec0071bf9 0xc843b140018406)) (q (w 0x1fee34b87fa8ec7 0xcaa531c37f14c5 0x1a5456d432b85be 0x17762f885dc95b7) (w 0x26fa69ec6951a79 0x8f40c049bf863a 0x3dc637c8a9a9edf 0x135458b4eab9d56))) (q (q (w 0x2a5e54b8b7c9ee7 0x31a40f3875b18e9 0x23fa0f3c2f30636 0x31ec1e1475b9dde) (w 0x27ba634c19514da 0x317a63ac67f130a 0x942d24c5f8caa 0x31541784c7b804e)) (q (w 0x20041b3898098ab 0x187c2fd864d1862 0x37cc3958c5a9303 0xdbc00e8809106e) (w 0x33bc55d8885018e 0x187c15589811102 0x1adc1db889b0b7a 0x2a7a442c68b05aa)))) (q (q (q (w 0x35542b64c318dda 0x36e444983fd0a7a 0x30c444a819b0a32 0x221634588851116) (w 0x21f462dc0cf1575 0x39ec448889d110a 0x3345c189ca910b 0xbb435b83b701c6)) (q (w 0x221644282d51cf6 0x2ef26aaca3d1395 0x1adc1db8f7109ae 0x19fc76488969ddf) (w 0x1a1c7778eaf0d42 0x39ec448889d1132 0x2e0c6aa4885910a 0x22c16a88851cf6))) (q (q (w 0x221410186b7076e 0x22163458f6a8117 0x227a764c0c71011 0x2e0c0714eef8116) (w 0x27325c1c6b7076e 0x22c777868b152a 0x136c58b408b9cf6 0x3bbc0458d549ed7)) (q (w 0xbb2045c2d51cf6 0xb54267892f1d92 0x355643f8b170d16 0x2272777c83d1125) (w 0x22c73d88911aaa 0x22c77f8b830117 0x35dc7a9408b9cf6 0x22625c1c4d70b32))))))) (q (q (q (q (q (q (w 0x2e0e26b8b83177a 0x133c4498cdb1115 0x335c4494cdb86ea 0xdd466d86a50d12) (w 0x2e0c44a8883061e 0x226c524889699af 0x2d6c15588810cfe 0x2c8c41d8a271682)) (q (w 0x22645de84cf1126 0x38e45c1889519ae 0x227c441830f06ea 0xbb471b8c8c9707) (w 0x224c713887d019e 0x227c26b8895099e 0x3d6a646c88306ea 0x224c0c4888b03ae))) (q (q (w 0x2ef444c86a50d12 0x399c43e4cd790fe 0x2c8c41d8a271a0e 0x36e435288951126) (w 0x335c44d8f3d1aee 0x32345c1888306ea 0x39ec448889d113e 0x39ec5f5408b8116)) (q (w 0xbe40ba8c7c9707 0x194c274843908e2 0x290c51885fb0d6a 0x1afc3ca872d0f22) (w 0x1e3c53d86bd0c36 0x19d468a44399682 0x194a30dc4db05da 0x1cb42c6821d0816)))) (q (q (q (w 0x1e4c3ca87e90ec2 0x8762fb81d10f22 0xae2205c66f1479 0x22c5c182b9819a) (w 0x38c26c815a991b 0x272c06686b7076e 0x22e0458e7b191a 0x1c92071c0cd1b29)) (q (w 0x287435a415b8c2e 0x32363c88a430e4b 0x280a66bc675149d 0xa2c0ff4cdb8cfe) (w 0x7fe1228ce50bd6 0x1af2122c6ed1559 0x1e3c5188a7b02b6 0xdd4343815b9682))) (q (q (w 0x3556358800c99cb 0x1abc3588b1d094d 0x9d43854e678ce2 0x339448a470b8386) (w 0x308a77fc2ab13aa 0x1ae42d04c2386ee 0x3cf60f983028d73 0x32427a9c0c1100d)) (q (w 0x3d540844c918a3e 0x2aec1ab80b11252 0x3d56045819514ee 0x36861ba80dd1b41) (w 0xbc417482d91939 0x12d27bac3631ee3 0x14f47414f7789d2 0x320416a8a4e9ef3))))) (q (q (q (q (w 0x1a2473a4c81916e 0x135c1224e75899e 0x118e2318740848b 0x23ec0638adb0f75) (w 0x3e40e88f551576 0x1a923ddc08b0636 0x133c58b4f5589ae 0x3df606e8d669ef7)) (q (w 0x359a7bfcaa11179 0x34260d08e831a12 0x228a7c0c0c7001d 0x3a244534f8398b6) (w 0x228a7c2c3751e42 0xc446db4f879b0e 0x236446b88c70a7a 0x129c06283e29b6f))) (q (q (w 0x3e2e54487e49f13 0x3e362b88d170825 0x1f1e5e085090f8d 0xb5c47a8dd91169) (w 0x23bc6ec88ae9783 0xf46d04f8f85ae 0xc6c45388af116e 0x2d645bf8a789f23)) (q (w 0x3a147be4b7f8556 0xc6c0ca8d6f1232 0x2b2c0ee84389efb 0x3aa41b182ab11f2) (w 0x62c122816513da 0x3747178d6713d6 0x3adc6b789191d0a 0x22e40678527095e)))) (q (q (q (w 0x274c35b84d71efa 0x2644045803d0636 0x23e45268f468873 0x2edc39f829d0fbe) (w 0xd9c53a80d3020e 0x14f46d08e831232 0x274c21c89df0342 0x2644045803d0636)) (q (w 0xd3471289288873 0x10e621c83410696 0xedc47c8e171301 0xbb406387a09303) (w 0xb54497898119de 0x16ec43486b70d16 0x27ac4c88d7713da 0x72434c4d7177a))) (q (q (w 0x24647428e4f195a 0x2ef44f689eb10d2 0x1adc1db84d71aee 0x215a434c9d301f2) (w 0x1f6c4f589818f86 0x2b2e29e8d63097e 0x3a0c0798eab1cad 0x293c1ac892906de)) (q (w 0xedc16a8acb1172 0x14f44c880f90d6e 0x10e446d886913be 0x2b2e4e9808b1cf2) (w 0x2b2c7428e4f1d05 0x277c29e86b7076e 0x39e421c88db10d2 0x36e456f89d30116)))))) (q (q (q (q (q (w 0x39e221cce790cfe 0x203a434c68b1eaa 0x118c0834acb9512 0xc1406987bb03ae) (w 0xf418d8a751a8e 0x68416a868b0b96 0xef2231c53d0116 0xc6c23183670f32)) (q (w 0x118e29e808b0342 0x276c2318c5b1181 0x21a44f38cfd1332 0x10e44f88e7905aa) (w 0x1d840e9875888c7 0x3d0c3c787931462 0x1e662e5831b0776 0x12ba3ddce51020d))) (q (q (w 0x33c29381651d6e 0x1eec0c581951182 0x27fc15587990676 0x26e44f884d7048a) (w 0xdd401e831b12fe 0x276c71789f901ba 0x36844f341659332 0xf4231892102ca)) (q (w 0x22c4ed8e790636 0x3ab20b2c4391332 0x118e35b89ff1d56 0x35b41b3878f10c9) (w 0x33bc1fe8d471202 0x381c25f892913f2 0xedc23180f30a7a 0x31823ccc08b01f2)))) (q (q (q (w 0xdbc41d8a271d9a 0x32fc78289291db6 0x118c07987991182 0x1a2c497886913ce) (w 0x27c404580f9076e 0x59447189db1332 0x1fb44fc41658872 0x135c6bb8bbd13fe)) (q (w 0x1e665608aca88c7 0x118c4f38d210676 0x24847198f1501ba 0x22c1db89db02ca) (w 0x10e44cc89f11cf2 0x29ec518820682cb 0x39d45de8406840f 0x3e40b284cf1ef6))) (q (q (w 0x12d20b2ce790116 0x8420944398d72 0x6847944021804e 0x9e62089a51072) (w 0x592231cf890951 0xd6445b46b9930a 0x14dc67a47bb94ee 0x21a66b786b88fdb)) (q (w 0x2b2e1db83111d79 0x33d451c8f371ebd 0x243432685371002 0x329c2de861f151a) (w 0x32b62fd82ab080e 0x2d9c32984710eb1 0x1e5451887610e5a 0xdd45a0878f0f26))))) (q (q (q (q (w 0x26b44b9891b0ba2 0x2b2c2fd8cad1326 0x1ac44b447598556 0x1fe43d98b030d5e) (w 0xd9c1ab8bb9018e 0xfb665383ed11ce 0x1fbc3b0823d128d 0x2ee45a080c70f26)) (q (w 0x23ec48d803d0ba2 0xaac3ac83ed1326 0x2a8a1f6c2d71596 0x12047bf8baf032a) (w 0x7841ba8d1113ae 0xfb44ca89f5123a 0x3a321f6cacb09ae 0x2d041de82a5032a))) (q (q (w 0xdd435e883b144e 0x237c46e88c70c3e 0x2eca1f6cacb07da 0x11c4611475986b2) (w 0x1d84396821b0ca6 0x2e2c3c98795039a 0x1d64453819514da 0x243c422803d0ba2)) (q (w 0x1d661558375121a 0xf42e88617173d 0x1e4c4178ad50ec2 0x16642fd87590776) (w 0x399c33b47598556 0x2ee42ca849d094a 0x3394473494785ae 0x2ab456582ab0eb2)))) (q (q (q (w 0x1d6626b8687128e 0x75c2408d8f05f9 0x16a42d58d6b080a 0x1afc35e85370c2e) (w 0xeec3c78a3114f6 0x247447e8375053a 0x1a1c4a38acb0eb2 0xdd40ad475989ae)) (q (w 0x231446f88c7054a 0xfb434389470eb2 0x3ba20adcacb09ae 0x6541e187930f56) (w 0x229c01e85c307fa 0xfb6486891b122a 0x1d661ba829d1271 0x37401e8195176d))) (q (q (w 0x1d6452589931176 0xfb6565829d07da 0x239c4778e2f11e9 0x2aa21f6c3ed11f6) (w 0x235c4518375032a 0x292455083ed118e 0x9146c88cf10cda 0x56e56584d702b6)) (q (w 0x2f042408d911efd 0x1d6626b8ca71c5e 0x1a1c4a38bb31149 0x1d64746493989ae) (w 0x3c6c7c789391946 0x56c1a5834d0676 0x1ae40b2808b10d2 0x86c0eb843e82b7)))))))) (q (q (q (q (q (q (q (w 0x298c3f68f16887f 0x24744ca81e11c5e 0xfb23acc4071596 0x33c43368a491542) (w 0x1d621f6c4d71b22 0x1d6656583411ec2 0x34c77f8a4b14d5 0x1e3c5188b331736)) (q (w 0x246c4fa82ab1682 0x135c20383ed0eb2 0xfb6565834106de 0x1a1c01e85d1087d) (w 0x3394486443f8556 0x1e543b0872d087e 0x2b2c15583bb0f26 0x23f46c388bc8eb3))) (q (q (w 0x30443c78b5b185e 0x1a1c1228759123a 0xd041b784d707da 0x30bc7c343ed9596) (w 0x20ec1528a27118a 0x1d661b7801d0802 0x228c49cc78f16f1 0x19b45cd8aa11462)) (q (w 0x135c6c88cf111ae 0x228c6c388c4928f 0x1e3c5a08c2f054a 0x1d6446e86871822) (w 0xfb4463894711be 0x2b2c1a0836f09ae 0x22c0ad892910d2 0xf0a0adc6b902ca)))) (q (q (q (w 0x229c15281950812 0xfb630f890d11ce 0x7441d878105ed 0x39921f6c3ed06ea) (w 0x22ec1ba80dd032a 0xfb448d8e191496 0x2afc17e43ed876e 0x22f41ba80dd032a)) (q (w 0x33c1f6891d13ae 0x2ef456f8db90162 0x33bc0eb82ed0d4a 0x3e40c48f5d05ae) (w 0xedc26b8b1700c2 0x24747ad891487db 0x14dc531890d1236 0x45c02180930b02))) (q (q (w 0x12941b282650456 0x1644337859505d2 0x1a945de8db9019e 0x3d740eb802d1a1e) (w 0x2c5c03080f90312 0x1a24535426589ae 0x24a479082648813 0xedc0ad8b1707da)) (q (w 0x1ae426b81650116 0x16ec2de88ce82b7 0x399c2ba812084cb 0xfb624086770d5e) (w 0x25c45db803d14cd 0x35246b147598636 0x237429e83fd01a6 0x373418388cf11b2))))) (q (q (q (q (w 0x1d62434c3b70636 0x34c47b8947853a 0x25a646c8a7519de 0x1cea3accd690eb1) (w 0x41c29e83fd1ada 0x34c47d88f5007a 0xa7453a8cef14ce 0x2a8e4b883670eb2)) (q (w 0x233c46b885d11b9 0xd3443489691546 0x21761b382dd0d16 0x159c676829d0eb1) (w 0x133c42e87599146 0xb7474c485d86ce 0x236242ec85d10d3 0xedc18d8dcd1c4e))) (q (q (w 0x2afe01e8cca9547 0x38b41f54ad5931e 0x15cc4ea898d0bae 0x14644b38b230d6a) (w 0x29ec35e86bf069a 0x259c56a88d892cf 0x290c39f87e3189e 0x1e3c3c887930f2e)) (q (w 0x259e1a68aa3077a 0x22d42b3831b1ef1 0x259c3dd8ad59146 0x21a442e84cf12e2) (w 0x333c5678d6290bb 0x34c4a349678a7a 0x235c6778a7511ea 0x5041a6896912ce)))) (q (q (q (w 0x251c4348758928f 0xef23acc4cf06ce 0x6541a68aa3150e 0x1eec4348ad4928f) (w 0x16a430b8759128e 0x1a2c267840510ba 0x119c2378dba8eb3 0x170c3e38f8d1a52)) (q (w 0x2c723ddc53d07fa 0x177c33b87c78d62 0x1644555859510bb 0x1eec48d86870b52) (w 0x245c16b803d0342 0x24344848845122a 0xdd41bc8377118e 0x259e2678027080a))) (q (q (w 0x274448b8e2f13c1 0x2c3c6304969931e 0xd345e04a8793aa 0x2b2c48a8a870696) (w 0x1d644b48967150f 0x3a1c7c84aa3899e 0x14f4741833b069a 0x133c56589691546)) (q (w 0x19da551c75912ce 0xb8c42e4ad58d62 0x33042c885951556 0x353242ec6870b52) (w 0x217407c89671546 0x1d6626784050eb2 0x359c5138ca11ea1 0xd041b7819516f2)))))) (q (q (q (q (q (w 0x314a4b3c03d0636 0x259c640829d1e96 0x27444f0803d0b86 0x259e18d868b131e) (w 0x2634551ccc91bd9 0x3a0c3c9853d0e7e 0xd041b7896718c2 0x300c64049678636)) (q (w 0x2afc4c64b4186de 0x1e4c53d873f183e 0x2d040d08c610f1e 0x185c4a3831b06de) (w 0xdbc20289670b52 0x3e0a4b3c68b0682 0x259c46c88d71c4e 0x2d5c4ea496786de))) (q (q (w 0x1e3c29e8a31122a 0xdbc4b48c611d06 0x2141774b418682 0x128c41d8a2718c2) (w 0x16540e489470d7a 0x16a42d78cc10c2e 0x2b2c6db8b410d0e 0x24a41b7834112ce)) (q (w 0x22c26784050eb2 0x2160ad86b902ca 0x2c743acc6b114b1 0x1be432a862d0b1e) (w 0xb743458aad0b52 0xf40d087ba928f 0x211448a89171236 0xddc463890d1212)))) (q (q (q (w 0x9e013837506f2 0x9c6a68a8712d1 0x3d3c75c484581f2 0x20ec1a587811736) (w 0x211429e8b231d06 0x9c6a689691596 0x3b1c37c402781f2 0x21163438aad0b52)) (q (w 0x1adc1db8405004e 0x1ac459e4027962e 0x1a2416b86770d5e 0x2ca2013c0270902) (w 0x33d43b584f109f6 0x13ee3458481136e 0x10146db88451681 0x2b2c1a086b7076e))) (q (q (w 0x236479688f68ed7 0x3422422c36f122e 0x3044463890d007a 0x29244228c610f1e) (w 0x26dc2038aad0df2 0x1dac24086891b2e 0xdbc1a08b171596 0xedc04280271252)) (q (w 0x59404580f90d6e 0x2052013c15b0d72 0x182c2c74085818e 0x2c5c3a28aba8ed7) (w 0x23dc1ac80ba908b 0x2ee16b8cef05d2 0x62405d81d71a61 0x274448b837501ba))))) (q (q (q (q (w 0x2ee1db806101f2 0xb5c484c74505d9 0x318428c8f8492cf 0x1cfc52187930d6a) (w 0x8ac01881090e7a 0x2c42c885ed0cba 0x259c37c802d1a1e 0x60c0c482d719fa)) (q (w 0x3e435b80bb0342 0x36e41db884500c2 0x38dc22382ec8177 0x1e3c61788b7019e) (w 0x274448b8b9b1462 0x111e1db806106de 0x28c448a8f310311 0x3184741878f0a7a))) (q (q (w 0x1841b780f9088e 0x33fc4228db9076e 0x56c01380bb1252 0x9e0b2808b0d72) (w 0x23043c9856714d9 0x1a2c18d8869182e 0x27fc2e8803d0556 0x39ec4e684d719e2)) (q (w 0x1cb421f40bb8d16 0x27e43c987950ec2 0xdbc2b38f130776 0x26620adc2ab0636) (w 0x399c5ce40bb8176 0x56c05d8928887f 0x22c3458cf113fe 0x273426b899902ca)))) (q (q (q (w 0x29a205dc0271cf6 0x27e40adc687048a 0x266420289db1c5e 0xfb2122c92111c6) (w 0x81c49c43ed85ae 0xfb455089291182 0x27fc65389f9155a 0x91424086891b22)) (q (w 0xc6c05d892106ea 0x59404586b711c6 0x39ec4e684d710ee 0x396c7ad40bb804e) (w 0x2664490837501f2 0x39ec4e684d7162e 0x9147ae89fe848b 0x10144ed815b13f2))) (q (q (w 0x39ec4e6808b0d6e 0x36e401381650176 0x2ee0138e7b139a 0xc6c6b6873b1995) (w 0x6841fe8e2f1242 0x276c29e8999007a 0x12546f0867682b7 0x1d640d2424587ea)) (q (w 0xb746f182450b1e 0x91634383b7128e 0x24841ba80dd0eed 0x1a1c2d781d7048a) (w 0xc6c0d0815b13f2 0x276c2028999007a 0x1adc73d89cd13ce 0x24845138e4482b7))))))) (q (q (q (q (q (q (w 0x3b6c1b78cb11076 0x5944ed815b1252 0xc6c01380bb13ce 0x144c00c415b8116) (w 0x2ea448088c10692 0x68443a89b919de 0x1ac40d28a368033 0x19dc37c82458d5e)) (q (w 0x273426784810d3e 0x1adc1db82dd0032 0x6634489e71332 0x27fc16b82450ced) (w 0x12046cb83fb16fe 0x248473d8375139a 0x266407c86b70032 0x6634488e313ce))) (q (q (w 0xef43c9873f1545 0xc6c4f381a10ace 0x27fa122c36f1332 0x1e3c5bf8e7f18e6) (w 0x12046cb820707f6 0x248473d89cd099e 0x64494836f048a 0x1adc471831b02b6)) (q (w 0x21dc0b2808b01f2 0x9c05d89e71332 0x39ec42289cc8033 0x6240eb82fc82b7) (w 0x38cc1ba80dd0842 0xedc4ed815b1242 0x27320adc9e701f2 0x640ad8e7b1b72)))) (q (q (q (w 0x22c0b280270176 0x1c443de84768033 0x6546ec88be804f 0xd2c1a6875a8177) (w 0x59674c88be82b7 0x9160638e4d100d 0xbc205dccb30175 0x3c0c50143ed819e)) (q (w 0x2614223c0190843 0x3c941fe843888ef 0x14aa21cc99713ee 0x18b42ca8b1d0906) (w 0x79c2e885a913fa 0x1d8421c85990d2a 0x1e4c3e18a390e7e 0x21c40ca83c30f1e))) (q (q (w 0xb7401e831b136a 0x1014223837706ce 0x644cb808b13b2 0x35543d941e7853a) (w 0x31c12088071606 0x10fa120cbb906ae 0x1abc33b4439899a 0x10e624084391922)) (q (w 0x3a6445f81e70d2e 0x23fc16e8a0302b6 0x6422383670482 0x27dc4428c2482b7) (w 0x276420287bb199e 0x265c4da887112f6 0x14142958bba83cf 0x1a5c24087371b52))))) (q (q (q (q (w 0x2c404d81e70962 0x29ec39f87e31bda 0x2edc3c787930f2e 0xd2c4f281a1192e) (w 0x90447f829d02b6 0xbcc50189b501f2 0x265c045803d0636 0xde41b382dd0032)) (q (w 0x238423b844706ee 0x3c8c792415b8032 0x79e0e68c6d0426 0x84e30185f30f71) (w 0x52c3dc85db04bd 0x1c2410986b50a3a 0xcc5db810901ae 0x90614e831b032a))) (q (q (w 0x150c30b81e702ca 0x1cfc3b086bf0d7a 0x1e4c53d87711486 0xa745ad878f0f22) (w 0x280c4da887112f6 0x101416e803d0636 0x644cb808b13b2 0x2c44bc83bc86ef)) (q (w 0x23fc7b18bb9032a 0xc8c01e831b06ee 0xdde00c89970116 0x1ad21bcc34b1ec9) (w 0x279428c8dd70426 0x22b407084cd0e72 0x26c35f853702ea 0x25ec6b3810901a6)))) (q (q (q (w 0x265c01e8873136a 0x1e3c53d84810962 0x1e4c39f87911486 0x280c5ad87970fc6) (w 0x22c0ca831b0032 0xddc1798165087f 0xb74501832306f2 0x2c46f641658032)) (q (w 0x23fc3c98bb90e7e 0x10e44f2816518c2 0x265c1bc83770d2e 0xc6c22380191406) (w 0x11dc16e83230116 0x56e00c88e102b6 0x6c00a821304c1 0x35c09783af0e9a))) (q (q (w 0x41200acd670212 0x1d1c09780d7013a 0xc9411780151e5e 0x185c0f38241064e) (w 0x1afc35e85450a86 0x1dc4521873f0ec2 0x1e443c9878314f6 0xc6c14e8c530f1e)) (q (w 0x201a00ac34106de 0x176c4938003037e 0xc9c192812704ee 0xcc08482d50162) (w 0x1e0c53d873f0d7a 0x1e3c3c980d301ae 0x25ec0ca8b791ace 0xdbc01e831b10e2)))))) (q (q (q (q (q (w 0x376200dc08b0682 0x6c0b2c8bf05aa 0x2764202801511fe 0xf44da887112f6) (w 0x24a44cb808b11c2 0x11dc00c8a0302b6 0xdbc179843e802b 0x238423b80150682)) (q (w 0x64501815b1252 0x3d0c0d085468037 0x27c0b8822f1ace 0x1afc193832509da) (w 0x1e3c3c18a7b0036 0x26d4438829d18a6 0x238401e831b05e6 0xd041b789970116))) (q (q (w 0x64501815b1252 0x1e6a00dc0150962 0x1c7c39986b50876 0x3840a381450552) (w 0xc6c6b381090e6e 0x4b413b85db032a 0xc9c192812b0252 0x29ec521873f0d7a)) (q (w 0x1e443c987970f06 0x26d44bd8b790f1e 0x265c045803d0636 0x64501834106de) (w 0x6c47f81650962 0x56c4948477002a 0x56179801911c2 0x3e416a824505d9)))) (q (q (q (w 0x5459089cb0116 0x31c40340158032 0x24a45e986288037 0x22fc0348e890ffe) (w 0x6540ce82a50526 0xef41dd86bd07fa 0x1d5c3c788350972 0x1dfc518877b0f0a)) (q (w 0x29945cd85450ef2 0x3d9c18880dd10e2 0x272c04589b506ea 0x5166598dd8813f) (w 0x2ec1de415b917e 0x27c47f87190f1e 0x265c4ec8b211396 0x22c1888a031ece))) (q (q (w 0x6400a891f06ea 0x22fc2668aa0813f 0x31841de89e5032a 0x328420641658116) (w 0x18942cf859b07d6 0x9e44f28bd913ee 0x3b0c17b84cd03ae 0x1eac35f86bd0c2e)) (q (w 0x1e3c3c98a3114f6 0x21cc438897b02ca 0x22c1888a031ece 0x2c844e58e4306ea) (w 0x5448f809f0962 0x562238019132e 0x22ea00ccbef1225 0x22e45a88a71c5e))))) (q (q (q (q (w 0x24aa04fcf811575 0x32cc527416588da 0xd5c4524171917e 0x29c43ed41e786b2) (w 0xa246028a748483 0x1a2c16a8c0d00ee 0xa2616a8b72848b 0x227a1b7c6790029)) (q (w 0xd2c59543779c72 0x2b2c48f43799ab6 0x32ea1d7c31f0622 0x2f0c36b43eb8bce) (w 0x97400b8054881b 0x3ac597401784be 0x3ae18d8c9880ab 0x1b6436b85571365))) (q (q (w 0x1b8c5d044398dce 0x10fe26984bc8877 0x26d460084351579 0x24ea21ac97b10e2) (w 0x76c0e244478d5a 0x74410a41c5839a 0x38bc4cc42158b8e 0x179c143863a88ef)) (q (w 0x12561b48920850f 0x245a25ec8ed0a95 0x12f2276c93106d2 0xfa25ecd450072) (w 0x266201fc081053a 0x309c35040818b9a 0x14ae1d083048a3b 0xb4a122c24503f9)))) (q (q (q (w 0x2a641de45439c22 0x166e5ae83bc8a8f 0x65449089db125a 0x173654b89988b3f) (w 0x33822f3ca450d69 0x18b6636821b03be 0x42232ec6811311 0xb411346b99446)) (q (w 0xe742cb42278052 0xd341a088a88e13 0x30e06187ce8e3f 0x1cde73d8e891395) (w 0x276472184cd15dd 0x1ce64e580d301ba 0x1d364898eb1122d 0x3ac23acc3591ee1))) (q (q (w 0x1ee646c87778dc6 0x276472184cd0951 0x1e3c51880cf1736 0x27941b48527077a) (w 0x1eee73d89cb123e 0x330c4e48a9f13c5 0x2702434c6b7184e 0x270c70d8ba1174e)) (q (w 0x39ec1db8ad71226 0x23b63718a9e9153 0x28c4493ce5b05ed 0x245c1de892b8f1e) (w 0x21a44548dc509da 0x24a473d80f91b06 0x235a434c6b706f2 0xef46e3878f0e32))))))))) (q (q (q (q (q (q (q (q (w 0x236406783690a4e 0x39ec43488d5118e 0x2ea449483790f76 0xb2c5e2890a90d3) (w 0x1b5c6f584390c5e 0x21ec60042cb90e6 0x10e633886ab0b22 0x140a43dc4cd19a9)) (q (w 0x10e421a84830a9e 0x19fc4f780cf1cc6 0x94c09386b509d6 0xeec5058233045e) (w 0x290c3c78325064e 0xbe43bc8a310f0a 0x63c39b892906d2 0x272c2938869033a))) (q (q (w 0x1ce450188ff0696 0x63e73d891f13ca 0x278c152892b0775 0x36fc47b83691b06) (w 0x3a8c3a6425381f2 0x24a41bc8253086b 0x94e35b8e7b1752 0x94c46a88ed11b1)) (q (w 0x1adc73d818f184e 0x10e46598676831f 0x21a129c0cf1cc6 0x265c38180390096) (w 0x8dc3da8abd01aa 0x14542848c6505f2 0x27f42fd82a50d6a 0x25ec4da887104a6)))) (q (q (q (w 0x1e4452187951396 0x8c41198e7b1c86 0x1a3c3c18325045e 0x1e3c5188b9b13b2) (w 0xda41a581a1077a 0x272c74489291e06 0x23fc48f8a031cf6 0x1d64494404b831e)) (q (w 0x249c46a408786d2 0x15a417640d581f2 0x8c60678db91c6e 0x28c406a82379736) (w 0x6841a583bd0f1e 0x10aa06ace7b010e 0xa946a78ba70a0a 0x24a41bc89ff1332))) (q (q (w 0x273478280cf1b06 0x39ec04381a101aa 0x1e3c518823681ab 0x24043ac8cff077a) (w 0x39ec04380d511e6 0x12e025818f0342 0x244c0678e2105d9 0x272a025c04b1cf6)) (q (w 0x21e0258e7b18b6 0x35623685bb0ca5 0x2aec16981eb1939 0xedc6c182d51c22) (w 0x21e02580871cf6 0xf7c4ad8e5d12e5 0x3544fc418f87c2 0x316c46a40d59332))))) (q (q (q (q (w 0x12e02580871cf6 0x164430589bb0ced 0x33cc100408785b2 0xee4018828f044a) (w 0x1c6439d878f020e 0x1664203887b13b2 0x39ec48f87391396 0x2efc57c8404846f)) (q (w 0x21c1b3823684a7 0x94c4fb8e630596 0x32f211bce7b1396 0x23c11282cb83ae) (w 0x18d432b807d0b0a 0xe8c36d42d39162 0x153c43082d31436 0xc9c7598b9a85a7))) (q (q (w 0x49c169892906d2 0x2c741fe854f0a06 0x1a3c2c8859513b2 0x94c4fb82370cda) (w 0x324448f873910e6 0x39ec4e589971cc6 0x2d0c35b89e51d42 0x39ec4e589fd1cc6)) (q (w 0x27646e18996846f 0x2f5473b89f70d1e 0x210c58e425388ca 0x2f0c32a83390b26) (w 0x2d0c43980870dbe 0xfa043c2d71cc6 0xc411281d71a22 0x3744968107016e)))) (q (q (q (w 0x1a3c34689d913ee 0x15b429b8253010e 0xda414789291526 0xf0c681836706e2) (w 0x289c38b87e31a0e 0x1ad4410882d1056 0x26d44fe82370a32 0x65448f8e7b1396)) (q (w 0x98201fc8ff0692 0x52c39086ff0fd6 0x40c7a180350166 0x1dc43c78a31176e) (w 0xf0c3c9873f0f22 0x265c043c1950692 0x1ce417c837106e6 0x290c35a851913ca))) (q (q (w 0xf0c3c787911462 0x26d4438803f054a 0x65448f8e7b12f6 0x280c50e88ff0692) (w 0x280c781804b117e 0x270c26789d0807f 0x8de75889e6844b 0x1ab4129c2d70ced)) (q (w 0x2b047c082f085a7 0x1a9455582d306ca 0x360c4e486b7184e 0xe8e0258e7b076e) (w 0xfc1d18d8306b5 0xd6c6c189fe86b7 0x1ddc45b435b807e 0x14721d1c6b71166)))))) (q (q (q (q (q (w 0x10e635b8e7b15ae 0xbe41b88373010d 0x218c6dc89d101ba 0x37144c7896b134a) (w 0x290c35a878f1462 0x65415283c30f22 0x21e21c85fb069a 0x21c4798dc511ed)) (q (w 0x1adc73d84351cf6 0x27344c48236810f 0x1adc73d83a3010e 0x3abc2d488ba810f) (w 0x194c32785bb0c2e 0x1e5439688af08da 0xd2c2fd82a512be 0x39ec45988c1114a))) (q (q (w 0x17ec2f3895e846f 0x17d42c888f88747 0xe8c4778c8b0bda 0x276a21ac34d0a32) (w 0x6246dc81d717c6 0x39ec4e6892101f2 0xd244af878f1462 0x13ae22686128873)) (q (w 0x8dc21a84391201 0xfc613835b010e 0x357201fc04b0d6e 0x133c72f408785ea) (w 0xd6e29b8e7685eb 0x3743e187190976 0x341c1ad8d62886b 0x1f6c72f84d711b2)))) (q (q (q (w 0x23741fe84350f1e 0xbd446b8405177e 0x235446f86e1119e 0x238461388c71cf6) (w 0x14643dc435b8d6e 0x31a43c88a430d6a 0x39ec46a835b0bf6 0x23141a486b711c2)) (q (w 0x238c025803f1146 0x29f41b2403f807e 0x272c1db848114ee 0x25c0dd435b9cf6) (w 0x12c1ad803e8873 0x15a658e876a86b7 0x1ab46f48a8314f9 0x29dc16a892f06ca))) (q (q (w 0xedc07c88730d22 0x39ec4e588e1007e 0xbb21adc35b0096 0x39ec00c45e79bd2) (w 0x661ad803f05e6 0x2724327c5190745 0x273400c86e115ae 0x23cc1a4835b0d6e)) (q (w 0x660258e7b1166 0x22da39bc6910d41 0xd243274237846e 0x27c42fb80d48c9f) (w 0x257c3ca872d0c9e 0x322a06ac349054a 0x23bc1a6874d8bea 0x1d6648088f911ee))))) (q (q (q (q (w 0x1dae01f8bef06b5 0x1b2c0bf82d50bcd 0x120467a89b70d8a 0x12fc3488407099e) (w 0x27e370809e8bcf 0x3544c4867f134d 0x27c11b87590d6e 0x24bc25f86e3108a)) (q (w 0x12c00c876b0bce 0xd6c01f80f90d22 0x236432788de8033 0x6445188c511c6) (w 0xd6c3b586e30dc2 0x292478140198096 0x12e0ad89ca807f 0x1ce42a98e77154d))) (q (q (w 0x37a204fc68f1cf6 0x1ab416b8bb9162a 0x341c14783691252 0x2df43f38a27192e) (w 0x3d9c4398c8b0bda 0x14640ca8e7b1396 0x27c4f2899701ab 0x3d9c347804b032a)) (q (w 0x247c01f89fd1cf6 0x34fc51b409f9406 0x620adc6ab0d52 0xfc501409f813e) (w 0x1eec494403f8032 0x344a11bc8bf0eb6 0xef405b80b30072 0x1cec3c78103020e)))) (q (q (q (w 0x344421a81e503c6 0x25ec4da887107fa 0x32cc52c435b81ba 0x16a431b8595163a) (w 0xd6c4fb8f0302b6 0x3d9c48f824f046e 0x35473d89cb1406 0x27645018997080a)) (q (w 0x247c025819513fa 0x1ecc6f4404b9cf6 0x1ab41ab82d71772 0x3561b383691252) (w 0xd5c5dc87b30035 0x8de1b383691252 0x376445f8195154e 0x3d9c025866f0cd6))) (q (q (w 0x276406e8e7b1396 0x27c01f8a03123e 0x166c07f403f8032 0x34c1b38dfd0062) (w 0x7ac582817f1c8e 0x2c40638195100e 0x3d9c1b182ed117e 0x39ec4e58a7705aa)) (q (w 0x13345f4404b8d22 0x12e0258a02813f 0xfe01f88e10032 0x39ec4e582370031) (w 0xbe448f4237923e 0x1e3c518891f0e72 0xd6e73d8f67077a 0x54435a804904d5))))))) (q (q (q (q (q (q (w 0x8b40a288bf0a32 0x94e1298929064a 0x17640e182750005 0x146405b86b505ee) (w 0xc9404e8145117e 0x2c45dc8929064e 0x272c4bd8871049e 0x120412940039cf6)) (q (w 0x5bc4ec409d8d1e 0x1bec1608003013a 0x290c39f835b13ca 0x1e4c51887830ea2) (w 0x3d9c1de878f0f22 0x280c73d89cb076e 0x238400c8237123e 0x2ec4e54003807e))) (q (q (w 0x56c781403f9cf6 0x272c00c803f0006 0x640258a031cf6 0x8d43cd400391c2) (w 0x152c28a84bd0fa2 0x42462185730ade 0x1cfc3f18327064a 0x1e3c3c987970f06)) (q (w 0x6842368165077a 0x12c44c586a115ae 0x258c42d899d184e 0x1a8201fc3691cf6) (w 0x1e3c1de81a115ae 0xfc4e08b9b1462 0xfe6138e7b06d2 0x311c025c9410785)))) (q (q (q (w 0x1f7451387531486 0x262c28c8b7d0fce 0x216c4ce843b1386 0x39ec6c189c912c6) (w 0x17d44e2409d832a 0x290c3c9804a8177 0x40c39e873f0ea2 0xd9c1b68a7501a6)) (q (w 0x34c675404b832a 0x40c2b986430c92 0x1cfc3f189410d6a 0x1e5c29f87511486) (w 0x315c2a387910f26 0x1cdc56b85190096 0x6544e3809d1382 0x244c65b88b3097e))) (q (q (w 0x272456f8929007e 0x267435b8d8319de 0x6473d896310b6 0x39ec4e688d50006) (w 0x11b428c80ac807f 0x6545bc8ad70f2e 0x262c1b488b30d42 0xbc44e4892906c6)) (q (w 0x309c73d8d8319de 0x273400180190d6e 0x39ec489803f0162 0x2e6c5198b788097) (w 0x2c455d804a813b 0x33bc00c403f807e 0x24343a689188097 0x2742056c8a7123a))))) (q (q (q (q (w 0x51648b84ed1552 0x36c20adcc270d49 0x13b45d383bd051e 0x59673d8917044a) (w 0x24340568a1d1915 0x2df2056c8a7123a 0x22d44eb898d0a32 0x1e5c51887e31736)) (q (w 0x2b41b483bd0f1e 0x3dd44b8815b02ca 0x33fc6dc8dc51b06 0x6473d804b1252) (w 0x56e001803f0d6e 0x279c19f8db90b3d 0x371406a89291182 0x21dc4908cef1eea))) (q (q (w 0x56c35b8c271cf6 0x356001803f0032 0x275c4c6814716f9 0x1f8c5cd8327116a) (w 0x1e3c3cb8a310f06 0x5140568369077a 0xda404e40ad92e2 0x2b449088c113b6)) (q (w 0x360c7ba8ecd1b8a 0x24a46dc80b11cf6 0xc00c80d50096 0x1d343eb40ad807e) (w 0x203c40a87e50f5e 0x3dd442280c71f02 0x36e449785671576 0x3e40568dc51b06)))) (q (q (q (w 0x1adc61380191cf6 0x3dba056c003007e 0x3a240638de914b2 0x35616b83571772) (w 0x51635b86e11cbd 0xbdc2fc85ef0e15 0x101a0a3c5190d6a 0x1b8c21f815b955a)) (q (w 0x51e096814682cb 0x290c4518325064e 0x1e441188a310f06 0x23640d083bd0f1e) (w 0x3e40a288df02ca 0x232c4688019049e 0x133c25888e30682 0x231c1b4803f0006))) (q (q (w 0x5960258929015a 0x5be35b86e105e9 0xfc2678b1702c9 0x135c6c341658006) (w 0x59404e88d68463 0x12c49488c706d2 0x8c4451409d815a 0x1e3c63088d9013a)) (q (w 0x231c1b48b9b1462 0xd0401f80030032 0x235c471804b1252 0x165a025c0ad02ca) (w 0x296433b839d093a 0x31c3e58b031b5e 0xb5435b8c271576 0xfc001801900b6)))))) (q (q (q (q (q (w 0xe02580ad11c6 0x1a44356840d1111 0xfe34782d28033 0x27c2bf81790871) (w 0x13342a9848115da 0x614146807c80b7 0x1aa459386d5144a 0x2a8401f805b0242)) (q (w 0x1204576868f136e 0x352a01fc4cd0aa6 0x31ba02dc3710526 0x3a54315409d86e6) (w 0x5a40b9409f88b6 0x48616a8304815b 0x5961fe85bf0b49 0x5ce36f86e30ab9))) (q (q (w 0x35c2118ca9b135d 0x7f411880770516 0xc7443f42319536 0xc844434235863e) (w 0x3c211ac2351192 0x21bc625423782f2 0xd14492425385aa 0x9ae1bc895711d6)) (q (w 0x2d5a13ac67910ed 0xb5402a42d386d2 0xd6e0638bb880ab 0x34e210ac2a10429) (w 0x133c2024379899e 0x10d6496894a881b 0xe0419282770d79 0xe0600a8e6e84ef)))) (q (q (q (w 0xb5434582451819 0x66c1a483c2848b 0x10ee30c85a08873 0xbdc19281d71e1d) (w 0x14aa21fc7870f02 0x14f425d44bd8d22 0x17ec1a786b489db 0x3b4c15c89488a57)) (q (w 0x2f346cf87fc8573 0x151e3a489568a7f 0x1f1a120c24114dd 0x316c4a4454b8d5e) (w 0x23222b7c3651722 0x241c6588ccd00c2 0x38546dc8e3c8b2f 0xae444385971296))) (q (q (w 0x21322cdce011c26 0x1a044a480cf099e 0x221c2b785971296 0x380470a83650572) (w 0x24922b7c9251c26 0x15bc53b459b8b36 0x296458e456f8b36 0x22ac28c87248b37)) (q (w 0x38f470a459f819e 0x36e438b84348bb3 0xbb4058859f105a 0x38542ec8e891156) (w 0x221c2b782d71c02 0x3a2471e44358572 0x10d43a4459f9156 0x21143a444359c2a))))) (q (q (q (q (w 0x176670a85d90bcf 0x1860308cb51191 0x221c2ec8907086a 0xd3c2cf44358572) (w 0x3854475856f086a 0x38545248748886b 0x254a21ac953086a 0x135c6bb456f9eba)) (q (w 0x15bc41f459f92a6 0x25222b7c59f1292 0x133c0ad459f8d06 0x162c21a859f1cea) (w 0x28d44a8415b8572 0x1f0c3508a9b184e 0x33c455892d0e76 0x252c34180dd1292))) (q (q (w 0x241c15c888702b6 0x15bc4a680b1086a 0x56c21a8bee82b7 0x253a2b7c76d02b7) (w 0x56c2b786a70e8a 0x184443415b886a 0x1a84345856f8572 0x56e4a1843502b6)) (q (w 0xbea2cfc5c31e89 0x56c55945d99462 0x18ae60c87f682b7 0x1f4a0adc43502b5) (w 0x2ba221ac6110c12 0xdfc10340e781ce 0x187c695864c840f 0x1926156821a8c87)))) (q (q (q (w 0x77c2d346c58076 0xbd450245a78c42 0x39ec00189cf13ba 0x98421e858c85eb) (w 0xf9c253443d8c02 0x10cc006800b07c6 0x42c0518ce88867 0x180626d86a68217)) (q (w 0x27d46dc8cc71c1d 0x38044ca8d751402 0x33408f46cb876e 0x136c5de86ca8e17) (w 0xbc2365c4db0d4e 0x1b2c4e4472586ba 0x1cde37786008d97 0x270c26a8cc71381))) (q (q (w 0x273c4c58d1d0d4e 0x1cdc54d89c71b06 0x2ffa365c6cb0dde 0xc9c19281290256) (w 0xf540da838c8e6f 0x1464295473987ba 0x1d6e0ad89548eb3 0x5923b5c68d170d)) (q (w 0x23c50b476d83c2 0x22640798043195e 0x347469947b98592 0x543dc815a8f77) (w 0x271a3dcc6410d32 0x1ee426d87c79de2 0x56c3dd89e1158e 0x1a2c52580151236)))))))) (q (q (q (q (q (q (w 0x1a6434e8c270d0a 0x1c241f3469d8c82 0x29400147b9890a 0x237434c88990f77) (w 0x1fae5968bec8fa3 0x1ff600a800313f5 0x20fe4fb8015184d 0x2c62426c0310829)) (q (w 0x1fba430c6ab0d52 0x33c3e3486385b6 0x21de34089c690d3 0x27e416a82ed019a) (w 0x1cfc5b8899290f7 0x2264536831b0f26 0x27ec37089f510f6 0xba419d80b1002a))) (q (q (w 0xb5417688691176 0x237434c8bef13ee 0x254461c89f490f7 0x17ec64589929113) (w 0x2a5444c48899112 0xd7445d88fb1112 0x1a2c43d895106be 0x254243dc9f90676)) (q (w 0x2542444c9fb002a 0x27d45a680f30ffa 0x226442289eb0e9a 0x21ec1018993147e) (w 0x22ec19d868b13f2 0x1ff63e3869918b6 0x271c2018dc51111 0x1a643fe89e11de2)))) (q (q (q (w 0x27da201c2d505d2 0x3c2c4fb47fd8cf2 0x12743dc44038806 0x2fc55d47b98906) (w 0xf5c1ca86dc817f 0x144c57d487b87ba 0x2b0443182e89113 0x22a63448b4c90c7)) (q (w 0x3e418a80f311b9 0x2d3434e86a69197 0x3334613469d8dde 0x271c55a89d5169a) (w 0x1a7446e86ef0d02 0x30ec5fd48ed9236 0x271c618866f184e 0x3744c9803d0d02))) (q (q (w 0x237447689e115d6 0x100c48d88cb0d3a 0x218c1a9893513f2 0x21da34ec9f90ffa) (w 0x27dc37786a709b6 0x1a7444c89f91e16 0x19e457589f68d3b 0x271c2038cf49197)) (q (w 0x1afc29b87fd0d02 0x232c3ac882114f6 0x246c1af88bb06fe 0x27d41a989350806) (w 0xd7447d89f90d3a 0x21da465c9d510c6 0x3c2c4fb86e5156a 0x27e44ea88cb13f6))))) (q (q (q (q (w 0x27dc3788ac890ef 0x27e434089c70cf2 0x278472a87589197 0x100c48d837f1196) (w 0xd7c45d8353126a 0x218c1ae88fb13f2 0x1a7643b869d13ea 0x27e433c8cab13ed)) (q (w 0xbba34ec69d13f6 0x2fd2431c2d706a6 0xb6c57348778bf6 0x27dc3bb87c69197) (w 0x2544785801513f6 0x21a46e347778d3a 0x193c1d188bb0a0a 0x2e9c4ea816f13ea))) (q (q (w 0xa743bb89e10342 0x24d44fc83410f8e 0x544fd89f70fa2 0x254444c83111e16) (w 0x193e201891b0d3a 0x1f1c7658c190fdd 0x1ddc0a388ba8eef 0xc9c4ea816f13ea)) (q (w 0x1e0c5218ddb064a 0x31843c787911462 0x1f1c1b489ad12e6 0x1f4449a89f90682) (w 0x3c2c00a89fb13ee 0x1a744a888990622 0x193c47d84031236 0xfe371803e828f)))) (q (q (q (w 0x218431786070bd5 0x2c467384411632 0xf408381050316 0x123411689f51326) (w 0x1e145af878f064a 0x3743bc877f1462 0x135c01f89d51736 0x23ec0a389e10dc6)) (q (w 0x22643e883110c9e 0x27dc201891b06d2 0x1f1c785801513f6 0x27e434e89510682) (w 0x20fc3e38a95126a 0x1a744a88f0b13ee 0x20fc16b8b9c807f 0x1a6400a89fb0d5a))) (q (q (w 0x51e01f869d12a2 0xa74220c03d176d 0x1f444c980dd032a 0x100c48d8d811132) (w 0x254434c801513f6 0x264a303c9d50d3a 0x12c06e829d0882 0x66c4ea84031236)) (q (w 0x27e41a5860713c2 0x27ec35680d511f6 0x51c34c883f002a 0x3a2445d869d12a2) (w 0x2264188803f10d6 0x20fc201891b152a 0x1f1c34e89510d32 0x12a201fc9f90ffa)))))) (q (q (q (q (w 0xe32025c48109a2 0x51e1eb83dd059a 0xe32201c2ab192d 0xb0e1ee83d70586) (w 0x44e6c9811315ed 0x295a303cc2916f9 0xa3431f464f8902 0x196e32d85908d3b)) (q (w 0x237c4eb88551239 0x33c0b047779136 0x1f1e13a887282c3 0x10ec5ed47d18d16) (w 0x211c710886e8fdf 0x20fe73d881e8ffb 0x1f4642387d10ff9 0x2f823fec19f0ae5))) (q (q (w 0x362c4354847807a 0xbc0168d8a90ab 0x2152430c27510e6 0x21cc017802d0b86) (w 0x1441f402d84ea 0x2a6c01f4855800e 0x101e2cc840690d3 0xfa31fc5990c7d)) (q (w 0x16a401f46318c62 0x16be2d7803e8b53 0xfa2d5c5ab007d 0x16cc01f45ad8b5a) (w 0x8062cc82008b67 0x7f231dc5990c75 0x166440e41fd8b32 0x1a5634a803e903b)))) (q (q (q (w 0xfa343c687007d 0x1a3401f46938d26 0x7c60f8803e8d1b 0xfa31bc637007d) (w 0x18cc01f46398c72 0x7de0fb803e8c67 0xfa0f6c1ed007d 0x7d401f41f983f2)) (q (w 0x21ae556803e83eb 0x2bd2437cbbf007d 0x258401f48738b32 0x22ee647803e9133) (w 0xfa466c8cd007d 0x166433048dd9982 0x23b65de803e8cc3 0xfa47dcb11007d))) (q (q (w 0x141c01f45b18b62 0x12fe25f803e8a0f 0xfa055c0ab007d 0x10a401f41d983b2) (w 0x242e69e803e8853 0xfa48dcc3f007d 0x301c01f46c98d92 0x24ae56d803e924f)) (w 0xfa185c30b007d 0x166479249319bc6 0x126b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,9408379945285042110489),(5,128657491853459),(6,128657491853475),(7,131952268165232),(10,8523808833),(11,49851485795126144171606686325478227984),(12,633902376145720155115045011610),(13,1117009816449097848),(14,1720444884228038718),(16,1477237857751474183),(19,2271867584580155762065474714730502),(22,74224081903657),(25,84626873593025476553809925),(31,1884262),(33,10201727113),(34,972869888757645460),(35,11275534473),(37,990910129816936596),(39,13208337187766832390185),(41,279807093712908632553433726984),(42,118210252169363),(43,136352059293717),(44,102815948365981),(45,96718677547953527160430637),(48,9187343339895665401881),(52,14942214005766452543494),(56,1130532711032996003),(60,118211795427462),(61,58337681405925716353327257),(62,95668115996806),(64,68177842020457),(65,1585320401456996369),(66,1008923425392205920),(67,886396201694758457678284382231),(69,569517102317941753621516615705),(72,11342758033),(78,96716463916146683877253145),(79,311994743918519630106273644550),(80,1950072933779144723),(82,1148554805519777849),(83,117658147291287),(85,77682339423856232456413286),(86,10330460438842279403528),(90,170982179143736),(93,8412670129459619012692),(95,12282175635),(97,1144003376331268222),(100,11611119769),(106,9224480039473648083078),(112,10256777044239291965458),(113,136353737285752),(115,1148536115030319257),(116,9076667379610173989008),(117,96717644530287597777657881),(119,1253523),(120,963857191877664914),(121,1121528809709043769),(122,963870386419859607),(123,963870386419851410),(126,14093884491596093202491),(133,100066363891861),(134,824251651480608791),(136,6494015113553058668695),(137,65591346981557735961862278),(139,10805747849),(142,65289853292827638014066824),(144,135252682399910),(162,140204444623064),(163,77380144655277889911259270),(164,12986944721039938265109),(166,968391031162069145),(170,123156175200352),(171,11437526309087750840345),(173,136902083477568),(174,7010587004609114628248),(176,8117526762517664342170),(178,13208413748961638686758),(179,1585320401322631191),(181,210015244001311),(183,1148554810352132309),(184,1117009818193690652),(185,42706621998084637944824117313815429278),(191,1107989974220087459),(192,619035913036677177452637946002),(193,17181909221),(196,11342758040),(198,703177749821822150881258446868),(199,1477307129198813251),(204,1062181872851422762905601449992),(210,1085497817693896828),(212,96718234970215894344990737),(216,96718677764131256136867865),(224,13208337187766832242723),(226,15237474508084322050083),(233,732891939054749633958316810245),(234,247607956756579826726766428164),(236,140203706073190),(243,103916398542876),(246,92919941062758),(248,100616656707686),(250,96218475946086),(251,100616522457190),(252,100617059360870),(253,819750800968704162),(254,783718705347706983),(255,619041354937053045945206636707),(256,819750800901554279),(259,8377170021392622209718420370817079),(265,123315045777652445849600045),(266,89464680070537568997154854),(270,6510933288656862583106005081890857),(274,9187487474327342465108),(275,1384583),(276,93698245035230814376747030),(280,42540468496134735876010828879073960098),(282,864783497633407033),(283,963858841145106578),(285,12953297049),(288,38386973864503724296372246),(290,616563660694777932726655975573),(294,128655344099495),(297,1126035159055089810),(305,99136086636484344456749124),(306,92366560895079),(309,105565599924285),(314,1106041),(315,14094726672420107149359),(320,1144046262788374705),(321,100067035119783),(323,131957436235947),(324,118210252169369),(332,13577312601638340780073),(348,136902083813440),(353,77378373745328264962113670),(357,6161604372273236992022),(359,1860056472676524094),(360,8855234388183685071007),(361,93695551342179360338010153),(370,120409074065542),(373,12617965716),(378,633863385705038484563487424537),(385,104465886920854),(388,314470926191660845255937884222),(389,58337423101966888421343334),(405,76775866208408262279504035),(407,855787295844155546),(410,14794640053176776130566),(414,1116981778029936668),(424,68177305083945),(429,117110539133075),(439,8523849793),(443,83567246286872),(444,1121517267924459716),(448,139652204789825),(449,1720444883153936415),(454,869299743993495686),(462,1067479020399337635),(463,96718529973994889230417949),(465,2535581004225182918266818543329305),(466,1148524020133937302),(470,116558434115608),(471,100059920670745),(472,117661972242518),(473,8855446054062535483441),(474,1144019321196298385),(497,108312768168070),(498,13355991186),(499,116009349562502),(501,131403183644839),(502,14295728285),(503,2576128492272046993798200480104454),(504,11953868503918762827780),(505,11953940565911115702276),(507,14228750533),(508,15302492357),(511,179226167279687),(512,314470925933212749247818432560),(513,792315780876008606474164314137),(514,1753287),(515,1630311),(516,9187451444438664528022),(517,16577634457),(518,136903762026695),(527,277332120402588647808542720046),(528,16644866168),(529,112710814679174),(532,136903493099622),(533,9187469421997560873044),(534,120407396073606),(535,129203489095814),(537,8634067138275356352716),(538,8744788135112649056320),(540,96717644530285398955761693),(541,13208377722364784074822),(542,7221280614359363798183568682098724),(543,1072109877234029993256435515447),(544,1480776851407632586134903570243606),(545,1153054011731583152),(547,140204577882170),(552,15369609357),(553,1053963817161752604),(558,14020088508100255383581),(559,1585320401457225760),(560,1067479014090604588),(561,66498890031626627358892166),(565,210562785665094),(570,12396716465226405969936),(571,4575256448874035093529),(575,123159329734800),(580,15033852000),(581,137455464046739),(582,96718234826099057001693225),(584,4685968447312394641481),(586,819723306264944699),(606,1148520721599053990),(607,136901479964774),(609,999917878962077846),(612,1108008118578200754),(629,1080994218402095276),(630,12618144956902162350102),(631,1878052727834763290),(633,9076793500193768792262),(637,628948803854358431068067512503),(638,1744450650320982405170890815881220),(643,9372054006909885792358),(647,77380144655277889642823814),(651,12987016787980898795549),(653,32156158460481401055048555854187815827780611022868),(654,17181909118),(661,14020088508101261893661),(663,123160135106716),(665,129207449059484),(666,140203907670182),(668,2150175607069896720337866078683142),(671,633902377806125288379517304994),(673,631421962669094798853391327398),(675,15302393920),(676,14462814860124271362078),(677,1130529414847176891),(686,1008928926708973726),(687,1144037465621479582),(688,1144036915530088606),(691,1499197),(692,8892384611749521432781),(695,1121501872545857593),(715,5050795415295162223945773415358489),(717,75566940577966809700409522),(719,732891635790277062173288349721),(721,9150386794763239178360),(723,108203030288100960288235561),(724,135255903748198),(725,135255903486054),(726,130855172620390),(727,135253219131494),(728,1121527162387873894),(729,1108016363505762406),(742,11843368203804243361824),(748,1860017436120891414),(750,15495773987504701005869),(755,9187437920993384833088),(756,7140274776597630169522229465055262),(767,1080989263283986477),(768,140754200207513),(770,9150670558377631498360),(771,2292152473388247490217567324602400),(775,14295769245),(778,1085473624947933318),(781,1121521665836261524),(782,153826074712310752356334116195437035700228),(785,1720444884227678255),(788,13503521126143666995246),(789,864786247083860032),(790,221502997050022458877900482694169319042982900651851780),(792,140203907735654),(793,132507191599206),(795,140203773485158),(796,140203772993638),(797,1080995317913337959),(798,1144046262788374702),(799,1144045712696524903),(801,38387564223371075929030704),(804,732894659248524227467725119496),(807,628948804075755389299491250324),(813,141303419281617),(814,1157562001888378965),(816,9445877012551163289703),(835,16712130662),(838,17114783846),(841,16577650790),(842,16577388646),(846,1144045712696983743),(860,84631744150467279166054408),(866,732894659248600796907929124881),(868,100617327812710),(869,9187347827555595616318),(877,1153061708313116862),(878,869292046204256390),(894,207996898847158477818741964804),(895,14499438098204019703812),(896,1058443780578132131),(897,14647012050793696116740),(898,14794766178158820032578),(899,126033025614159698469126149),(900,1031444174590025891),(901,972894628239057046),(902,14610172612439680614406),(903,14056927944257059758112),(904,14351918195407746891782),(905,2892119),(906,3481897),(907,3547417),(908,15237402452140289875993),(909,11946590269),(910,3219725),(911,837755300987019325),(912,14462598659850004201478),(913,1945615519412215850),(914,12953428116),(915,3481929),(916,15089787958356128956422),(917,3481959),(918,3481969),(919,3514697),(920,3219733),(922,3252503),(923,3501323175235175789213328727151058178417934340),(924,77378373745328265163382918),(927,3449113),(929,14056563113100126093320),(930,125908645748885),(931,3219739),(932,125357211492416),(933,2292179711696774761222180664901661),(934,309519165702428374188352053273),(936,3416349),(937,3547421),(938,7010586999660775391376),(939,3514711),(940,14020088508101597437981),(941,105561170247744),(944,3449129),(945,36574175336292354722398233),(947,3547433),(948,3186987),(949,1148547113099608242),(950,108203325431493744122060841),(952,3416365),(953,3547437),(955,72543445203088799530090599),(957,3449143),(960,3547447),(961,3383611),(962,3416379),(963,3547451),(964,609123930057148854766536884358),(966,105015240040582),(972,14295728252),(973,14499618272979467206722),(975,3252549),(976,76775866181380615791853702),(977,3252551),(978,487302628425351562695454515688255405555718),(981,3449161),(982,3252585),(983,10872832072),(985,9224227824150619988131),(986,14610298737421724516418),(987,96716463925155532466659369),(988,8449568168489692340358),(989,631424681903499060896927645721),(991,12953542839),(992,3416405),(993,3383639),(995,2031751),(997,92369849565224),(999,139648849559678),(1000,1105974),(1001,1053962173263904832),(1003,125355198398564),(1004,864753257909059625),(1009,3514721),(1010,89070912028700),(1012,3416421),(1013,27038940035551093325420680229868899357935573991428),(1014,1121514519011049567),(1015,32702515386423971390909749122457290711147001020422),(1018,117658617004118),(1019,105563989098560),(1020,100066430959670),(1021,9150553438945709146232),(1022,12986944727638283067409),(1027,136350314676344),(1028,89070643593240),(1031,10872832124),(1033,3449209),(1034,123156175143008),(1038,100067035111527),(1039,116559105376340),(1041,180875971715142),(1042,9224218816401005355167),(1047,2105416),(1048,127006882062505),(1054,4685981958111478079561),(1055,14228406418),(1056,8117526748223207784582),(1057,986391133604241542),(1058,136904567333047),(1059,6003850765341599136528846695989273),(1060,102265454215226),(1062,12101681162682389569604),(1064,8154447272264659714182),(1066,1736839),(1067,1540287703718486089),(1068,869299743725060230),(1070,5050891988826425800490963994853544),(1072,1892487),(1073,12953542804),(1074,96717644530288698027515933),(1076,17181909094),(1077,140754200232038),(1079,140203907399782),(1081,92367097765991),(1083,111225787599528249327460393),(1085,77378373745326065670422662),(1090,135801967935590),(1092,12986944723789992402969),(1095,869292046472691846),(1100,140203504746598),(1108,136905372655809),(1110,8191327264458147020934),(1112,1085464828318040198),(1117,130854165962854),(1125,117108324352147),(1126,58337423106461691351711846),(1129,9445881489758753128582),(1134,9187370361500409806950),(1142,16711876710),(1144,64986884071755370049175686),(1149,100616656453734),(1154,93696436957031684236566569),(1156,125908645748914),(1157,100616656568422),(1160,4990007617582793537179848369430674),(1165,108863933407334),(1171,100616656584806),(1172,1523770),(1173,963870936511217766),(1174,693275741660924309344107044884),(1175,9076761955202013356184),(1176,9372067517708432359526),(1178,136346489118761),(1198,117659959255191),(1199,792315780876008606474164346905),(1202,1116958685869711401),(1204,69521499733056581682929689),(1206,240186664340777328799203647519),(1208,1008892082800304153),(1210,742796666782169733297973993489),(1214,11584834534455804010531),(1216,1860043277261791305),(1218,1876180),(1220,1157562001888608352),(1231,100616455241791),(1233,1157562001888378944),(1237,99135754595085519187116040),(1247,4464621008333759127584),(1284,2023612),(1286,12986944727088997072925),(1287,106390158108042179981795401),(1288,13208377720715449131055),(1289,13208364209916567019561),(1290,12953469101),(1292,991304),(1294,1876077),(1295,16644022344),(1296,2150158270771006118228631549427716),(1297,12617924629),(1299,3547457),(1300,1582191373794258791636246970105860),(1301,25942680003081725013854013281011702741382419578886),(1302,2629929),(1303,36573843258876829008003104),(1304,3383607),(1305,2629943),(1308,3383655),(1309,96768365895825),(1310,14295646361),(1311,14295687321),(1312,1153058410315030681),(1313,3416445),(1314,3121473),(1315,17181958393),(1316,16175112365),(1318,12987070831177568092189),(1319,117110606282909),(1320,10330901836137660358678),(1321,990910679572750483),(1322,9076798002144061595846),(1324,1126035161471426738),(1325,3449175),(1326,3137879),(1327,210562785665046),(1328,1108012515215204521),(1329,4685896365526550503462),(1331,2039880),(1333,9076770979996407218326),(1334,96718234826097956214775833),(1335,12987079838376689066016),(1337,100065961246871),(1338,136901949841558),(1339,1540279),(1340,96717644530288697490612249),(1341,3383679),(1343,14295916697),(1344,15302287460),(1346,120960776315028),(1348,14295728275),(1349,38387564232380474274332752),(1350,38387564223370525569056809),(1351,3121521),(1352,9482775007046586220722),(1353,4612172460518827106333),(1354,136905708183705),(1358,1745043),(1362,15772459181),(1364,215421214167891417464180047897),(1365,125908645748947),(1367,140204444418241),(1368,17181909171),(1370,140754200223957),(1371,2023572),(1372,74356833937019841417511058),(1373,1499284),(1374,2150158270771006118235229424582662),(1375,84631559210148581800673305),(1376,1540259),(1377,1720444882952609847),(1378,135803981758617),(1382,12617801876),(1383,3137889),(1384,1736776),(1385,140754200232119),(1386,1108005918950777010),(1388,972894627769270408),(1390,954858789118541908),(1392,756688304644497463),(1393,869289847181066376),(1394,12617719955),(1396,140200283398294),(1400,990912329042010260),(1401,102258675392541),(1403,869295345141883030),(1405,12986944727638283100185),(1406,855784545857069206),(1407,16040943845),(1408,15302557821),(1409,125908377247917),(1411,7010609527556194648214),(1412,983112),(1413,111225344823623436009480237),(1414,792301272401087145672706490400),(1415,11843273600171770306601),(1417,3763523139640452431888),(1419,16711876791),(1421,1107991623756079254),(1422,1053968221517553861),(1423,3137917),(1424,16643981397),(1425,1720444883154165822),(1426,9371810715761507786807),(1430,732891937394538162075562434568),(1432,111225861386506744800010320),(1433,11437553315291949621270),(1434,131403384955016),(1435,1126035161202704531),(1436,130857387352233),(1437,945879886450996593096080687159),(1438,128658230165717),(1439,7969750132551123648656),(1441,1148555909394112725),(1442,10469974044),(1443,8449599696438547857613),(1444,1581243),(1445,9445602264932320223377),(1446,136905708413121),(1447,421999318507089066469463952974057493045273),(1448,116012168552597),(1449,170436516577287),(1450,633902074024941211750692552849),(1451,11437445230550160171049),(1452,99136086609449551411879961),(1455,3514649),(1456,3088665),(1457,36573843218329037118291988),(1458,11437247068867953811497),(1460,197368176230422),(1461,9445818463005819019433),(1462,11274985512),(1463,84627500849882925092773908),(1464,693275741144415467583658205204),(1465,968378385771675801),(1466,16711868569),(1467,96716463925156082222342169),(1469,118209782268051),(1470,12987016787981905764384),(1472,279803768023152512159233417241),(1473,212),(1474,257522660409556646080314417160),(1476,631423777423040927482622025906),(1477,2109531549120834369277268628602888),(1478,299612925157333124148669841437),(1479,1040435979809603753),(1481,108203546837467422882717769),(1482,299615645498681674095508324377),(1483,4990007617582904271696285201252504),(1484,13208332683068834390054),(1485,11437373172956122243097),(1489,103365368496168),(1490,1582191373794443236556237485244420),(1493,1130507972357013670),(1494,12953297044),(1496,118761551593625),(1498,99135754568056224639950865),(1499,160950341060645181805954252808),(1500,12550774932),(1505,131403183644834),(1507,111225344855152483302449200),(1508,96717644530287048760156189),(1509,140202431144114),(1511,299612925157333121948908331037),(1512,9076653868811560542377),(1515,132506520682669),(1517,2576128491667288936085706539925510),(1518,968378385771675807),(1519,8377244298097395597152884011884645),(1522,1148548761762881719),(1523,3468379733113595944985),(1525,1736788),(1527,17181909175),(1528,3023145),(1529,10957874945921974403120),(1530,111225344855152482161369129),(1531,170979897163798),(1532,540417582215828345356596821566431277760518),(1533,314454603700608953585051533320),(1534,105015307264163),(1536,1117021365079736440),(1538,963857191877664917),(1540,111225344864155832655814697),(1541,732894658104826098746225098777),(1543,137455463973027),(1544,1022612829910598160056230281271),(1545,1466492),(1546,1080995318115123374),(1547,8539503564948875077941629653557256),(1548,11611119763),(1549,12617752723),(1550,12617482268),(1552,8782892480192695123028996668989448),(1555,16712130686),(1557,46527969795707083714542525142395985928),(1558,12953510061),(1559,96718751334931471333040153),(1561,1720444884228038750),(1562,1736828),(1563,111225344855148633400934441),(1564,136905372475575),(1565,1458197),(1566,12617678995),(1568,25636626511),(1570,96716463916148333211934761),(1571,96716463916148333211803673),(1572,193520556695584),(1574,314473343821745466103629717545),(1575,1261038684137005063),(1576,732891938021731961982089986073),(1577,96718751334931471333171241),(1578,103364965933080),(1580,864785694038827049),(1581,14295687325),(1582,84626873593023827017891857),(1583,1157557611426259013),(1584,96717644530288698296041497),(1585,128657491853436),(1586,11437247068867953680409),(1587,1736825),(1589,84629382417778443467038742),(1592,68177841954857),(1594,136353669947512),(1595,84627500849877976820645905),(1596,756688860037980200),(1597,196819561537543),(1598,564532698138107373520033136656),(1599,106115556016156),(1601,11806208974137992618001),(1602,139649990410366),(1603,17047117950),(1604,1720444884026351671),(1605,309519165960682791220285775897),(1606,1445781382856671292),(1609,102262970490925),(1610,1126004373065261226),(1611,96717644530287598515912729),(1613,8782540868951955669640180626825224),(1615,1878069771338743868),(1618,119686534117683002794442758),(1620,38387564200828335626313769),(1621,17114800321),(1623,38386973832962032150175769),(1624,38386973832960382882734105),(1625,16644464760),(1628,103365636096028),(1629,128654404575399),(1631,89070442086428),(1633,1157565308677783648),(1634,1153054008711422112),(1636,1499157),(1640,812160000843639427809382047752),(1641,2892057),(1643,117112149868701),(1644,12885729344),(1645,16643981413),(1646,96718234826097957221621807),(1647,36573474423075646063558681),(1649,108314177724550),(1655,1532077),(1658,1121518367436087494),(1659,864791744305692716),(1660,3023169),(1661,18777536198219978401174215792364224537),(1662,1458237),(1664,96717644530288698296041503),(1666,99135754491495030840434713),(1667,96718677692073663508447261),(1669,1876053),(1670,14295728281),(1671,118761551200390),(1672,31133049917339089525587993),(1674,1026939476592181396),(1675,2892105),(1676,16926990787603447708549128),(1677,126939609415521811590152224),(1679,2941271),(1681,1860056471602651198),(1682,9445602263832808652945),(1683,197368646131782),(1684,38387453524891685003911241),(1686,111225344864159682825420845),(1687,1053962173263577112),(1690,1724935288440676425),(1691,1121523314097201315),(1693,9372067521001866379348),(1696,819742003801809045),(1697,609131789255712101706524459157),(1698,12987016787982039982112),(1701,96718677547956825762431021),(1704,13208440776058034790470),(1705,125358553669732),(1707,99136086636478846428848136),(1708,38387564205356125449076774),(1711,13208620918393929523270),(1712,12885893184),(1713,12987070831177568067609),(1714,111225861386506744732852297),(1718,227055460081734),(1721,136904298922177),(1722,1148554808472903833),(1724,96717644530287598515855377),(1725,140754200223897),(1726,7969952812676565639318),(1727,11812544551),(1729,17114800369),(1730,38387564223371075928965168),(1732,982944339723124794798035222532),(1734,1337603177948045350),(1737,869290396399902854),(1738,16644210808),(1740,4685909895569302077472),(1741,11437445227251558064150),(1742,15827770333838069653529),(1743,860287595661549730),(1745,1914087023149891622),(1746,31435871654545605177688086),(1747,1148548761561784510),(1749,172879561212315112242957625037848582643718),(1750,129207985799341),(1751,140204578537635),(1753,13023653535211940134920),(1754,215420307252143246413494665236),(1756,16711868629),(1758,11745296521),(1760,131955623436400),(1762,140204444491989),(1763,1121517267924459668),(1764,14026997897),(1765,1153054011731345489),(1767,14228693133),(1768,132504104542374),(1769,7969817686545936883848),(1770,116560850264148),(1771,12987079838376621506589),(1772,117109935153309),(1774,11584834533905108541466),(1775,9371783744745506840637),(1776,138002401026172),(1778,125354527137816),(1779,1008904183334305876),(1780,75566940483363176556175494),(1782,84628386370172851560062996),(1783,11437553315291882373142),(1784,1544804498559213655),(1785,76775866208406613012037795),(1786,11611119764),(1787,105565130080320),(1788,105565130121280),(1789,38386973832960382815485977),(1791,9482747966749674209344),(1792,1157562000948854848),(1793,1157562006384918640),(1794,9445602263834016800944),(1796,8117540287063797284998),(1797,9482747939264165445696),(1798,14093884491596093153335),(1799,9482747967849185853504),(1801,1157562001888510016),(1802,1157562001754292288),(1806,136905371926652),(1807,77076917049169904617586839),(1808,1466422),(1809,103366308110390),(1812,14093884482798926389303),(1813,9445818447612454936752),(1815,3800421132487614603289),(1816,1107991623756079270),(1818,14228455464),(1821,227054990180374),(1822,116561118470208),(1823,7084252354570109820987),(1824,1860043276791914518),(1825,1117008714118381652),(1827,1107986125593821343),(1828,114910777647249),(1829,139650594390142),(1830,100616656674968),(1833,1466426),(1836,1144042962843959422),(1837,11342643239),(1839,140754200232062),(1840,76772988219047902739619865),(1841,16175161573),(1843,9261296970277639069883),(1844,139653278580821),(1845,309519165554746328059786534937),(1846,5152044038000525467511848698093593),(1848,72544035643007747563986972),(1849,17046683733),(1852,1867988),(1853,85),(1854,14228357148),(1856,14020088505352818630716),(1860,14295720093),(1861,125356540403766),(1863,16644014165),(1864,12214509622),(1865,12617998484),(1867,84628386293598462681464849),(1869,11437553315291949621286),(1870,1860043827621445670),(1871,9482747975546706985060),(1872,9482743415871583944800),(1873,9482747950257939415094),(1874,8006850782430895980628),(1875,136903761911961),(1876,131956697014313),(1879,16711852231),(1881,2580791),(1882,125355198398549),(1885,11437233557518174855187),(1886,9187343339895195615257),(1887,12953542819),(1888,139653279285374),(1890,96718529974004236354453529),(1891,141303419363557),(1892,959355791273533464),(1893,117109599527069),(1894,1212477),(1895,15033172053),(1896,15034122336),(1897,12885598272),(1898,136355548995696),(1899,1581114),(1900,1116981778298609784),(1902,16644022339),(1903,12550643865),(1904,136349643415576),(1905,8121032745),(1906,11275280424),(1907,16644735096),(1909,17046683769),(1910,16644833376),(1911,529884280681270071676941967384),(1913,2031828),(1914,14228070484),(1915,15301836921),(1916,14362288214),(1917,1867897),(1918,10469679132),(1920,136351724019832),(1921,136354743689336),(1923,131955623403632),(1924,103912170799148),(1926,136351388475512),(1927,97867676278827),(1928,72543445158030259979558956),(1932,136352059523192),(1934,1116976274834137129),(1935,1116976278793625657),(1939,16644571200),(1941,1116992774420832313),(1945,1116958685332807721),(1946,33249297426088229165383702),(1948,1116985073611890761),(1949,7969754636150751002769),(1950,855784546259722390),(1951,16107044949),(1952,100617126486179),(1956,1026921327065661468),(1957,6511262604583708035546904524955656),(1958,564555667839405557962009550873),(1961,9150544416351278243960),(1963,11543420972),(1964,15301640277),(1971,1116961435118215229),(1972,968374536876777616),(1973,136903493345433),(1974,106115087179830),(1976,12617752660),(1977,136903627563161),(1978,11611119700),(1979,1540282205959020614),(1981,136903627808951),(1984,1080981019430133872),(1989,959370085595840540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a418c831007d 0x1664738464f8b32 0x250669b803e9273 0xfa4a3cb8f007d) (w 0x16640ff49519672 0x2586608803e83ff 0x22a42ec85d007d 0x16644b4408b8b32)) (q (w 0x259e530803e92c7 0x30520c7c599031d 0x14d401f49698b32 0x9162cc82448a6b) (w 0xfa3b5c76b007d 0x1664143453f8a7e 0x16662cc869c850f 0x397a01fc861007d))) (q (q (w 0x543e787c70dc6 0x1c00282750fee 0x3ad234ec7c71ae6 0x1a7426b8add130a) (w 0x1cc0358007000a 0xfa035c7c700ea 0x394c5274073907a 0xcec1a683410fca)) (q (w 0x47203ac007000a 0x6843f2880909b6 0xa4015818b0336 0x1403588150f8e) (w 0x14e43fa411d800e 0x14546a2853719ea 0xbc427801f0c0e 0x1403588150f8e)))) (q (q (q (w 0xf0c3cb87e3000e 0xa64362811d00ea 0x194c2eb803f03c2 0x1e543b0872d1812) (w 0x1d408e83c30f26 0x21543e8830f0556 0x205423687cb005a 0x7e003800500d6)) (q (w 0xbc01584cf0811 0x1cc3e7402d8f8e 0x205400f87f70dca 0xb43fa87c700d6) (w 0x7e42a8007000a 0x382c37080150f9d 0x9d40038005001e 0x7c407402f8f8e))) (q (q (w 0x7e0038005005e 0xa401584db15b1 0x38bc43440298f8e 0x1f2c3e880291012) (w 0x215401687f50f8e 0x1ebc0028007003e 0x161138007000a 0xb3a003c911098d)) (q (w 0x7e72080d3133e 0x2372014c4cf000d 0xc10187af1c5e 0x309c01487f50f9e) (w 0x207c33c8807002a 0xf941f380f91cf6 0x16a2015c0050ff2 0x210412288690d86))))) (q (q (q (q (w 0x316c6e2853106f2 0xc101802b04a6 0x108c1f1842d07ca 0x309c73d881f01f2) (w 0x19e400a87cf100e 0x2943e5402b800a 0x543e7802b0636 0x203c07c8679100e)) (q (w 0xb637785068057 0xbe2a0816b0ad9 0x13f201fce23114d 0x2ec4e440238046) (w 0xf43f5810480d7 0x1ce3b3871718ba 0x1cda03ac3ff0b49 0x19e44ff40bb8686))) (q (q (w 0x1f6002807c820b 0x185208ec0050719 0x143c4416b800a 0x94e002878c844f) (w 0x22b213ac00510b1 0x142114299800a 0xe360028850859f 0x10ba1f3c00507cd)) (q (w 0x1421643ff800a 0xf8e00283e28813 0xb92211c005111d 0x1442142e5800a) (w 0x10be002850e885b 0x22c227ec0051a1d 0x14466450f800a 0x175e00288d28adb)))) (q (q (q (w 0x23c230ac00519c5 0x14704469d800a 0x1cde00287a08d8b 0x1e236ec0050db9) (w 0x146f44079800a 0x1e360028d928f13 0x2102185c0050615 0x1423147a1800a)) (q (w 0x35600280d488c7 0x81a39cc0050e71 0x143dc4207800a 0x51e00281468f5f) (w 0x44a161c0050585 0x1443d4113800a 0x27f4365889a800b 0x120434986768f73))) (q (q (w 0x8f402c81808f8f 0x95410d40598012 0x25403e41818432 0x2561eb827d02f2) (w 0x13ec3278a951a85 0x95634484cf0902 0x2d240eb8dfb126d 0x275c44d87770312)) (q (w 0xd4c49b427d923a 0x2a543dc8ac506fe 0x380c700827d01f2 0x247434c848f076e) (w 0x294717800284fb 0x309c54a889b0eee 0x9f44a980151402 0x275c4ca8699123a)))))) (q (q (q (q (q (w 0x41c71d873a814b 0x29213eca7501a6 0x136c38540a5908a 0x358c526889b0316) (w 0x21c48e44fb8fb6 0xd9c0528a7513da 0x13ec51c8a7b0d7e 0x12c4069899507fa)) (q (w 0x385470080878a7a 0x226c6be88bd0c02 0x309c345891d01ba 0x275c1db88ed0d4a) (w 0x13ee4e480d31b72 0x275c45e8087097d 0x384c30789e31b72 0x24741db8bef1c2a))) (q (q (w 0x226c6dc89d701ba 0x123c27d84db09ae 0x12e066804a810f 0x13ee5be8d1716b1) (w 0x1f2327c0e500f9 0x357c00f470b80fe 0x28e430f85b907fa 0x1f460728302803f)) (q (w 0xf6a3f2c3cb0dba 0x10142d747eb84ea 0x536203814c8ff3 0xf0240ac2df0ced) (w 0x2e5214dc29b06e2 0x18c436a43c18692 0x21062e9869a903f 0x5aa421c3fb0b65)))) (q (q (q (w 0x80c3dd41ab8356 0xb6c5c484aa8f77 0x33d40148d430ab2 0x2a42014c4810d0a) (w 0x33d40148ad305aa 0xa63428481080e 0x25c43c9834d0785 0xf462d8c17116e)) (q (w 0x16f4014898f12c6 0xecc4f389e30d0a 0x1eec46c831b028a 0x2abc4a6869901f2) (w 0x16540e4859a8053 0x22642d788dd0d86 0x2c720a2c6850b52 0x23b21d9cbcb0ed6))) (q (q (w 0x101c12a40298052 0x396c6ac425591da 0x2941bf88d90b76 0x1a9c48b89630dde) (w 0x3e475f8929162e 0x2534476898f07fa 0x274434c89e9002a 0x13f2014c02904aa)) (q (w 0x27a2014c029010a 0xf6a042c9e30c86 0x2411b80f105a2 0x29d4090823103e6) (w 0xa8404283970dca 0x28544f188f70bf6 0x1a2c46c89e7169a 0x305c68d408585aa))))) (q (q (q (q (w 0x330c35040a58636 0x9f41b380a50556 0x316c45b8971069a 0x253400a831b13d2) (w 0xf42e1868b010a 0x1a644f388d912c6 0x263c1fe84cf01f2 0x2162478029044a)) (q (w 0x1a6400a87bb13d1 0xdfc6ac40a581f2 0x38045a485bb1252 0x75c052894d1346) (w 0x60c4228189122e 0x263c1fe80f9010a 0x2162478029044a 0x2532052c4a305d9))) (q (q (w 0x17944f4802d002a 0x89634386990d86 0x89455584890ced 0x21434385a910d2) (w 0xa601484cf080a 0xa44ef867f13cd 0x1a1c52c80588053 0x896345892e810b)) (q (w 0x2412014c0291da1 0xa846c24231862a 0x123212ac5bd0bf6 0x55444a427d861e) (w 0x3b3c6f341558052 0xa444a815505b2 0x23b475389308053 0x122616e84bc82ab)))) (q (q (q (w 0x28f2014c0291dd9 0x6d479d44ab85ae 0x251c0488274836b 0xd7c527409183e2) (w 0x166e16c82ec897b 0x1c323b5c1fd0609 0x213e5fc821b006e 0xe4e5bd839303f9)) (q (w 0x21460bc8177160d 0x215615e835d07a9 0x1e340f7811115ed 0xafc159807c8223) (w 0x2ae05585b08567 0x252a15fc37f087d 0x10fe34586890b2e 0x25822cbc7171259))) (q (q (w 0x14542b9485986fe 0x103434f486188ce 0x115c22d85a0881b 0x170c41184128d3f) (w 0x116422b8455007a 0x2a605486769047 0x251234fc5b70d3d 0x1bc443dc9bd002a)) (q (w 0x2512447c9b50dc6 0x22560d089bd0dca 0x1f6c41a8c491882 0x223c01487c314b6) (w 0x259c48748998d32 0x268444c84bb01ba 0x116422b8eaf1b72 0x39ec4ce48ad8d0e))))))) (q (q (q (q (q (q (w 0x317c4d848ad915a 0x115c22a8b59081e 0x2254624440f807a 0x1eac53d87df0d76) (w 0xa422c845b0f4e 0xa222dc699111e 0x6cc01446e38dc6 0x135e26b80288367)) (q (w 0xa2269c4d30051 0x1bc401446eb8dd6 0x137626e80288de3 0xa226cc4d90051) (w 0x1bcc01446ed8dda 0x149e29380288de7 0xa2373c6e70051 0x149401445298a52))) (q (q (w 0x11e623c80288a4b 0xa22bac5750051 0x153c01445538aa6 0x15462a880288a9f) (w 0xa22abc5570051 0x15dc01445558aaa 0x15ee2bd80288aef 0xa223ec47d0051)) (q (w 0x1334014447b88f6 0x15e62bc8028899b 0xa20dbc1b70051 0x147c014457d8afa) (w 0x148629080288a3f 0xa22a6c54d0051 0x6e401441ad835a 0x16262c480288373)))) (q (q (q (w 0xa22bfc57f0051 0x161401445838b06 0x16062c080288b0b 0x14ba014c5870051) (w 0x158c2ae452f8ac6 0x157e2b1855e8abb 0x1bea23fc56308fd 0x158c27045878ac6)) (q (w 0x138e2b184e289c3 0x14c2296c5630a59 0x158c0de45318ac6 0x13962b184e4837b) (w 0x1bda26fc56309bd 0x158c37a46f78ac6 0x158e2b186f88deb 0x214237cc0f90f75))) (q (q (w 0xd2c07546fb82f6 0x276188809c81d7 0x169a00cc3a10031 0xc6c20145a78b7a) (w 0xe8e1a583a28807 0x211a2b4c4250ad1 0x171410e47bb8b86 0xb6372802c843b)) (q (w 0x1f40b586330ccd 0x16240be81b9108f 0x115c6b6417d8afe 0x134c351485188b2) (w 0x25c2bf488f8d12 0x19e44dc48958b06 0x22de26b89b51163 0x22dc33c86a71369))))) (q (q (q (q (w 0xc845b748b79372 0x234e0db811e919b 0x26d437886e310f5 0xece24083b290f7) (w 0x26e445b867910f5 0x2106190884090f7 0x22de4588db91369 0x236606684db1a29)) (q (w 0x23c64588a951369 0x3ec62488510fb5 0x12ec22d84550826 0x23c444686a11132) (w 0x22dc4d088b1136a 0x116422b887b130e 0x21142db89a888ab 0x12ec06e890f115a))) (q (q (w 0x115c45889b51132 0x16de4d0888d08b2 0x172c63e840f0b51 0x11542db88d11046) (w 0x23c444686a108b6 0x18c45b89a1080a 0x106420b806700ca 0x22c44da887b0836)) (q (w 0x1bbc0c1440f930e 0x20f434f89b118fa 0x544d089451a4e 0x103c61386870d12) (w 0x18c22c8457130e 0x106420b806700ca 0x22c44da887b0836 0x18c340899c80c7)))) (q (q (q (w 0xb5404840639372 0x19e02a880e80cb 0x24631082950ca1 0x103e27f85010ced) (w 0x108a20bc4f90991 0x10661eb83dd072a 0x359220dc53d1865 0xf8c2ca44238bda)) (q (w 0xb4603b82d088ab 0x187c6b282590ca1 0xa843b1425988da 0x11660dc827488af) (w 0x28aa22dcc211035 0x18c5d244c980c6 0x13fe031870c89f3 0x1c42280c0630f69))) (q (q (w 0x18c03445b780c6 0x1886031872080d3 0x1ca219ac0630669 0x18c3cd469f80c6) (w 0x1c1603187048e1b 0x3292388c0631579 0x18c5a7472180c6 0x1d8e03187a48e53)) (q (w 0x9a3cdc0631451 0x18c510402780c6 0x84e03182128f4b 0x2ea316c0630c59) (w 0x18c03940bb80c6 0x18e031884e80e7 0x16a23dac3151951 0x1c0c27f48238c2e)))))) (q (q (q (q (q (w 0xa940018902908b 0x397a427c0150556 0x1374351485189ae 0xe7e0ca839e90f7) (w 0xfc43cfc79f0a01 0x207e346881e911b 0x226616a86950ced 0x2612456c35f1835)) (q (w 0x34ea458cc27152a 0x1a9245bcc270d06 0x22dc4f948d189ba 0x53a478c8b1116f) (w 0x39620a7c12b0166 0x2cf247bc5250a3e 0x6b442349059cc6 0x1012423c6f30372))) (q (q (w 0xa1403e490f89a6 0xf54412816a850b 0x19ac3378353028e 0x27340c18b00904b) (w 0x36343dd49118dde 0x13e248bc1e1062a 0x2cb40e78291053e 0x78401e87bb0b3e)) (q (w 0x6b40dc807c926f 0x253608b83dc928b 0x224134817b0509 0x2c3c246417b84de) (w 0xa161a08369061e 0x1b721b6c36d1a01 0x12361ea83d7035a 0x210a184c61f0611)))) (q (q (q (w 0xd245bb484383ae 0x69c1c783d892c3 0x207e2a7881e834f 0x5aa198c11d0661) (w 0xd4c2178e050df6 0x258e516859e8df7 0xda41698a330f6d 0x134c2604967861e)) (q (w 0x33464282ec89a7 0x342c4e7496b81de 0x25ae4b58ec112d6 0xd7c56080c31759) (w 0x14747758a0492e3 0x25e633c8a0492e7 0x25e24c3ca891c95 0x6540cb89590de2))) (q (q (w 0x281c4b9896b1142 0x281426b8a84931f 0x25640d085270cf2 0x263c46180cf12e2) (w 0x39ec4e7896b1142 0xda4554498f940e 0x1cfc61d81029327 0x277406e898f0f26)) (q (w 0x248c73d89cf1b72 0x8a24cec96b1142 0x1cfc3bd81070062 0x1ad450682128063) (w 0x146401888270fbe 0xa8c500869f0dda 0x2741e1828f109e 0x230c481899d00b6))))) (q (q (q (q (w 0x24f474482d719de 0x277419d80dd1326 0x21e45028db9130e 0x39ec4e789231306) (w 0xebc4c78a0712e6 0x25e2018c96b1142 0xc650380310d32 0x380a02dcc8b1335)) (q (w 0x240c4bc89a31cda 0x261c461833b06ba 0x281c018895912e2 0x228473d89cf12e6) (w 0x39b4450403192d6 0x380c5f7409d92d6 0x240a114c03112f2 0xc4114809d185a))) (q (q (w 0x9d45e8869c813b 0x268c35042298d2e 0x19e450282a3984e 0x230c4ac8ddf013a) (w 0x2743df8030813b 0x25644b88959140e 0x31c726802a813b 0x228473d89cf1576)) (q (w 0x1efe018809d12d6 0xac1958c2712f1 0x261c1db8abb018e 0x228404e8e7b139e) (w 0x1a018c03112d6 0x192204ec67505b6 0x12143e7432b806e 0x118e26b8ecb08c6)))) (q (q (q (w 0x66c45080c91185 0x309c46840c98342 0x149c23146498192 0x22841c081951186) (w 0x32634c80c90c92 0x2f2231c09900f9 0x26c07087330e62 0x13fc3d18074817b)) (q (w 0x2cda03ac0dd01b2 0x1bbc43440d985b6 0x1cc645b88a08c93 0x326c0a484b30179) (w 0x74c5ac8571015a 0x29e41e18ded020e 0x1c5c3b387ab0fc6 0x2034402880b144e))) (q (q (w 0xf4155846d0b8a 0x3db445340bd8636 0x12ce38287d48293 0xf6a382cac11f15) (w 0xac20dbc6f3036e 0x16ba0c0c21b0302 0x102e44f89cd0816 0x12d40eb83fb0b3a)) (q (w 0x20e43c0875705ee 0x19e434d8b231076 0x32bc69188110cfa 0x7b440742f78a7a) (w 0x238c44f840b01de 0x20e43ab84b507f6 0x14f433c867d1646 0xbde17b83170632)))))))) (q (q (q (q (q (q (q (w 0xbdc5918d351431 0x2cb437f42f78a7a 0xac610882b1039e 0x1e32205c71314dd) (w 0x28f44e642b7856e 0x255a25ac67d0cf2 0xdd433c89291692 0xcba17bc2f706fe)) (q (w 0x211c2c241398272 0x158409b8160865f 0xf6408e847d0b0a 0x1bcc29381b3034e) (w 0x5ac0988160834f 0x4c629381b3034e 0x3da20b0c48507cd 0x251c2028041051a))) (q (q (w 0x23ec4a8890b0d92 0x1043f541a79062 0x15b21ecc2210222 0xc2c110804105aa) (w 0x7c4ed430b83e2 0x1bd426c8ef4803f 0x6dc1d2c699074a 0xf3c34c8a3f09be)) (q (w 0x6de16a83c916e6 0xf3c0db81150455 0x28ec13a41b78cfa 0x6dc08983d387a6) (w 0x89c56284de87cf 0xf9c16383cb0452 0x89e0db869905aa 0x1b74072867d0749)))) (q (q (q (w 0xf4c11386f305aa 0x882089c113036e 0x6de3f28303022a 0x44c26e84d91dcd) (w 0x137c7a98aba844f 0x89c08983070d16 0x6dc0f582d516e6 0x45436e822a8227)) (q (w 0x28ea089c11301ca 0x44e08982750796 0x88a08ac6f313f9 0x193c08f41b78fca) (w 0x20fa08fc78d036a 0x47c0f580bf019a 0x2fe0db81ef0226 0x44e1fe8b6902c9))) (q (q (w 0x47e4ed867f13a5 0x1f2088c2b70221 0x6de07283011696 0xf6436e83c50fa1) (w 0x89e05f8111000a 0x89c0f780bf036d 0x1a2c26f8dd2836f 0xf6c1838755043e)) (q (w 0x44405f82d51696 0x28ea0f7c1b7044e 0x28fc0f78275078a 0x12c405f8111000a) (w 0x10410f87ea800b 0x1061138111017e 0x3bca05dc97d0175 0x48c00284dd09b2))))) (q (q (q (q (w 0x1608881b70082 0x536185814d18cd 0x5341d880c10fe9 0x10408d822703d6) (w 0x30600281b70222 0x89c0f584d51db1 0x10409180c10236 0x2762020c1b70222)) (q (w 0x14060804117de 0x24e44614005817e 0xb3c29884328083 0x1f4205fc3ff0812) (w 0x1aa412640c1872a 0x44634886df17ca 0x46e26e86e30d4d 0x1c42091c47d0131))) (q (q (w 0x16aa0a6c12d0252 0x22c473441b78c2e 0x16ca0f7cf6b139e 0x3bc403421f880a) (w 0xade5bd87f8844f 0x249a163c40f0a05 0x150a180c8e11e02 0x281416a88e10c82)) (q (w 0x391c1598955002a 0xb5400a8a050d22 0x2aea159c95511c2 0xe960f5830b8036) (w 0x391c159850f13f9 0x272c34882d5074a 0x255400a8e7b140a 0x17ec32142b391c2)))) (q (q (q (w 0x391c3488a051406 0x3b9a1d8c30105aa 0xff41d883a5874a 0xa3c16a8bdd13b2) (w 0x1b741ca82bd11fe 0xacc16489fd0b76 0xace4cb830111c2 0x238411183a511c1)) (q (w 0x1c433b42238566 0x19a42ef859880e3 0x11ac36042b38cce 0xf6a180c3fd0c3e) (w 0x2ba21cac6f3128a 0x1e1c19243a59c3e 0xec631282330e46 0xf2e560801b05e1))) (q (q (w 0x136028804d0175 0x23aa05dc4d911a5 0x1b843778903002a 0x5437c890287a7) (w 0x3c4448143d991fe 0x23ca1f3c6ef0dca 0x1a0c47c440f8d02 0x137e19d8d0c88d7)) (q (w 0x1a1a1e9c3d311fd 0x1bc454a8db907ce 0x143e47f801511d6 0x23fc2878c271529) (w 0x180447f450f9102 0x240420788810a1e 0x11ae23588f2881f 0x215c38680db0a91)))))) (q (q (q (q (q (w 0x143e1fe8f770972 0x240c26b86e31cbd 0x23ac73d801511e6 0x135c569454391fe) (w 0x23fc26b846a8a93 0x23fc2a186f10306 0x23fc2a186f10d4e 0x150e206886e88d7)) (q (w 0x24042fa80bd178d 0xaac23581a11cf6 0x103c1ec88c50ba2 0x1a843448f10817b) (w 0x190423588690a3a 0x2ad447f456191fe 0x38bc61c88e68adb 0x23fc434840f11ea))) (q (q (w 0x23bc2b6856111fa 0x167600a851c8b33 0x23cc47f859911d6 0x24a41b388248b33) (w 0x239c6138cb1195e 0x2fbc35080f311d6 0x23d42cc88c507b2 0x3e447f88f30ada)) (q (w 0x158447e846b081e 0x1fb461940f39eae 0x23f423583e7080e 0x23fc372890307a6) (w 0x174468243e781e6 0x12fc2c788c507d2 0x17b453d87ab07ce 0x322c47c87db0fbe)))) (q (q (q (w 0x23bc236874d16fa 0x103c4528519032e 0xf4c47e890108d6 0x23fc7ab88f301e6) (w 0x15867ab88f30c1e 0x15b662d85191149 0x6842cccb7d11dd 0x231420187970fc6)) (q (w 0x23ac235840f07b2 0x3cc1e988fd0ac2 0x11ac73d88f30ada 0x141a2b0c5671202) (w 0x1662283c5a915fe 0x2b3c1f3456d8fc6 0x133c47788ed16fa 0x3cc1e988fd08d6))) (q (q (w 0x14f412043e791fe 0x23cc1f388f501ba 0x103c28c81970d02 0x11ac1e985631202) (w 0x1584473890301e6 0x90463f8cb88483 0x3cc1e9846b0ac6 0x6c42b687968483)) (q (w 0x11ac0d089010a32 0xf6446283d311fa 0x23fc12086e511d6 0x33ea1f3c40f01e6) (w 0x9ac1b485910bda 0x23bc2e88e8911d2 0xebc427846b11ce 0x23141e988fd0ac2))))) (q (q (q (q (w 0xf9c45288eb07b2 0x9043728e7b11e6 0xf6620780f311fe 0xf6447c80bd11dd) (w 0x23f412086e511d6 0x2f647f80f307a6 0xbb4066892f0f11 0x3ce240866d05aa)) (q (w 0x90613d82731d89 0xf520d6c1ad02d5 0x6b41ea4095812a 0x31420d6c6f307ae) (w 0xa62139c5d30642 0xd54098427b94e6 0xd401c84f88263 0x2f433c890086ab))) (q (q (w 0xbe61b982f8817b 0x12a21e9ca391421 0x13f21ecc481099a 0x2bea1f3c0cd09b2) (w 0x1e6c17d440f8a32 0x158624084e288d7 0x1e822b6c4710ca5 0x88c48f459985b6)) (q (w 0x12b42b084ae8c9f 0x1b065f98c0a8ac3 0x2da42d046c98bee 0x1c8e26682068e1b) (w 0x68e0c881a30c41 0x1aea274c4e90ae1 0x13a42b946bb8a76 0x15ce2668a5489d3)))) (q (q (q (w 0xf7e1ef879f07e5 0x23021f9c4810e45 0x135c35147338cfe 0x1cce39988b88eab) (w 0xed40c2827f00f9 0x18a13fc3d707ba 0x203451887671d76 0x19341c283871002)) (q (w 0x7842fd82a104aa 0x366a031c61f0b7a 0x291413e43858f02 0xf4c3c7427d8d6a) (w 0xb1405e43b599ba 0xf4e5eb80bc858b 0xa5c0ef89631889 0x1e7e51c8a12852f))) (q (q (w 0x1e8e0cb8db3081d 0x2e5a235c38708d5 0x1f4634484cf0902 0x1fba3eac5df0b51) (w 0x1044395843708e2 0x1e9c3e481df1aae 0x187c71d84b91e6a 0x11c601e83fd0b76)) (q (w 0x151406d8a5f0d7d 0x1afe1bf83248a8b 0x87a3efc4dd167d 0xc5449047e58d0e) (w 0x14bc3ef8681113e 0x175c5aa827f0282 0xd741ee82bd0586 0x32a43f247eb97d6))))))) (q (q (q (q (q (q (w 0x14cc43e82810fd6 0x21fc56082b503f6 0x226c450888f1252 0xf7415e87df198a) (w 0xb0c2eb827f16aa 0xffc697428186ba 0xa042908529115a 0x2d5413f8ac10fbe)) (q (w 0xf7415e82c30bae 0x2b0462a428186ba 0xa0444142b586ba 0x9fc15a852f0fbe) (w 0xaf416185d716aa 0x266213fc35d07ba 0x1a845f3868708e2 0x276c503831501ba))) (q (q (w 0x1a0443a897f11c6 0x33144478e911e7e 0xaf41eb83670bae 0x106413f8beb07ba) (w 0x1024296427f86ba 0xa0629788ad059e 0x9fe1ae8ac104fe 0xbc415ac4a1017d)) (q (w 0x1a9a161ca891582 0xfb416183ff89ae 0x1a9a13fc35d04fe 0xbc2161c7250942) (w 0x1a8a0acc35d02b2 0x564297857d1412 0x5661ae827f0586 0x9fe1ae8ac10501)))) (q (q (q (w 0x123c1788f710569 0x564378827f1512 0x14c20acc35d1582 0x47a13fc2cf0812) (w 0x47e0d083111326 0x221a140c2ab0c0d 0x379444f42b58572 0x239437088de8587)) (q (w 0xfb63a68942859f 0x102644f811f1241 0xfb220ccecb0c55 0x221c20c88ab068e) (w 0x5644ab815b0572 0x56421a859087db 0x17b464589428833 0x148c45583470b22))) (q (q (w 0x255c1f6894f0832 0x5640ad82b9110e 0x8f41c6805887db 0xd5c5dc86ad0f12) (w 0xfb4494441985ae 0x19042b186850832 0x16521f6c15902b6 0x2a5416186a5093e)) (q (w 0xfb400a8c270df2 0x1aac38444358d32 0x12843524471902a 0x309c00183af1576) (w 0x21fa294c699002a 0x309c21a8529152a 0x10d634c83ed002a 0x2e02294c00310fd))))) (q (q (q (q (w 0x14b648c899106d2 0x3452297c48f1ee9 0x225c0668bb10932 0xb6413f44998cfe) (w 0x227c06680ef05da 0x136c161427f8932 0x287413e427f84fe 0x2c0c6d7427d86d2)) (q (w 0x2aec764849b102a 0x227c44d827d1106 0x141413f8a9506ee 0x309c20c89290dc2) (w 0x10d434c83ed002a 0x2df4417427d8a5e 0xd0420187970fc6 0x29b213fc1a10a0a))) (q (q (w 0x9fc460833f0b9a 0x2f2213fc1a10a0a 0x3e021bbc341191a 0x2aec252849b08e2) (w 0x24a42828377123a 0x1a6400a8c270832 0x11c433f8e9e88e3 0xc6c13f89ff117a)) (q (w 0x24a421a852f04fa 0x5461386e10832 0x9b213ec69907da 0xe34298844d089e) (w 0xd6c25080bf047a 0xa0205fc3571772 0x1ad213fc31b0342 0xa062fd8877151e)))) (q (q (q (w 0x11fa1c6c6990b39 0x199c22183ed9c92 0x10d66bf8b988833 0x10d4221c18313e1) (w 0x14f442b87c90e56 0x1b2221ac2c91332 0x7442e582a108da 0x113e52480bc889b)) (q (w 0x3a4a13ec27d0179 0x25944fe4471867a 0x3400583e48933 0x22bc2e888bc87cb) (w 0x27242e8898a8937 0x14d4757852f9cf6 0x78434681d70b5e 0x68406e8bb68a63))) (q (q (w 0x14d429884988a67 0x1642298c1e103ae 0x15f64b289fd0c0a 0x1e0c3b9804d04c1) (w 0xdfc35a8821105a 0x5b434f459d868a 0x17540cc8b331bba 0x20ec41c87810f0e)) (q (w 0x140420f87ad0d7a 0x167410985f30c06 0x27620b6c37f0a32 0x29ec42c8e290d26) (w 0x1ad42888f708427 0xd7c50e82131042 0x24a41a2816d117e 0x9452480bd1692)))))) (q (q (q (q (q (w 0x824102820b03ba 0x544aa897b041a 0x15f427381e10b16 0x19042988a051406) (w 0x7760668c7482db 0x22740ee80bb18e9 0x31d205dc0d301ba 0x121c2a684c5099a)) (q (w 0x34c05d89d90d26 0xd7c29081628177 0x25ec024804d117e 0x1261bf801512aa) (w 0x13402481b3117d 0xdfc00a895512f6 0x12450e82608093 0x1de43c28327024e))) (q (q (w 0x2f41a280bb1666 0x82c012876f1492 0x544aa8209040a 0x5b4501857d03c2) (w 0x962988a0506fe 0x2ccc00a80bb12a9 0x78410580251462 0x28140b68a030afa)) (q (w 0x11c23140258a62 0x16242c284d90aa2 0x18cc32c8657128a 0x101409885ad00be) (w 0x1bcc21282e50f8e 0x2614024c51f0d62 0x544aa824f0b22 0x942278929140a)))) (q (q (q (w 0x14c40eb820302da 0x9624c857d03c2 0xd145998eb3064d 0x3ccc4f7404d86fe) (w 0x253a012c0250177 0x56a093c9f3002a 0x250a098ca01002a 0x14c42e8899b002a)) (q (w 0x16bc763840c82c7 0x4c434381270b56 0x266a0b6c15b0702 0x56c00a816d0b96) (w 0x9429881d702c6 0x141c754416383c2 0x14c434386491d5e 0x5b60b181e1004a))) (q (q (w 0x14ba0d9c9111391 0x940b1864902da 0x266433c802583c2 0x4e2012c0250ba6) (w 0x15043b14139871e 0x187c23684730a7a 0x1f1c4ec41638b7a 0x5b6335866f0d0e)) (q (w 0x2a4a0eecb0f1a0d 0x222c443846d143a 0x546c188a0840b 0x183405e42098d32) (w 0x226a106c6690417 0x81644382050412 0x2f2104c6970ae5 0xdbc44f42139b5a))))) (q (q (q (q (w 0xb96153856c84c3 0x34b21b7c5f717e9 0x984443438f8542 0x1a6c3cf8810881b) (w 0x29aa20fc5c1062e 0x1096268868f080e 0x2662231cc3d0fed 0x273421289db0eda)) (q (w 0x11ce2f48570884b 0x2f2243cbb90179 0xda4592435d86ba 0x1366375895689a3) (w 0x1f0c4ed88571331 0x136436d85530a6e 0x107c30b82d30cf2 0x20445188b5706ce))) (q (q (w 0x78474d8a07062e 0x19e418b88111462 0x1c4423684e889b3 0x1864195851700ea) (w 0x281a273c19703c2 0x204451881e11d36 0x372a280c3170cf2 0x14dc2ad857102d6)) (q (w 0x139c4ff86e90db6 0x25fc06e819713b6 0x107c30b8501113e 0x1f8c40d87671472) (w 0x78417d8b651032 0xdf41b382f316a6 0x19e44088a3116ae 0x255c18b85c109b2)))) (q (q (q (w 0x204451882d30cf2 0x351403a44e7862e 0x1e8203ac1e10656 0x2d140678ecb1832) (w 0x2f42b585050002 0xac2000c2a10c8e 0x8643ba800112ee 0x3ec03486210436)) (q (w 0x170418b818b033e 0x326a000c41f03c2 0x41201bc0370106 0x2d943b38a3900ea) (w 0x78417d82f316a6 0xc5c4088a3109b2 0x170440d88190fc6 0x62e1f085a48107))) (q (q (w 0x358437480010105 0x1f8c40d87670646 0xbec5b282d31032 0x2d5c1be82f316a6) (w 0x20445188ebb09ce 0x20e26c831703c2 0x1b7c33884070995 0x20c29b8ef90d1e)) (q (w 0x2d5c1b3841f0c2e 0x28c417d80dd01a6 0x20e0f083171022 0x4bc01e81810651) (w 0x1d1c20e85db08ea 0x188404f87750f7a 0xdc03a80690b6e 0xdf43b3857108be))))))))) (q (q (q (q (q (q (q (q (w 0x1904000403783c2 0x86c10c87750562 0x67c07d80690c42 0x20c36d8537006e) (w 0xc8c20f86171d76 0x1f8c40d87670f06 0x3a6c5b282d31032 0xd9c1798b5305f6)) (q (w 0xc5c5188b5706fa 0x204451c818b09b2 0x627385c103c2 0x227c1d6860f10f9) (w 0x28c41698001110e 0x3bac2738811062e 0x204418b8a311d36 0x34c212400183c2))) (q (q (w 0x78451c8a3105f6 0x440883170cf2 0xc5c34d867d0a02 0x99c05e40018b82) (w 0x7a412181ca806f 0x20e67780bc80eb 0xd7c60d8ac1001d 0x2c8c37883fe801f)) (q (w 0x36e44eb877b106a 0x396c6f7409f86fe 0x21c1bf86cb013e 0x384c350409f8366) (w 0x27e1db809f184e 0x2cc05087cd0971 0x65c20540a18256 0x380c378851909da)))) (q (q (q (w 0x12fc1fe8bef1c2a 0x275c4ca8087076e 0x21e002889b1b72 0x2474043800f1179) (w 0x39ec76b81b3013e 0x3cfc54a89c8810f 0x4c437c889b0d0a 0x21e04389530d32)) (q (w 0x3b5203dc36100f5 0x2f204fc9ff010e 0xa3431d40fb84d2 0x1e6c23582fc825f) (w 0xd4c04a41819d2e 0x62e1c58e311636 0x2f20cfcdc113fd 0xb0405e424386c6))) (q (q (w 0x9a61ab80bc84cf 0x2f2146c24f06c9 0x93c125426f84de 0xac630880bc8497) (w 0x922136c26d0179 0x93c1234249849e 0x176127805c848f 0x2f215ec2bd0179)) (q (w 0x182405e423d847a 0xbf612786128583 0x17a11fc23f0179 0x2b8c05e405f849e) (w 0xcae1278bc28647 0x2f21abc24f18b1 0x93c65d4361942a 0xd966ec80bc86c7))))) (q (q (q (q (w 0x2f21becb030179 0x3b2c05e438b8f66 0xe761ce80bc875b 0x2f21f0c24f07d5) (w 0x35405e43eb9bea 0x102e55280bc81ab 0x2f200cc24f0031 0x93c135435b86b6)) (q (w 0x107638080bc84d7 0x2f2212c24f09d5 0x215405e445f8f5e 0x16602c80bc88d7) (w 0xb42042c0850179 0x5ec05e42d1849e 0x32606480bc82f7 0x2f20acc1590179))) (q (q (w 0x93c02440bf817e 0x1ee03d80bc8093 0x49a05ec30f1619 0x135c352424f8cfe) (w 0x12fe26b88ec88eb 0x112c134823d04d9 0x1b1421986b30892 0x2522136c671094e)) (q (w 0x1bc434c801508ea 0x37cc25286c48893 0x167c75181d71576 0x152c49e899b050a) (w 0x135c18d86710de2 0x268c01888e50556 0x129c10988f688eb 0x19fc4f984bf08ea)))) (q (q (q (w 0x6c426b87930ec2 0x268c45089cf11ca 0x19c422488c30062 0x33c26b84a88893) (w 0xe044a444758a4e 0x90c66b8474894f 0xe761ce859088eb 0x22844ee89931d45)) (q (w 0x93a26cc0150192 0x1bc434c8161073a 0xd0471f44e78906 0x136634c84d889d7) (w 0x19fc35a8a1d024d 0x2e6c3bc8a430a03 0xad44a5890706fe 0x1a6455d84d912b2))) (q (q (w 0xda475144d98de2 0x1a6400a80c9077a 0x256459989068a0f 0x20b45188a270a0e) (w 0x34c28086f11042 0x13ac34c84d9098a 0x15d428286f108ea 0x136655d84d70952)) (q (w 0x2392280cebd1105 0x3a8c1878a070062 0x1bc434c856f002a 0x141457845079576) (w 0xac435a8e590702 0x1644487840b0bda 0x290c33f81271262 0xaac14280bd0f22)))))) (q (q (q (q (q (w 0xc44728ea30682 0x4c400a80c9140e 0x2aec37686990de2 0x19d426c8e3c8063) (w 0xae44ab8ab705da 0xc637885070062 0x12fa05ec1d7036d 0xb6415f883b003a)) (q (w 0x11d406384eb0fee 0x13442b78681094e 0x1bb434c813105e6 0x1bc44ab89590062) (w 0x11242738676836f 0x1a643788131094e 0x1a0434582d50dda 0x255c0db890719ee))) (q (q (w 0x39ca0dbc6f10572 0xa1634c81b7002a 0x11243e784e7181d 0x273c0668475018e) (w 0x545038c27050a 0x1bc40988031036e 0x24a2018c6ed0d32 0xe02018c0310106)) (q (w 0x1a6400a8c270eaa 0xc5406e8bfa836f 0xc45588360850b 0x11240c181268893) (w 0x6dc66c80310d32 0x1a045f540318062 0xc6224803088eb 0x2faa224c6ad0109)))) (q (q (q (w 0x1adc3718e7b10a2 0x11dc4ed40318062 0x17d42c8894e88ef 0x5472f44a78bda) (w 0x146c4cc44bf8d32 0x1cfc3f184810162 0x1e4c3cb89db0856 0x27fc0d084031326)) (q (w 0x1b8413e8921113e 0x309c2478031097e 0x264a201c699002a 0x248444f89db0342) (w 0x100e0188403099e 0x290426d827d1509 0x100a25fc031019a 0x2484471889f062a))) (q (q (w 0x1a6400a8c27097e 0x309c25f889f0df2 0x24a2201c699002a 0x54613844701aa) (w 0x9f425444478d32 0x26641fd84fa89b3 0x114c2a189ff0a7e 0x684247850504fa)) (q (w 0x248418880030062 0x309c25f889f0df2 0x23041d68699002a 0xfee2238403067e) (w 0x2e6c3bf8b5f18d5 0x33c1fd842b01ba 0xc441b481a10006 0xcfc490889f1182))))) (q (q (q (q (w 0xc425f84470806 0x1a6400a8c27091e 0x24344c9898c87f7 0x90c1774403875e) (w 0x2e044eb442b914e 0x100c21583691326 0xebc01881a10682 0x24a435680d48807)) (q (w 0xb6c25683e90806 0x1014437802b018e 0xc0b086c5099e 0x5461383fb075e) (w 0x166417640d58d32 0x100c0668ec88807 0xd044c940d581aa 0xb6413484488807))) (q (q (w 0xecc33f852c8857 0x5bc1bc88bd07d2 0x10ac4948403116a 0x21f40d083af0006) (w 0xb641d688a7147a 0xc41fd869901aa 0x19fc29689ec81ab 0x5bc1bc83e90766)) (q (w 0xe1d786990006 0x14641a68377023d 0x2c745a18a58823f 0x3a2a0b7c5950816) (w 0x37941d78003023e 0xb6451e800382de 0x1a6400a8c270062 0xa08fc0d507f6)))) (q (q (q (w 0x35434c8015184e 0xe51e83fb0062 0x136c06ac02b1011 0xc33a82db0d8a) (w 0x9fc4f64003823e 0x58433b411f9322 0xb5c356842b02df 0x5461380031252)) (q (w 0x19fc08f40038d32 0xc13e838c823f 0x1b1c55a40038062 0x7dc49583050f8e) (w 0x28f455d80c701aa 0xb5434c8015184e 0x76636181d8860b 0x21f2001c3050005))) (q (q (w 0x1402045c8af0116 0x227a182c3b715c2 0x24821bcc92108ee 0x28c416989190cfe) (w 0x2f2474542d38f1e 0x14a4169808b0812 0x1aac52c42d3860a 0xfee00580d48767)) (q (w 0xb4e34c82d31251 0x19c4134805902c1 0x14a438f83788813 0xb4e34c830505a6) (w 0x8143bb827f1219 0xb4c28c844f06ee 0xc41bc808b0e3e 0xc142948929076e))))))) (q (q (q (q (q (q (w 0x350a169c0030d32 0x12046e384cf080e 0x1ab420486768857 0xc21582d2888f) (w 0x111c018838d04fa 0x1a6400a8c270766 0x146433f8f4885a7 0xc6c220442b8062)) (q (w 0x238c4cc819b0556 0x1106460889f13fe 0x47e018842b023d 0x233c451874d11b5) (w 0x1104161811f059e 0x2942568245073a 0x1b1c18380d3162e 0x9f437080030cee))) (q (q (w 0xb4c2b38031071a 0x1a6400a8c270766 0x2aec24b8b168007 0xb4c7bd82d30006) (w 0x21f410282c28007 0xedc00186f9113e 0x28f4018869906ca 0x290426d84d88007)) (q (w 0xb6c06a8031019a 0x309c001867505b2 0x248a001c699002a 0x27744948a770806) (w 0x19d424184810812 0x228418d8a070192 0x543df88e51a1a 0x37b2052c0030d32)))) (q (q (q (w 0x1e4c39f899b1446 0xc41db84d118c2 0x239468688a10636 0xc50383410f7e) (w 0x9b208fc699002a 0x2fc3e780590d5e 0x47c4948e8906b6 0x5453b89230062)) (q (w 0x321a05fc0030d32 0x13d433b411f802a 0x29408f80bf0d8a 0x1a6400a8c270006) (w 0xe2c1b381dc814b 0x93a042c6b1010a 0x1464042892906ee 0x2fc05283ad1186))) (q (q (w 0xc450383b7023e 0x239468688a10636 0x5453b89230f7e 0x93a042c0030d32) (w 0x324201892910ba 0x266c71784050636 0x1efc4728a771246 0x133c4ee8d0d1142)) (q (w 0xc50383b7010a 0x27ca042c699002a 0x2394187867f06ee 0x146434c80150f7e) (w 0x31c39b40a58062 0x4c413f899a817f 0x228433f89f3089e 0x1464052892303de))))) (q (q (q (q (w 0x9a412189291186 0x239450380850676 0xedc00a80030f7e 0x1a82001c0310d32) (w 0x158c15a8959087e 0xb641b0815b0c82 0x2df2042c0030062 0x133c4a182070fb6)) (q (w 0x241c658894b0902 0x10fc05f8abb0ade 0x14640ad892912b2 0x37dc15a819712ae) (w 0x22ac06783ea814b 0x2140018031014a 0x14f43fa40a59252 0x133c28c837f1b32))) (q (q (w 0x1b143e7880f1c42 0x1c1433a8ec9032e 0x3dc45448d0d05e2 0x2941ae815906c2) (w 0x123c0188929010a 0x29bc669892c810b 0x20c04240a5832e 0xb6465587f6810b)) (q (w 0x21606380850006 0x2fe5be8cd316dd 0x216178808505d1 0x1d346458a1d129d) (w 0x56c15a88ab1286 0xcec1ae824312ae 0xe0188003010a 0x2faa018cacd08c5)))) (q (q (q (w 0x32634180858006 0x2642001c0031309 0xc7ac411f8e1e 0x2712001c0850192) (w 0xd7417840859cf6 0x56c377819e8193 0x540f789228263 0x8fc2f541598d32)) (q (w 0x7be00683fa83bb 0xf6a102c09f11bd 0xb843b5423f8566 0x3d3444b42458012) (w 0x3a743ae424f93a6 0x9f66bd89da84db 0x246434188d91225 0xace350866d0d16))) (q (q (w 0xacc377815902b5 0x1ce2159cd830c82 0x281a0d5c3d70356 0x309c52042c38cfe) (w 0x273a167c699002a 0x49c00a82cf0d06 0x360c34c864102b6 0x215c6d187c8824f)) (q (w 0x170c0f0853d07fa 0x1ce4166811c859f 0x6ae09383530356 0x27c41bf86810d95) (w 0x1a0c36542d393e6 0xb4c33f8a0706fe 0x190409381ab1252 0x22da093c2b31b06)))))) (q (q (q (q (q (w 0x49c377815b002a 0x49e6c186990c82 0x2cd206fc0df05f1 0x8fc333878d0232) (w 0x6ca08cc2c907da 0x1bbc30086410d02 0x9f416789988357 0x4640d588e31242)) (q (w 0x1a8426e8c270cc2 0x1bbc3248c390d4e 0x23c208cc1271b06 0x190408c815b002a) (w 0x248a08ccd830d32 0x1e4c299873f157e 0xc6c01e80eb053a 0x1a6400a87bf11ca))) (q (q (w 0x27744cd834b0342 0x1bb450383811b72 0x544508c270d42 0xc6c181190d32) (w 0x1f3418a8384824f 0x14f421a84b711c6 0x22a449089db01ba 0x1bbc08c889f1872)) (q (w 0x49c0ad8e1d0c92 0x1bbc22141ab8c82 0x1a0c320812702b6 0x49c0ad84d70366) (w 0x1bbc35381ab0c82 0x6ae320812702b6 0x19040938c3902b5 0x56c6138b4c847f)))) (q (q (q (w 0x51a13ec641024e 0x6aa08ec11d0372 0xffc48841478d02 0x49c0ad86ef028e) (w 0x19bc48442b38c82 0x1bbc35384e10d42 0x464320812702b6 0x299c08c824f0566)) (q (w 0x1904093815b1152 0x49c454815a849f 0x185c6f842cf8c82 0x374164841909da) (w 0x22d445388a307fa 0x29bc38984ec85a7 0x231c46b83fd01ba 0x185c29e849085f3))) (q (q (w 0x60c164841913a6 0xb4c0cb851905f2 0x1384350866f097a 0x46412786a7059e) (w 0x1904093815b0dde 0x9f40d582b314ce 0x49c0ad8649047e 0x5ec1ea423f8c82)) (q (w 0x19fc11f424f87ba 0x209435041ab8356 0x2c8c71483671252 0x49c0ad86ef1a6a) (w 0xacc533853d0c82 0x9f408c81ab1126 0x8fc61c8882847f 0x1904093815b0c92))))) (q (q (q (q (w 0x6ca08cc1190356 0x4643778ab5028e 0x466320812702b6 0x248a093c37911c5) (w 0x2cc08141479cc2 0x18c00141ab81ae 0x2a5473e41b3862a 0x230c61386f910fa)) (q (w 0x8fe34c88ab002a 0x21a401687d50b21 0x3abc020802d8d0e 0x8fc65581191b72) (w 0x9f634088b28083 0x135c4c240418082 0x2302159c6f10d4e 0x1ccc11f82b30082))) (q (q (w 0x1c2a580a88083 0x133c24087d114d6 0x2fbc04540a98d12 0x1bc402088a3111e) (w 0x8fe37886a68117 0x1a6400a88ab09ba 0xb4e54a827c859f 0x1a2416942f98d0a)) (q (w 0x230c546853d116a 0x10445182a105f2 0x46445e80030bf6 0x1a0467a88b285a7) (w 0x14dc29e88b5080e 0x10445182a1151a 0x46445e80030bf6 0x1cb45e388ae85f3)))) (q (q (q (w 0x1b9445580eb0f2a 0xb4c43e82f91186 0x16f400185fb0542 0x46445e80411146) (w 0x230c00a88aa85a7 0x1a6416986e30de2 0x22ac167808a85a7 0x291c16988c3036e)) (q (w 0xbe428e408b85a6 0x24c2045c2d30116 0x6de08c86e3121e 0xb3e08c8eaf1261) (w 0x1cb4457849b178d 0xb3c13e42d39052 0x9f633f88b90116 0xa8428882d30d69))) (q (q (w 0x22f42fd80411146 0xd2c47681b70232 0x21a413e86e51156 0xc33f88b90116) (w 0x5140ec8898836f 0x6dc4598aab1d5e 0x22c476886904fa 0x2304020867f1172)) (q (w 0x1045a288be8083 0x31c0158ec88083 0x516497808b819a 0x476379811d0359) (w 0x6de44f8b9b13b5 0x266a0ecc6f1111d 0x1d64414872d186e 0x46450082a10bf6)))))))) (q (q (q (q (q (q (q (w 0x281c00187bf11ca 0xb4e378887a84fb 0x9f411dc23b0081 0x10213ecc2705a6) (w 0x2b0406142d3975a 0x30e020835f05a6 0xb4e2fd834f1915 0x281c2fd834f00b5)) (q (w 0x281408c8a010006 0x63411c405b8186 0x1da42db80b30a16 0x176c3ce86fd111a) (w 0x25d41f882790386 0x163410a838f04ba 0x17dc58581d3087a 0xd2473d81d10b8e))) (q (q (w 0x1e443f487710ea2 0x1e5439687930ec2 0x30e150831b0872 0x3ac0c6ccf9178d) (w 0x266c2e88a070bf6 0x239408c8a010542 0x16c4ac80030f7e 0x51c498405b940a)) (q (w 0x27742028abb028f 0x1efc067852707b2 0x10140a341c38232 0x19320a3c11913ba) (w 0x1d84396821b017a 0x29b42fd87930f2a 0xa84613886b1312 0x17441a484d70636)))) (q (q (q (w 0x2a449440bd807a 0x3e44918147170a 0xf408c8a010ba2 0x2a620388e51336) (w 0x2f40548f4b14d9 0x309c4cd85d1007a 0xc6c08c8a010542 0xc1a487bf11ca)) (q (w 0xe0415181c30082 0x16c16189f30546 0x197443d405b940a 0x144c30340a9984e) (w 0x3b7c77e83490336 0x273c05489671252 0x309c54a899b02aa 0xc08c8a010542))) (q (q (w 0x1efc4728159061e 0x16c450827d0572 0x16c39840a9940a 0x22a02dca050152) (w 0x2f617780a99582 0x33c46681950081 0x6541e041478162 0x16e775805a82b3)) (q (w 0xa020e1c3e904c5 0x17ec61b41d388da 0x149c02042158542 0x9762fc8e808473) (w 0x146425780cb0081 0x112c02e42798a0a 0x25740c2815f00f6 0x35f46e381b501ee))))) (q (q (q (q (w 0x294c02080cb035e 0x14282851904f2 0x35945ba898c80bb 0x20a453d872d0836) (w 0x10a408c809f1042 0x3de26f86b480f7 0x17ec001407b80f6 0x27c02e807b02bf)) (q (w 0x194202ec11900b6 0x20a451c872d02c6 0x1ee2de861f1042 0x201409287ab1099) (w 0x2cc406581af131a 0x9e42b2804107d2 0x58c32541258a32 0x20844148a390e5a))) (q (q (w 0x217c0af812501ee 0x49647685bd0c3e 0x1cb40af8d651319 0x23b40928c33106e) (w 0x1a6400a8e0f11ae 0x283c1678990824b 0x20ac53d87e30836 0x3de07b805b1042)) (q (w 0x32e0658a7f0951 0x141406585190081 0x32c0af80f68197 0x3e08c800e81ef) (w 0x1e2c096804f0711 0x119c388833509de 0x20d45da856b005e 0x296c393872b0fb6)))) (q (q (q (w 0x14f43e287c90f86 0x34a4312862707fa 0x334022404f8b86 0xff402784ed01a6) (w 0x23b40078041132a 0x8144bb886d0f72 0x5407c812501ee 0x174065805b0d32)) (q (w 0x19fc6dc81190ac6 0x146458f852a801f 0x244c30f80411912 0x375400288ed06be) (w 0x1d6402040458006 0x3754546835f00f6 0x11446a82a111da 0x4642b180030bf6))) (q (q (w 0x540078dff10b6 0x158c76b805b0d32 0xae411f86a70232 0x3e02d8699002a) (w 0x1ac2e288231515 0x20f43438155138a 0x2724752846d0a7a 0x135475384dd1316)) (q (w 0x1a6408c800f09b6 0x20f44ed400f80b6 0x1a24027c999008b 0x8fc4ff8a9511da) (w 0x3c5f584db056a 0x1a6400a811901f2 0x2dd44ed400f80b6 0x27fc0aa8999107a)))))) (q (q (q (q (q (w 0x27c411f805b0232 0x1a6402d801512ae 0x13a02ec00f0d02 0x67c7ac81550d02) (w 0x16c02e84d509ba 0x176007848f0232 0x3e02e8683001d 0x31e434c8abb1e55)) (q (w 0x3a02ec3b7046a 0x303c1f1406b8236 0x32e645887e80f7 0x322c557800f10fd) (w 0x235419d81d9099e 0x17ec1af804116da 0xc08c820511c6 0x1d5207bcee511c2))) (q (q (w 0x309c6ba86e50196 0x32e08c820500b6 0x3746448a5d0971 0x1a1c46383fd0c3e) (w 0x135c378875515a6 0x1adc007887f1916 0xcec07b88d70196 0xd7c0208b6d11aa)) (q (w 0x238c2fd83531252 0x23840018119040a 0x2382065c8cf1dca 0x2db446a8ee51b72) (w 0x10c40c3817281ef 0xd8c1f081110032 0x12241d280a7038e 0xa343568ae90742)))) (q (q (q (w 0x2354294830518b6 0x309c02d800316da 0x238406588c9002a 0x235454a80f71dca) (w 0x232400a8c2716da 0x6677288e10196 0x2e8a053c3fd0c85 0x16a065c0191512)) (q (w 0x32c71a40f79956 0x44652780408197 0x81208dc0cf0081 0x4b647081258232) (w 0x254a0aac01512a9 0xd5c4a9415f842a 0x57c4ab4163853a 0x8bc0a6415f9286))) (q (q (w 0x3d20a6c3251bba 0x42e0bc810b07b2 0x5ce0f886951571 0x3a820bcc6ab103d) (w 0x46432086f302aa 0x6be2928b4682ab 0x6d62a6827b0a05 0xda0e3c4a50b29)) (q (w 0x8be19182bd049a 0x5208ec3530239 0x10211fc05b1dc6 0xb7456a424d8a46) (w 0x6960d289fe84f3 0x9ee77181191405 0x80c2e182651329 0x9ec1a889fe84cb))))) (q (q (q (q (w 0x3aa408c80ba84f7 0xc5451e889c8177 0x20ec644427d923e 0x24a41a2827d057e) (w 0x7ec0e486770d62 0x120c08c8203123e 0x1cdc06382ec83f7 0x7ec30a82791236)) (q (w 0x120c105805b0b2a 0x185c2d781190c0a 0x32ca0fdc5a90c66 0x7d44a242a39dc6) (w 0x195c36285830b56 0x1ad20fac32f099a 0x10428c81970e86 0xa6405880cf01a6))) (q (q (w 0x7d448480cf8952 0xd14025889d007a 0x105c35884f51252 0x7ec20282a30cee) (w 0x8fc320875b04f6 0x82c2f68935132e 0x2ec08c86050906 0x298c76b41fb9dc6)) (q (w 0x6e409142c38a7a 0x4e4198816b05f3 0x1241a9805f0506 0x126105860b1d12) (w 0x41c1af81430081 0x1dfc0588b5f05de 0x24a474d8285009a 0x227401e80dd0092)))) (q (q (q (w 0x80c16183e7008e 0x1814105899700b6 0x12608c827d123e 0x22140b6891f004a) (w 0x9ec0fd866f0cd6 0x24d411f86410eb6 0x9677180bb0232 0x12c44e803d019d)) (q (w 0x1a4c3e3841709ea 0x122025c483132e 0x16b4335888503ae 0x46420289d90b52) (w 0x12c3588c928093 0xa8c48480490f8e 0x181401281550caa 0x1d6c13d85ed0416))) (q (q (w 0x46449a823f0c82 0x2ec2c88ee30176 0xb3c24c40259dc6 0x3b8c05d802504ca) (w 0x12e3ec8952804b 0x1f9c51887170301 0x2dc05983870fb6 0x3740528caf1ac6)) (q (w 0x13628c853d062a 0x6b2052c60f0081 0x2de379842f08b2 0x2612067ccb30b45) (w 0x9677180bb004a 0x3c3205dcbfd0755 0x10e209cc22705b2 0xda0c0c29d043a))))))) (q (q (q (w 0x27c201bc35d057a 0x19cc5d541ad8cf2 0x89e2a9805a83f7 0x16a11fc2410c51) (w 0x84435c42418dce 0x1c7411980168423 0x35e462281a30e22 0x249a00bc3c30322)) (q (w 0xd640204191834e 0x1c442f880168347 0xdac21c81a906da 0x15a200bc2a50776) (w 0x22646cf41a7884e 0x24143558da7181e 0x18c443784050902 0x126449a85350d1a))) (q (w 0xce2012c0250406 0x65c0a841a9848e 0x11e471541518172 0x1a4c2a681f4848f) (w 0x5e40be86570092 0x128c25285910c0a 0x280c65983f91b2a 0x1260aa824711c2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544992183720534057),(1,2039852),(2,106115154387097),(3,609131789255712101706524459154),(5,128657491853459),(6,128657491853475),(7,17047691417),(10,8523808833),(11,239479832676119236778910152841354653233377930262159366),(12,12684951592),(13,1117009816449097848),(14,1720444884228038718),(15,8377165059957996306724760406777929),(16,1477237857751474183),(17,212945636025510547506212257796),(18,9150616501980647727145),(19,277327586008310771481005129734),(20,9445732883617782431840),(21,89070240276505),(22,1121522214585770086),(23,14094897809208430526495),(24,105565733945408),(25,84626873593025476553809925),(27,869288197913411628),(31,103366307266588),(32,1277980),(33,10201727113),(34,64682217380885866186809417),(35,11275534473),(36,337600155299617216287362349735067356282976),(37,1080969470732140585),(38,2576175533993244645301423370903577),(39,7895778488877669212257),(41,279807093712908632553433726984),(42,118210252169363),(43,136352059293717),(44,75565907353110007013204012),(45,2080894),(46,756671262214266920),(47,112160656171053),(48,9187343339895665401881),(49,172884213875438199559982275503681867816966),(50,106115154387046),(51,968378385771544700),(52,1823983139865886726),(53,16711360608),(56,9076856545638199115939),(57,4828252905077063259780390910734203928296194052),(58,1058443780712374435),(60,14430150809),(61,1126035160867315858),(62,11678236816),(64,68177842020457),(65,1531948),(66,15302557796),(67,136905305170032),(69,117108861214785),(72,111225344837137533896089645),(74,9445602264933595406487),(78,74356907868122320521814168),(79,16107511920),(80,26296719386516826498449427),(82,14295769116),(83,314470926117855854011760582704),(84,117110606045249),(85,636376444680285440687534661734),(86,10330460438842279403528),(90,170982179143736),(91,1085473625686335584),(93,58035486835507955630366878),(94,117110606282817),(95,2292152473388247449674723707002900),(96,869295344537821337),(97,18777394204012222819145922218060619782),(100,12953223212),(101,1376296),(103,1116986177217511544),(106,89070643593281),(108,137455464013971),(111,11437373174605389684767),(112,10256777044239291965458),(113,136353737285752),(115,1148536115030319257),(116,9076667379610173989008),(117,96718677692073662367473689),(119,1253523),(120,963857191877664914),(121,1126017018992451753),(122,963870386419859607),(123,16711688318),(125,1062952877965000748),(126,14093884491596093202491),(130,16107118704),(133,66498779211523657947078752),(134,824251651480608791),(136,117110606282780),(137,4464575984432985718806),(138,9482743452705223475296),(139,10805747849),(140,2040049),(141,14295408668),(142,132504104689760),(143,115158596542552780430868512),(144,135252682399910),(145,72844274606351017906864224),(146,16711024680),(147,7896026211049047818343),(150,92367030714408),(151,1080995317913477223),(152,1157562007659872320),(156,16644251768),(162,609131184718893704962228002881),(163,693310802797382142603957706777),(164,106115086336028),(166,427412266665269416948591183846843697201158),(167,703177749821822151431014260755),(168,703179262159805399418368368652),(171,11437526309087750840345),(172,36574175475913289288097817),(173,136902083477568),(174,7010587004609114628248),(175,111230030706445723722162217),(176,14295916706),(177,1080969466973888553),(178,13208413748961638686758),(179,1585320401322631191),(181,132504104607902),(182,1112506214002770006),(183,1126035161068486818),(184,1117009818193690652),(185,64684283659447291148910694),(189,8707723493685641617452),(190,633898146012286766470004523104),(191,1107989974220087459),(192,2292162378419719047775853224468509),(193,17181909221),(196,11342758040),(197,1153056757490606263),(198,97020466474680590499651632),(199,1477242807097499715),(200,12282306662),(204,1062181872851422762905601449992),(207,16107864176),(209,12685107228),(210,1067479020398936176),(211,132506520821965),(212,5071181814282179479670320838950957),(213,84628017358712040956567571),(214,15301812324),(215,8449581680390569566304),(216,96718677764131256136867865),(217,41374797544344336082350565050001072134),(218,5071147160726861759037939098255456),(219,93699646911212625970266167),(220,106113677795424),(222,5940563246247708852321),(224,13208337187766832242723),(225,99139185734528023141212233),(226,15237474508084322050083),(227,125908914184341),(233,2535581006340987691637493727600681),(234,247607956756579826726766428164),(236,136903627645024),(238,9224444023324233981996),(243,103916398542876),(246,92919941062758),(247,1053962173263577153),(248,100616656707686),(251,100616522457190),(252,100617059360870),(253,138001461469350),(254,783718705347706983),(255,619041354936859388411511070823),(256,819750800901554279),(258,16107044904),(259,1022603762377029074481913987127),(260,8191322759758202986592),(261,132507057823788),(262,9445818459157528182828),(264,5679540208276504250574770387812377),(265,129207985799212),(266,111225787599524400567001129),(270,794791661102189346211097845801),(271,1108016364579504230),(273,136351723749416),(274,9187442419644270665880),(275,122609975935072),(276,7932969247040450404496),(279,579414275993167908674080931884),(280,93696436957031684169343001),(282,864783497633407033),(283,963858841145106578),(284,121510329843740),(285,12953264156),(286,102815814148140),(287,60818671477848413245550694274194440217),(288,141303418437728),(289,12684861484),(290,74355948493302104469954663),(292,1053944579064422445),(293,1053944578863022125),(294,121510733455388),(295,9445795921366839853100),(297,12819243169),(298,38388006967746290587639849),(300,7464241205069784993407111455547437),(302,14020088508101597700156),(304,83571407069208),(305,99136086636484344456749124),(306,131948442607657),(307,132503030800428),(308,12685107244),(309,105565599014957),(310,1337626270846468134),(311,1062952877964754988),(313,89464975092333711976595481),(314,106115691372688),(315,14094726672420107149359),(316,1108005918950777015),(319,279803768724151304958199013401),(320,309519165813086324480763338793),(322,314463066292026729227826135048),(323,131957435752551),(324,118210252169369),(326,864795044787486765),(331,2089268948069116162956438884655129),(332,999917878962176150),(333,96718234826095758131191840),(344,130307497500716),(345,136904567169120),(346,136902083084312),(347,1107986124788359270),(348,136902083813440),(350,106114751733804),(351,1072109877234322727232214597687),(352,130307900350508),(354,132504104607788),(355,75566940523918666772398258),(357,6161604372273236992022),(360,1080961228623568941),(361,37783101264007119117721625),(370,111225344855152481691607057),(373,12617965716),(378,633863385705038484563487424537),(379,572023679639806007),(380,72844901867707118069547104),(382,1080994218401955885),(384,38387564200847579160322110),(385,104465886920854),(388,38387564223371075929112638),(389,1117009817858490488),(405,131403116462125),(414,1116981778029936668),(426,180759195041038193900940091401),(430,12953559084),(432,12953468972),(439,111225344837136434384445481),(444,7896026202251075575849),(446,125908377247788),(449,1720444883153936415),(453,9224227824150619906092),(457,532372554610990411323010080871),(458,8892199942721503608928),(462,125908712448044),(463,96718529973994889230393369),(465,309519165554831899202223972377),(471,100059920670745),(472,314469414923683321436445302829),(474,279805884750127968634798530607),(485,136353737572472),(489,132506520682540),(492,990910129816895584),(495,32040223973972566092587012),(497,13221773458),(498,128657491853511),(499,14295441504),(503,2576128492272046993798200480104454),(505,1022603460071413378718280122423),(507,14228750533),(512,314470925933212749247818432560),(513,309511306356264159659604312089),(514,1753287),(515,1630311),(517,15772459052),(518,105563317854232),(519,12987070831176628543513),(523,135254897287346),(524,9445818464103182966881),(526,1058443780108345388),(527,544996034964021289),(528,16644866168),(529,111229919733256104396464201),(530,1080994218402095149),(534,120409073926299),(537,8634067138275356352716),(541,13208377722364784074822),(550,279804977834438355375660277785),(551,16175112236),(552,15369609357),(554,15369257106),(555,36574175336290705454956569),(557,7647077542388201579287950596972552),(558,14020088508100255383581),(559,1031441426817392684),(560,1067479014090604588),(565,1153027620230996012),(568,9150431840105093070876),(569,871615573315140396604801155102),(570,1736829),(573,114912723607648),(574,132505178087520),(575,114912656490593),(579,12550570028),(581,137455464046739),(582,9445602264933595422816),(586,819723306264944699),(595,864759855516065856),(597,14295720089),(601,1580821749363736642),(602,11946631289),(609,999917878962077846),(612,3166831053069703132748883200831401373210902534),(614,119311441764448),(617,75264709069012260095574112),(619,136903762026592),(625,1117012018962038881),(626,1117012018827821153),(628,1585320401255923744),(633,9076793500193768792262),(636,163424709612943488351884935172),(638,14497259668),(639,1783450743219552262),(647,465527215438967893095715708206660276731929),(651,12987016787980898795549),(654,17181909118),(655,121510733455456),(658,121510330736736),(661,14020088508101261893661),(668,2150175607069896720337866078683142),(674,572004985592864793),(675,15302393920),(676,1153058408100192352),(679,140202699612256),(682,122609976205408),(683,140202699120736),(686,1004422578033639521),(687,1144036915529629793),(688,74961518342873924005691489),(694,111225344855152481691631633),(697,9076798001594171441248),(699,122610378874976),(700,122610110439520),(701,122609573568608),(703,9445732885817342951520),(704,8191345279406278180960),(705,9445732885817342558304),(706,9445732885816805687392),(707,1157561459783762017),(715,1072085393682250673463239057428),(717,1335444),(719,732891635790277062173288349721),(723,13208377720163478659113),(724,135255903748198),(727,135253219131494),(728,1121527162387873894),(729,1108016363505762406),(748,1860017436120891414),(750,15495773987504701005869),(755,9187437920993384833088),(767,1080989263283986477),(770,9150670558377631498360),(771,2292152473388247490217567324602400),(781,1121521665836261524),(782,153826074712310752356334116195437035700228),(784,1765436344710070278),(785,1720444884227678255),(790,27038940069582819443830034803662372305639823179780),(792,140203907735654),(793,132507191599206),(795,140203773485158),(796,140203772993638),(797,1080995317913337959),(798,1144046262788374702),(799,1144045712696524903),(801,38387564223371075929030704),(807,136347495350312),(813,141303419281617),(835,16712130662),(838,17114783846),(841,16577650790),(842,16577388646),(846,7932969247040450445456),(861,1720444884026663003),(863,11585127268431583174698),(864,18777536198214840466400313523868827673),(866,990910679573217442),(877,1153061708313116862),(878,106114751733918),(881,141304358969440),(885,141304358510688),(888,141303955857504),(889,141303418986592),(890,1157564758855909473),(891,1157564758855516257),(893,1153054008711536823),(895,14499438098204019703812),(897,14647012050793696116740),(899,126033025614159698469126149),(901,11678236689),(902,4058752127208035762198),(904,262470491963644309505084358662),(906,3481897),(907,3547417),(908,15237402452140289875993),(909,11946590269),(912,14610105065593773359110),(913,8377167544908080697608316163391543),(916,51513588684945884393682256584855855129),(917,3481959),(918,3481969),(919,3514697),(922,3252503),(927,3449113),(930,125908645748885),(932,125357211492416),(933,2292179711696774761222180664901661),(936,3416349),(937,3547421),(938,1153058410315030624),(939,3514711),(940,14020088508101597437981),(944,3449129),(947,3547433),(952,3416365),(953,3547437),(955,72543445203088799530090599),(957,3449143),(960,3547447),(961,3383611),(962,3416379),(963,3547451),(966,106114550341785),(972,14295728252),(977,309514329224201992799525191688),(978,262470491963644302907209203716),(981,3449161),(986,38387564200828335559090201),(987,96716463925155532466659369),(989,732891635790277066021579030553),(992,3416405),(993,3383639),(995,1126018118638256230),(997,92369849565224),(1001,1053962173263904832),(1003,125355198398564),(1009,3514721),(1019,105563989098560),(1021,9150553438945709146232),(1022,12986944727638283067409),(1027,136350314676344),(1031,10872832124),(1033,3449209),(1034,1126035160867201187),(1038,100067035111527),(1056,1693419985244069913),(1057,1108016357062533159),(1058,163421989087109479419942584324),(1060,102265454215226),(1064,1153058408099725408),(1067,1540287703718486089),(1068,124830667245307959116759095),(1070,5050887033439343558613345137655910),(1072,12987070831176427577376),(1073,12953542804),(1074,96717644530288698027515933),(1076,17181909094),(1081,92367097765991),(1083,111225787599528249327460393),(1092,12986944723789992402969),(1098,9445732885817342435424),(1100,137453047832678),(1117,130854165962854),(1125,117108324352147),(1134,9187370361500409806950),(1142,16711876710),(1154,132506520862933),(1156,125908645748914),(1163,31132533358964879061712921),(1165,108863933407334),(1172,1523770),(1173,963870936511217766),(1174,693275741660924309344107044884),(1179,402911604487605293018183310578057482543127),(1184,1121505170209136742),(1186,106114550341728),(1187,855784546461098086),(1190,9445602263833278324873),(1199,792315780876008606474164346905),(1200,96716463925153882460889113),(1204,1080995318114664551),(1206,240186664340777328799203647519),(1216,1860043277261791305),(1218,1876180),(1225,215421214094099937569714470937),(1237,99135754595085519187116040),(1247,4464621008333759127584),(1289,13208364209916567019561),(1295,16644022344),(1299,3547457),(1303,36573843258876829008003104),(1304,3383607),(1308,3383655),(1311,14295687321),(1313,3416445),(1320,10330901836137660358678),(1322,9076798002144061595846),(1331,2039880),(1334,96718234826097956214775833),(1335,12987079838376689066016),(1338,136901949841558),(1339,1540279),(1341,3383679),(1344,15302287460),(1348,14295728275),(1349,38387564232380474274332752),(1350,38387564223370525569056809),(1353,4612172460518827106333),(1354,136905708183705),(1358,1745043),(1365,125908645748947),(1370,140754200223957),(1372,74356833937019841417511058),(1373,1499284),(1376,1540259),(1377,1720444882952609847),(1382,12617801876),(1384,1736776),(1385,140754200232119),(1394,12617719955),(1400,990912329042010260),(1401,102258675392541),(1406,855784545857069206),(1412,983112),(1413,111225344823623436009480237),(1417,3763523139640452431888),(1419,16711876791),(1422,1053968221517553861),(1424,16643981397),(1425,1720444883154165822),(1430,732891937394538162075562434568),(1437,945879886450996593096080687159),(1444,1581243),(1448,116012168552597),(1451,11437445230550160171049),(1452,99136086609449551411879961),(1455,3514649),(1456,3088665),(1457,36573843218329037118291988),(1458,11437247068867953811497),(1461,9445818463005819019433),(1464,693275741144415467583658205204),(1465,968378385771675801),(1466,16711868569),(1473,212),(1477,2109531549120834369277268628602888),(1478,299612925157333124148669841437),(1481,108203546837467422882717769),(1482,299615645498681674095508324377),(1485,11437373172956122243097),(1499,160950341060645181805954252808),(1507,111225344855152483302449200),(1508,96717644530287048760156189),(1511,299612925157333121948908331037),(1517,2576128491667288936085706539925510),(1518,968378385771675807),(1519,8377244298097395597152884011884645),(1525,1736788),(1527,17181909175),(1528,3023145),(1531,170979897163798),(1536,1117021365079736440),(1538,963857191877664917),(1543,137455463973027),(1545,1466492),(1550,12617482268),(1555,16712130686),(1557,46527969795707083714542525142395985928),(1559,96718751334931471333040153),(1562,1736828),(1571,96716463916148333211803673),(1574,314473343821745466103629717545),(1575,1261038684137005063),(1577,96718751334931471333171241),(1584,96717644530288698296041497),(1585,128657491853436),(1586,11437247068867953680409),(1587,1736825),(1592,68177841954857),(1594,136353669947512),(1595,84627500849877976820645905),(1597,196819561537543),(1601,11806208974137992618001),(1604,1720444884026351671),(1605,309519165960682791220285775897),(1609,102262970490925),(1610,1126004373065261226),(1611,96717644530287598515912729),(1615,1878069771338743868),(1624,38386973832960382882734105),(1625,16644464760),(1631,89070442086428),(1636,1499157),(1640,812160000843639427809382047752),(1645,16643981413),(1647,36573474423075646063558681),(1661,18777536198219978401174215792364224537),(1662,1458237),(1670,14295728281),(1672,31133049917339089525587993),(1674,1026939476592181396),(1676,16926990787603447708549128),(1679,2941271),(1682,9445602263832808652945),(1690,1724935288440676425),(1696,819742003801809045),(1697,609131789255712101706524459157),(1698,12987016787982039982112),(1701,96718677547956825762431021),(1704,13208440776058034790470),(1705,125358553669732),(1707,99136086636478846428848136),(1714,111225861386506744732852297),(1722,1148554808472903833),(1732,982944339723124794798035222532),(1738,16644210808),(1740,4685909895569302077472),(1742,15827770333838069653529),(1746,31435871654545605177688086),(1749,172879561212315112242957625037848582643718),(1754,215420307252143246413494665236),(1756,16711868629),(1758,11745296521),(1763,1121517267924459668),(1764,14026997897),(1767,14228693133),(1768,132504104542374),(1771,12987079838376621506589),(1776,138002401026172),(1782,84628386370172851560062996),(1783,11437553315291882373142),(1788,105565130121280),(1789,38386973832960382815485977),(1798,14093884491596093153335),(1799,9482747967849185853504),(1802,1157562001754292288),(1812,14093884482798926389303),(1815,3800421132487614603289),(1816,1107991623756079270),(1821,227054990180374),(1824,1860043276791914518),(1825,1117008714118381652),(1830,100616656674968),(1837,11342643239),(1841,16175161573),(1843,9261296970277639069883),(1845,309519165554746328059786534937),(1852,1867988),(1853,85),(1863,16644014165),(1865,12617998484),(1869,11437553315291949621286),(1870,1860043827621445670),(1872,9482743415871583944800),(1879,16711852231),(1894,1212477),(1897,12885598272),(1899,1581114),(1902,16644022339),(1904,136349643415576),(1911,529884280681270071676941967384),(1915,15301836921),(1917,1867897),(1921,136354743689336),(1923,131955623403632),(1924,103912170799148),(1927,97867676278827),(1932,136352059523192),(1934,1116976274834137129),(1935,1116976278793625657),(1939,16644571200),(1948,1116985073611890761),(1950,855784546259722390),(1952,100617126486179),(1971,1116961435118215229),(1977,136903627563161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb540908095060d 0x5563e38404812b 0x5e64bd811912ed 0x7d644e81191135) (w 0x91e15882c103dd 0x1a5c07685550989 0x9ee2a7805a81db 0x21b213ec437004d)) (q (w 0x2652141c8710232 0x2662151c9970232 0x1944326846d0bf6 0x18418c89548583) (w 0x4640434061920e 0xb0e6ba800e810f 0x4e202ec31d00b9 0xebc03042cf8006))) (q (q (w 0xc1616a894680c3 0x3ca007c0e7001d 0x46430240e78ce2 0x836133820c81e7) (w 0x1620bdc25302f5 0x5417a405985c6 0xb8e04f877684a7 0x27217ac3150f75)) (q (w 0x171c1b7409d8cde 0x5462898150863b 0x264a10ec2a10439 0x35c05043238622) (w 0xc4618884028143 0x24da14bc31b052d 0xc54031432f8b86 0x83e107821080c7)))) (q (q (q (w 0x532039c31500e5 0x1ab402d414d8686 0xcc6348805a8423 0x16a19ac68f00b5) (w 0x1aac02d43398d52 0xd0e346805a8683 0x16a1a2c6e500b5 0xe8402d43518dd2)) (q (w 0xd66369805a86af 0x16a1adc6cf00b5 0x18bc02d43638c62 0xdae31a805a86cb) (w 0x16a1b6c6cd00b5 0xe5c02d436f8da2 0xe061c8805a86ef 0x16a1c2c63900b5))) (q (q (w 0x156402d43878ab6 0xe361d4805a8713 0x16a1c7c3a700b5 0xe6c02d43918732) (w 0xe6631b805a872f 0x16a1cdc6e300b5 0x155c02d43a18dd6 0xe9e36d805a874b)) (q (w 0x16a1d4c6d700b5 0x1b5402d43ab8db2 0xeb635b863c80b7 0x157a1d9c6b70c7d) (w 0x1adc37b43bb8d6e 0xf5635b86f48783 0x10209ac1350081 0x54c02041338266))))) (q (q (q (q (w 0x4de09b804082a7 0x102062c0c50081 0x90c020435f86be 0x4fe0a0813e8083) (w 0x17a09ec1410279 0x504068405f8282 0x6ee0a081ba81a3 0xa320dec1410379)) (q (w 0x10ec28741418282 0x90e1fe87c31472 0xa36613822709a5 0x4be02d812f0755) (w 0x16c2d982270809 0x61c1dd43d78732 0x2ac0b943e1898e 0x2ae08c82d503e2))) (q (q (w 0x38bc6888e5b1191 0x136c443890700c2 0x2fac267894b1286 0x179c4ab41739da6) (w 0x5ce0b98ed317d6 0x7c64ab84a702b5 0x163c25685df0849 0x37e417643eb8232)) (q (w 0x31620780c507db 0x16bc3fb80c707d9 0x46402588c91282 0x3b4c5f584cf080a) (w 0x312025c1730d0e 0x192c3fb880b0fc6 0x136c443894103e2 0x135c4a1846d12ae)))) (q (q (q (w 0x16a430b804b02b6 0x10140b986870b5e 0x12e7698beb099e 0x1f4c2c783eb0561) (w 0x17941d68341163a 0x121446e82e10cee 0x16bc14581190012 0x2fac26784050b52)) (q (w 0x3160b986871da6 0x19dc65883410fa5 0x2aac49283f50bbe 0x18442e85950b22) (w 0x252c48d81c9120e 0x16a426b84db110e 0x10140b986870b5e 0x5ce7698beb099e))) (q (q (w 0x5cc3fb87450189 0x1d247698beb0096 0x316476804b92ae 0x6cc4a584810519) (w 0x2fac49f884b1c5e 0x255c0ad82b51da6 0x57a0b9c4071286 0x7840b9821b17e2)) (q (w 0x12c58b890700c2 0x16f4001811902c6 0x3144a1803d02b6 0x75c68840c5856a) (w 0x12c47681891286 0x252c15a8061120e 0x3b4c5f582b91b72 0x12c58b80c51192)))))) (q (q (q (q (q (w 0x16409b83368097 0x2bc202cc1e7047a 0x9ec09740c5849a 0x56e28f8af0826f) (w 0x120426682270531 0x236046847e82bf 0xee01d829f0331 0x280a0b9c3e50b51)) (q (w 0xce40b941999926 0x7d20b9c3430682 0x6ce49489d91bf6 0x2c820e3c1c71309) (w 0x21fa0e4c67d0232 0x2da0f3c3170632 0x7c619088c70032 0xa3619883770755))) (q (q (w 0x79e0f381f10469 0x16a0f8c0f31e05 0x7bc3e942998662 0xae678f8956856b) (w 0x199c115847d0085 0x90612082988087 0x227214cc6790571 0x18444388830626)) (q (w 0xe5c1c8807c8573 0x238c20f892085c3 0xcde77b8a028627 0x3bda1d6c67901e5) (w 0x4643208a03034a 0x7245f5851f07cb 0xfac33c81f087d7 0x4640e48beb0a3e)))) (q (q (q (w 0x89c19a85728393 0x89c19a805a83e3 0x5361bf814c87d7 0xbba1f6c4a507ed) (w 0xfe616b83f18346 0x6fc1aa43fb8236 0x2c404581090206 0xe2e1c5808a86ab)) (q (w 0x29ec4098b3b0d35 0x543c787931462 0xe2c24343ff86ea 0x3340a382608717) (w 0xd4c3cc4147802a 0xcc434b804e84c3 0xddc1d083da8807 0xb341a883da8813))) (q (q (w 0xa940c6895e8837 0x280c1d189fc831b 0x109624a893a8747 0x3e416d82d901a9) (w 0x1c846c484c881ab 0x2d8434d437b86f6 0x70410c44298066 0x38438183fd03b6)) (q (w 0x844134838a81c3 0x2aec0bf808a83b7 0x8660ed84250662 0xea2134c0cd1869) (w 0xbba1c5c3770662 0x46c042442b81aa 0xc0d689ee885f 0xd9c1ba81da835b))))) (q (q (q (q (w 0x2a0421782ec886b 0x10e633c89ee885f 0x10f61988357060d 0x29d455d810f162d) (w 0xefc1b38efb13de 0x10bc1a4806b0336 0x6b408c89ed054a 0xf7a087cefb13de)) (q (w 0x98c28b85f1006a 0x200432984e90826 0x390423687a70fb6 0x345406983fd09ae) (w 0x29d44c8808b0b76 0xd9c112830501ce 0x65418d83bf11b6 0x43c44b80851cf6))) (q (q (w 0x27b4152842f0692 0x3bec4f781ad0232 0x1d644f843bf8962 0x22c68a84d7087f) (w 0xc6c46d822501ce 0x10bc0d68897010a 0x3bec4f7811913da 0x10fc03540e78962)) (q (w 0xefc3c88a4301ce 0x4644f6842f035a 0x10fa073cefb13de 0x1ac08787911486) (w 0x4644f6842f035a 0x27b2087cefb13de 0x3bec4f78119087e 0x1d52112c42f035a)))) (q (q (q (w 0x1e4452182250736 0x225c04281950786 0x10bc1a480e7021e 0x27b41528015184e) (w 0x3bec4f781ad0232 0x43e645899081cf 0x2ad41cd89f10bfe 0x541a48897010a)) (q (w 0x8964f7811913da 0x894007814105d1 0xedc16a80e713a6 0x3bec4f7842f035a) (w 0x146408f8758801f 0x66c08c89ed13e2 0x3bec4f7842f00d6 0x1d6442840e7835a))) (q (q (w 0xf0c3c88a4313e2 0x65408c89ed054a 0x3c1d780850692 0x6b44f780e7112e) (w 0x47e77d8015085e 0x4644f6843f0735 0xf0c3c88a43023e 0x39c44b8195075e)) (q (w 0x542178349001e 0x27bc08c89ed054a 0x1b02007c1ad1df6 0x43c4f640e788da) (w 0x27c45448d52821f 0x43a08fcac10fae 0x2f6a087c1190bfe 0xc2418084690762))))))) (q (q (q (q (q (q (w 0x309c2dd891906fe 0x274c4348ad31322 0x764378875509ae 0x2141618897021e) (w 0xcec1a9835f1266 0x219c14a82a7023e 0x27b4007894f12de 0x46400189f10bfe)) (q (w 0x309c3aa8084835b 0x190c007894f0de2 0x21a44c885bb07fa 0x253c0ec86f113a6) (w 0x27c42ff89ed001e 0x6b60d681190006 0x214161810f112d 0x6b408f833b06be))) (q (q (w 0x27c4007894f0006 0x21608d82f0801f 0x252087c1b91a49 0x10e208fc3770662) (w 0xd642c2400f801e 0x3e00789f0835b 0xeaa0dcc27b0519 0xe041d442258702)) (q (w 0xa5623d8584851b 0xb7421e80d31c81 0xc0633f800e85bb 0xf5a1acc04b12a9) (w 0xbba1d8c3430672 0x3541dfc11b0082 0x10be1c783a687af 0x2142042c0410109)))) (q (q (q (w 0x30d450184398736 0x10f6007867b0602 0x3a82217c36b085d 0x30ac2cf439b8736) (w 0xce40f7443f807a 0xc50141ef8682 0x110e1c68bdc8883 0x36d2223c1a31275)) (q (w 0x37421a84870162 0x11260d18110886b 0x112e11c811b0951 0x2aea054c0a905d5) (w 0x22720a2c331028a 0x3002175c003059e 0xe8442844538672 0x896108822488b3))) (q (q (w 0x89c0af810b0b05 0xce41cc83ea8217 0x42c292851f1802 0x57c4ec4463899a) (w 0x3002233c0d301ba 0x325223bc5250a3e 0x4f223cc3530422 0xccc1d2827b090a)) (q (w 0x84416b83ab0cee 0xea223dc3a106a6 0x12161a183390732 0x3040fe82df060d) (w 0x6408f40c181ca 0x12261ae83ca85bf 0xa601480930441 0x42e26685250215))))) (q (q (q (q (w 0xcaa248c1ed0035 0x247209ec13d0012 0x19da195c91f0232 0x12c79344958686) (w 0x1edc10e8998892f 0x4644ff8929084a 0x876490830f1406 0x8740d181811331)) (q (w 0x27fc6868921061e 0xbac55d8a030232 0x125c066843d001e 0x3bec180889f1cf2) (w 0xf5c61a41818196 0x39c4cc421d92ae 0x171c2fb831b053a 0x39e08c81d113fe))) (q (q (w 0x280c2e4871b145d 0x46c10e829d01ce 0x68406a8c35001e 0x6044ab831b087a) (w 0x2f2478440e78602 0x255c61a8921017a 0xc040018336817b 0x280c2e48bce843b)) (q (w 0x87406189ff0232 0x21d44bf831b01ce 0x10f4007830112ae 0xf8a061c0cb0302) (w 0xd3435a40e785b6 0x46c30d41818a32 0xc3e73c800f19b6 0x227c19bc0d505d9)))) (q (q (q (w 0xc3c5c1811b0cfe 0x336a187c359001e 0x3bec1874087810e 0xd361f88424861f) (w 0x123c56885c50e95 0x3434255814087af 0x276a1f8c68317d6 0xc146dc814105ba)) (q (w 0x289c64b83af0152 0x33ec400880d06ce 0x227c4cc85c51616 0x17dc1eb8beb0692) (w 0x10841f8867f054a 0x10f4061800f010e 0x151c77d830f043a 0x106c060807c810f))) (q (q (w 0x1f61bb83310f1a 0xd042ae40a986d6 0x30e1a28cda8183 0x3c33f851d1405) (w 0x3bec043800f0186 0xd045b9855c810f 0x84414640c38ce6 0xa366458996843b)) (q (w 0x27fa16ecc1305d9 0x67a182ca030232 0xd14501430f8586 0xf5e57287ca875f) (w 0x8ba0bfc37702fd 0x22404780370bc6 0xf741c082e102f6 0xde15e835d08d6)))))) (q (q (q (q (q (w 0x1dc1c580c3074d 0x138a03ec07d0152 0xeaa044c677066a 0x23e19a83410712) (w 0xc12054c34108a5 0xbc2061c00f0cfe 0xd7c749417b867a 0x30e77d80c2845f)) (q (w 0xd4c00c80011275 0xcf6495830a857b 0x5ee1af8ac102f5 0x2a2c0eb86170b61) (w 0x276c494853d1bf6 0x10140278261113e 0x266423682c31b72 0x2f7a1eec01506b2))) (q (q (w 0x200424084cf0d12 0x3c2fb8d65009e 0x108473c89990186 0x2ac49043f1810e) (w 0x21a447684cf1d5e 0x26642e283dd07e2 0x30c2fb8e790586 0x21c00a8359001e)) (q (w 0x1afa055c0cb0842 0x36943c381d71e1e 0xff406e837f0fe6 0xcec40789291726) (w 0x1e6413089db1242 0x26642a48a9d0cde 0x227c2da8e790eaa 0x1bc40ec806b10d2)))) (q (q (q (w 0x1084061800f0156 0x19fc043801506b2 0x299c21040ab801e 0x3c18a844c84c3) (w 0xb0c130889f0186 0x108400a83591cf2 0x2c4a1eec0870156 0x1fc18483830c46)) (q (w 0xd9c13a89291646 0x85c0eb81211c62 0x248401e8b590d16 0x29ec3b387ab113e) (w 0xc74400880d100a 0x39e4161826108da 0x541ac85f707ba 0xa840e88421010e))) (q (q (w 0x30c00780ab0b8e 0x1a9c26b8e788157 0xd6421080ab0de2 0x3c33f8087002a) (w 0xfcc0db400f9df6 0x28c444f831906fe 0x1c412440879276 0xf8426040ab8396)) (q (w 0xd743cc40c389e6 0x85e04587f683a3 0x2482130c0030911 0x541ac4309810e) (w 0xc8418b8882802b 0xab6156856c862f 0x110218ec6f10a91 0x452007cefb001e))))) (q (q (q (q (w 0xc0400741158de2 0xc9c0a18106801f 0x1de43bf878516be 0xf406e82851736) (w 0x4820a1c37f062a 0xb5413a869d03e6 0xb5c10741f38d2e 0x232107c59f04e6)) (q (w 0x162c007408d888a 0xc06227800e850b 0x3c2668e670f8d 0xd661c0847a864f) (w 0x32cc17684910311 0xe0e07c867911c2 0x16c20283891209 0xd8c1a881730b52))) (q (q (w 0xf7600781a70686 0x121c5448acd1091 0xd7c0b843e18236 0x1ad42f987a487e3) (w 0xcc0a78b2d10c2 0x12432f817c829f 0x165428f84830946 0x27f408a89050b22)) (q (w 0x20840a74049801e 0x1cec3a7875d0fb6 0xf428c8197062a 0x21c46cc853b10b2) (w 0x14640cb837f062a 0x94026816d132e 0x27f20a7c00f123e 0x20820b6c00f120a)))) (q (q (q (w 0x14140b6852b0e46 0x133448f83d902b6 0x15fc1e8858082b7 0x2b0c23285050a6e) (w 0x20b441d88770a56 0xb9c02482bf101a 0x2764266815b0036 0x53c4cb81431c86)) (q (w 0xcec1ae83531252 0x94101848f0796 0x3c1f8891f062a 0x265c02b80be8093) (w 0x2a202bc519032e 0x117c16c849506fa 0x50e0078f190036 0x87c0e583850491))) (q (q (w 0xb640eb83b1029f 0x56e058801b1a32 0x118c01e81431e32 0x119c1d08359132e) (w 0x247c18a80f900ae 0x15e1ee89fd0686 0x50e2fd833b0519 0x118c01e815b1b29)) (q (w 0x50c23383a1132e 0x27f402b835d06a6 0xfc4024834307ba 0xe0c33c891f062a) (w 0x10ac018404981f2 0x15e08d80410063 0xfd41b1839905f9 0xd0c2c885950b52)))))))) (q (q (q (q (q (q (q (w 0x122c03d4143801e 0x102c15a83410906 0x3c1a1859506fa 0x1f1a0b6c01502b7) (w 0x165420283f50152 0x16a2146c00f0286 0xd8c0d3817302aa 0x255406a828c82ab)) (q (w 0x12433c816d002a 0x2b34407404981f2 0x5ce544811b02db 0x24ea0b6ca8902d9) (w 0xa360d388591bc2 0x86a15fc35f02e5 0xf45ac86171086 0xb0615089990582))) (q (q (w 0x205c3b3872f0e5a 0xc6434d881b1032 0x12741f686c485cf 0xfd4176890903da) (w 0x3c2ca8c130312 0x27fc14687c68313 0x1cbc39682c11826 0x206c40c88170ece)) (q (w 0x26642e988411022 0xc6417b89db0d26 0x7b600788e31242 0xc22146ce63001d) (w 0xc6434d881110c6 0x6244718c711242 0x144383436381f2 0x1ec43d48073039e)))) (q (q (q (w 0x128c0be8465082a 0x16442ca81c907d2 0x3c058803d0de6 0x73c039881a80a3) (w 0x1444ff84570d36 0x248418c83630162 0x26644718c71057e 0x14607c818903da)) (q (w 0x1ce2e7834305cd 0x9ec28f8483058d 0x14dc66f417d8682 0x75c02d836713b6) (w 0xec41cc84850f8e 0x53a0f6c3430672 0x276c06e8d1903ae 0x203c0f68c630216))) (q (q (w 0x5f417680b1018e 0x266401e83a10632 0xd6407c818911c6 0x1cc60989210686) (w 0x238c02883dd13fe 0x3e40e882bf0312 0x30bc0ad40519242 0xa6c1aa84871276)) (q (w 0x1a6c40d8a270e2e 0x27fc0ca80811332 0xc6407c844f00ae 0x3c4ab8a031242) (w 0x318442c878e80e7 0x1f1c6f0826b1276 0xc6417b89db0d26 0xfd44ab837501aa))))) (q (q (q (q (w 0x8fa085c00f0b2a 0x9dc03482330ffe 0x15140ce86bf1912 0xc8c3c78785106a) (w 0x24ec18487790ef6 0xcec0d189db036e 0x3e408d803107b2 0x255c1ba831910ea)) (q (w 0x248408581c90c82 0x276a018c00f0b22 0x28c4043832702ae 0x6541a483bd0f1e) (w 0xc6407c81c90062 0x16444ab837501aa 0xc600789210216 0x1f1c408871913b5))) (q (q (w 0xbf404085e10d36 0x16541fa803113fe 0xdd406a83190b22 0x280c007892112ae) (w 0x7bc3e3403180e6 0x50c2ca840507ea 0xd0c0aa4069801e 0xc40344087801e)) (q (w 0x1444ab80d500e6 0xc607c80491406 0x1152024c591001d 0x3c06680ef0b36) (w 0x1a60188ee100a3 0x24a2039c6790029 0x289c3b9801707f2 0x203428c85150a12)))) (q (q (q (w 0x5e23682150502 0xc40348051113d 0x1a624182788063 0x3e61d083410371) (w 0x922085c01914ed 0x82c00741438c66 0x5562c9800e829f 0x3a0adc3f5001d)) (q (w 0x182c00741898562 0x6de2ca800e833b 0x3a0dcc3d3001d 0x60c00741ed99a2) (w 0x82e228800e8307 0x3a11fc37d001d 0x2c74007426b88c2 0xa6e555800e84f3))) (q (q (w 0x3a158c40b001d 0x196c007420d841a 0xb9e22f800e858f 0xf7a17bc905001d) (w 0xa140ea4323850a 0x84e109800e83ab 0x3a142c39d001d 0xb400740f381e6)) (q (w 0xc9e484800e805b 0x3a159c2b3001d 0x6940074025804a 0x91e123800e834b) (w 0x3a0d7c1af001d 0xeb400741a7834e 0x3e0e3800e8687 0x7cc5a4806f0491)))))) (q (q (q (q (q (w 0xc2c0fb81cb00e2 0xb541b086950902 0xc451f8679067a 0x1c5c6648b7080e3) (w 0x71e19088411036 0x48a15bc695056d 0x7e44a280e9059a 0x203c023805f056e)) (q (w 0xa340a140e98d2a 0x3a40fb88bb0396 0x19444f81c7023a 0x28fc4cc82d506c2) (w 0x19408580a5034e 0xf422d884081d3 0x28fc44f411d8642 0x2041508999023a))) (q (q (w 0xd8434a80e913fe 0x280c032810b05aa 0x922032c03100e2 0xa3417b863300d2) (w 0x1a540fb88bb0396 0x85a034c30105aa 0x6240aa4071818e 0x9e2074c279056a)) (q (w 0x58444c84ad0672 0x1a540be811b0472 0x58444c410b85aa 0xb5417781410422) (w 0x146413f41438216 0x7e612380488313 0x1a5402b818902fa 0x5c0a1405785aa)))) (q (q (q (w 0x265c7b38f1d00ae 0x193c44e802513fa 0x1c433c887112aa 0xb54039808705e6) (w 0xd042418898802f 0x50e20e80e880af 0x87c1c283990491 0x8e456683d90346)) (q (w 0x34c0af42178236 0x52c30b80ff043e 0x1cb412f86b50c9a 0x1e543b88a430e7e) (w 0x6540d887910f26 0x17ec01e818d042e 0x265c7b38f1d0556 0x193c44e802513fa))) (q (q (w 0x8b40a1867912aa 0xbcc00b81f70396 0x15c16a80870d2a 0x24ea00bca3f00e6) (w 0x22642e98de1189a 0x6440b088e300ba 0xc040d380691332 0xcec0a382f080d3)) (q (w 0x65440d89bf0e2e 0x280c44f80851082 0x28fc471899912ae 0xbbc629844681ff) (w 0x56440d811b144e 0x50e4cc80811082 0x3fc0a18a3f0819 0x27fc0c888e300ba))))) (q (q (q (q (w 0x255c50182d500d2 0x52e51f81f880d3 0x75c08582170395 0x1cbc396821b0582) (w 0x206c40c88170ece 0x227c01e884102b2 0x280c02e89990102 0x52c4ff88e30556)) (q (w 0xb5404380570322 0x28fc34a895700d2 0x5e0188065002e 0x1ea016ceaf0059) (w 0x16a4202848101b2 0x56c17e85df03de 0x5408c81b70092 0xb4001804b0d32))) (q (q (w 0x5c016c687152a 0x6d2018cedd002f 0x5a025c483099a 0x5e016803112fe) (w 0xb613d851f0b05 0xf5a018cdcf04dd 0x2e0a00cc0191582 0x2b040734017802e)) (q (w 0x2c4243405785d2 0x1960e989fc80bb 0x55202bc35f00ad 0xd7c174406987ee) (w 0xfa40db407b85aa 0x262c16988908103 0x5842564087939a 0x39e1a08c0e81b3)))) (q (q (q (w 0xc540f085d91041 0x383400b410b802e 0x23c1c3813c8297 0x89410e84790666) (w 0xb5c1a983810422 0xa2c1d9413d866a 0x5c1c987fa82bf 0x64668f885682c3)) (q (w 0x35120d3c46f0ff9 0x7438883ef02d2 0x2442fe85f1054e 0x11b46b280210ca2) (w 0x20cc00b861f0d76 0x16ec3d487dd1006 0xd4403e401d802e 0x8600b8377000a))) (q (q (w 0x1f6079827902a9 0x6b2048c19318ed 0x11f45b586670392 0x5a616483a105c2) (w 0x12a20c9c19d0cc9 0x120426780c31a86 0x1cb46b240c38d12 0x14f44c041ad9052)) (q (w 0xc40aa41b1802e 0x5c02783048063 0x30606083a683ef 0x5c1fe81910b41) (w 0x18c00189968323 0x7e633c8b0880c7 0xd7c178811b1705 0x20746e887ca842f))))))) (q (q (q (q (q (q (w 0x2b041b080fb05b6 0x5c1ae814f058a 0x9dc6d5840e843f 0x1e143f188350d7e) (w 0xd3c3bc877f0ef6 0x65c28c837f1b32 0x132c3378326844b 0x34c26184e50536)) (q (w 0x366429b82251bde 0x75c49481b306fe 0x14642038b491ba2 0x19e44bd8871032e) (w 0x32c19581f5002e 0x494102821f0cf2 0xf2a092c21703f2 0x3441ae80030cf2))) (q (q (w 0x85c1b080c905b6 0x14ac2fd81ac8193 0x85c28c81250192 0xc9a064c01703f2) (w 0xf8c06684fd05b2 0x33607781b71706 0x373c0aa40c98192 0x53c162803081df)) (q (w 0x41f08f070063 0xc2092c01706be 0xc09289fd02e2 0x9442cf403186be) (w 0x245c3c287150d7e 0x8c41bf87790efa 0x7844948199024b 0x11c40ccc017062a)))) (q (q (q (w 0x30c4eb41ad9582 0x34440d68119033e 0xc433c81f5062a 0x324203803f03c2) (w 0xfe00b835f03f2 0x1a045f5867902e1 0x522061c35f0006 0x8544008a391426)) (q (w 0x170c01f861f0186 0xfe00b81f90192 0x69c4308dd70e21 0x189c28c8197189e) (w 0x1cea061c0170c4a 0x2c44948b71040e 0x554177823d0946 0x2a242408cb3100e))) (q (q (w 0xbac18a835d0006 0x276407d826f01de 0x27f4026814f058a 0x19e417581790656) (w 0x3240fc800306ba 0x30c509404d807e 0x29ec5af87e3005e 0x170c3ae87651472)) (q (w 0xbe00b83150a32 0xcbc12b810b0d69 0xc5401782f50b3e 0x5e419581f503c2) (w 0x7e4026834f0cf2 0x5c01f85190192 0x2fc02e8928805f 0x247c0cb83150f6a))))) (q (q (q (q (w 0x7e4001867905d6 0xbc01f85190192 0xd3c140404d802e 0xbc236804d00bb) (w 0x3242e1803f0a32 0x8ec017c01703f2 0x13633c82ce807f 0x5c29e8d351c51)) (q (w 0x31d403c89d8817f 0x19e45a48929017e 0x2fc08c830e817f 0x7e401786790656) (w 0x1464026834f03a6 0x3242e1802f007e 0x5ea017c01703f2 0xbc33c803f8566))) (q (q (w 0x2fe0af8016809b 0xa346e882c90086 0xbc10286f30196 0x8cc172814c8087) (w 0x11744e582610bf6 0x290c39686bf0d02 0x20ec41988370f0e 0x25ec1a3814b0b76)) (q (w 0x24a44cb891f10e2 0x10c33c8b490566 0x33400b804d005e 0x53c162824e8087) (w 0xc4fe804d86ba 0x76417140c3822a 0x12a064c0170232 0x5540ff8279094a)))) (q (q (q (w 0x31c26680070cd6 0x12041a982d705de 0xd0a077c017080e 0x19ac07781c9036a) (w 0x120400d80c7000e 0x80c0178407099a 0xd4c16b82ef0086 0x27644fe8475002e)) (q (w 0xa8c06481991c5e 0x19e419581f50186 0x30e00b802f0086 0x30c01783e71705) (w 0x214c031888a8187 0x3b5a031c01712b6 0x32600b825506fe 0xa14335800f0095))) (q (q (w 0x133400d82e71a86 0x2e0c00b8003080e 0x344449489d9090e 0xc17583150f6a) (w 0x18c0f0802f0192 0x5c02180c30cf2 0xa840538914801f 0x243400181d90bf6)) (q (w 0xbc33c800f123e 0x5c02180c30b7a 0x1ac33c8138801f 0x3a6a007c02f001e) (w 0xc6449d81d7016a 0x227c2df8b491ba2 0x5c102899911c6 0x24ec0cb820e805f)))))) (q (q (q (q (q (w 0x2664021c017113e 0xaf400081e10062 0x206c3b387170406 0xbc00b85c10d36) (w 0x27fc379804c8063 0x3c01783170062 0xb5c0888bea8063 0x78449d80430cfa)) (q (w 0x206c38b8767002e 0x16fc000869b057a 0x5c01782031332 0x7240da83e48097) (w 0xbbc063880f01de 0x101c04e83531bc2 0x5c24084cd035e 0x24ec5798124809b))) (q (q (w 0x112c026801703c2 0x19f45f584cd0902 0x3c44f83170406 0x227c71789db13fe) (w 0xbc18b80310096 0xc1400b800f1332 0xbe066800f1242 0x52a018c4e50139)) (q (w 0x1a6c49d881114f6 0x16e444f8b490632 0x2484017800f002e 0x54402b404b801e) (w 0x55412c825b139a 0x227c0fb80031b72 0x16ec23686511406 0x26646b285ed0c3e)))) (q (q (q (w 0x5c017800f0096 0x20ec41b87530e5a 0x2d24494802f0296 0x1341598a02809b) (w 0x3c490804b001e 0x13c03c8c668097 0xf9c633404d802e 0x12c017800f009a)) (q (w 0x1ac5ba81f6805f 0x3c025802f1406 0xbe4a682f0801f 0x8ac01783c702d1) (w 0xe52017c3510592 0xb24115802f1b7a 0x12e0f88b82805f 0x39a026c0811355))) (q (q (w 0x166c1f2819d16a2 0x80419a8049036e 0x1064688836b13b6 0xc646e882c903ae) (w 0x8141a8889f11c6 0x5c33c800f1332 0x744018836080af 0x3072018c017080e)) (q (w 0x12cc239406386be 0x18c0cb84e90a2e 0x24ec63280310bba 0x204c00789db1692) (w 0x36743f188111462 0x2664236872f031e 0xc6434d88190cf2 0x5c02b86990b72))))) (q (q (q (q (w 0x27fa018c679113e 0x234332405786a2 0xd7413582c504de 0x2d7c197810680d7) (w 0xf43be877f0e2a 0xcc27c4079802e 0x1d940e28b5f0076 0x2d9417d87290eba)) (q (w 0x2fac15f819700f2 0x87449d806b0cfa 0x185c0f089db066a 0x38bc02b897f083e) (w 0x27fc44f80171332 0xa8402c8cbe80d7 0x167c16b8211045e 0x266444f893b0086))) (q (q (w 0x1a6c40d87670e2e 0x415e80170b82 0x80c18b81e100d6 0x5c33c800f0062) (w 0x81401788e28003 0x123408782e08063 0x1c5c52840438742 0x1b743e6822107b6)) (q (w 0xe9c29b83a50976 0x2fdc0ab40598742 0x185c386406b81ba 0x75c035836700b2) (w 0x276c1fe80dd1a22 0x16600b85b90632 0xe5c1768d410995 0xfac1d386730ce2)))) (q (q (q (w 0xcd411383a1080e 0x3502040c017001e 0xbb4265863b00ee 0x101c33986710672) (w 0x23600b800f066a 0x4bc21385df00d1 0x89c19a8081011a 0x101c471805903e2)) (q (w 0xc4320889f0742 0x3c33c80011332 0x12c1bc4031802e 0x3c33c8001080e) (w 0x19e449080170062 0x19e413482dc8003 0x17ec13040018002 0x265c3408c8b1396))) (q (q (w 0xd141a8889d13fa 0x2d244948347001e 0x303c10040318002 0x1f420c834106d6) (w 0x41468dd10592 0x5c240800f066a 0x303c1ad83da8097 0xd0424184fd022e)) (q (w 0x4025807d09c6 0x804115828d0306 0x3c164841906d6 0x8145c180171ba2) (w 0xdc44e89971cd6 0x85c1a380310306 0x3c0658b491252 0x8fc60040318002))))))))) (q (q (q (q (q (q (q (q (w 0x132c19783890562 0x1e8c3f380d30ece 0xc544bd8407081e 0x12040078335007a) (w 0x44cb8e2f13b2 0x22741f8804b802e 0xd444fe846d0062 0x40078345132e)) (q (w 0x2ad417140599706 0x128c0aa406993fa 0x2a240038cb305de 0x4203835d029e) (w 0x5c00783350232 0xec019837a800f 0x1d940e2875116be 0x2d5c394875d0ebe))) (q (q (w 0x1e409e892916ca 0x4644ec8e43000e 0x14642478059001e 0xc54717828302f2) (w 0x7d40cb82a30062 0x1a400b80a50002 0x1e00b80590002 0xbaa02cc0011611)) (q (w 0xc400080030096 0x1c02c846d014a 0x16f402c846d00ba 0xc40528519000e) (w 0x280a003c475002e 0x400783af0306 0x3dc0008a028063 0x1e00780070097)))) (q (q (q (w 0xfe0038001007d 0x11d202cc45908e9 0x38bc4ec805d83e2 0x1904017812d00d3) (w 0x22740078007080e 0x1e600b8001132e 0x5c007840700b9 0x251414580ce80bb)) (q (w 0x3d409f83db1196 0x9ec1d282870dba 0xe8400083ab0752 0x20600b8b49001e) (w 0xce41a08279036d 0x4da040c00f0102 0xbb2046c0170862 0x554659867716a2))) (q (q (w 0x16c0978969084e 0x16e00b8001001e 0xc940eb822d019d 0x1f343c0878705fe) (w 0x232c02d85370976 0x3c1d0808d027e 0x265c1fe8b491252 0xa5202dc0170002)) (q (w 0x16c054836d0a4a 0xb841c883c701ea 0xe840408367072e 0x37400780070086) (w 0x16e000889d13b2 0x33c0f489690091 0x10ca040c017050e 0x15dc2bc8075035e))))) (q (q (q (q (w 0xe9436e83db128a 0xe8404083a704f6 0x6c063866d001e 0x1d6000866f05da) (w 0x5a040c51f0a05 0x24c2c2408d9b4a 0x75c01482210942 0xf141e3836f011a)) (q (w 0xbb403a836705c2 0x1a044e5805b0cde 0x1744ec83fd01ba 0x2d2401b80431926) (w 0xfc00780070742 0x1e44fe85bb113a 0xa600b8001132e 0x265c01480690195))) (q (q (w 0x1c0008407113a 0x1c02c8017001e 0x162003c031001e 0x220c001892105a6) (w 0x247c0a4832b121a 0x1e000800f000e 0x2fac003800101c5 0xb0c23a40018d02)) (q (w 0x600380010053 0x12a003c0c10751 0x19a000c00f0002 0x374417481eb0792) (w 0x416a81c711c6 0x3744471400f9332 0x20440b2884103ae 0x215c3e487c30e56)))) (q (q (q (w 0x227c00789db0a7a 0xf5400b82171332 0x3724333400f8cf2 0x3744164822b017e) (w 0x71c4714031851a 0x266444f8031006f 0xfe33c82170002 0x31c40781eb0155)) (q (w 0x2aec5a483610902 0x416a822900de 0x13c2018c670087 0x227a025c0170002) (w 0x266410b8001006e 0x19e401f89ff0096 0x29dc000400f801e 0xfe105805e806f))) (q (q (w 0x7cc02382c70132 0xf441e78abb0036 0x1ec16a8361006e 0x4179864f0406) (w 0xde1ea800f18ea 0x12e53781b10fb5 0x146401b804f93b2 0x1ec44e8197132e)) (q (w 0x3c5018001001e 0x1d4413b84c8806f 0x1cec39e878314f6 0x14641a781970202) (w 0x132c20b83ba80b3 0x1fc036805901a6 0x2c400d81bf03e6 0x1ec16a8361080e)))))) (q (q (q (q (q (w 0x193c01e897b10e2 0x434b899705e6 0x2aec23a80170902 0x39ac4fe86fb1252) (w 0xb541b08997069e 0xdc000889d00f6 0x265c28c804f001e 0x3c03d889d032e)) (q (w 0x3e0078a030002 0xedc0988681010d 0x85c00082d506c2 0x299c0074037801e) (w 0x39ac0258e0e809f 0xd841a783b7032e 0x85c28c800105aa 0x12c77781f48097))) (q (q (w 0x1a6401b8db9009e 0x3c5f78017001e 0x108c0aa40378002 0x124c3f083e90e5a) (w 0x18c28980b91112 0x746dc87c117d6 0x227c4bf81f708da 0xd841db89991c2a)) (q (w 0x3c34c800105aa 0x3c5f78017006e 0x28fc5f5400f8002 0x76000800f0d02) (w 0x400782d50969 0x67a01bc01d1406 0x4641618f73008a 0x3c00e8999006e)))) (q (q (q (w 0x342007c0170002 0xd94006815502b6 0x25c037866503fa 0x5ac07983db037a) (w 0x110c02a808f1576 0x80c19883770242 0x27f41a882f30c9e 0xb541b0889d05a6)) (q (w 0x19e4000807b132e 0x402006c017001e 0x2764720873b1992 0x265c0cb803d001a) (w 0x19e403d864f113a 0xddc18380d305e6 0x4007833105aa 0xa8408e400d802e))) (q (q (w 0x16e400082d506c2 0x19f4043401d802e 0x276c00e88e30086 0x15c44f89990226) (w 0x34c09081d706c2 0xcc416a8377060e 0x5c00780630002 0x4ac0948844806f)) (q (w 0x944148829f0652 0x1c54139821b039e 0x1cec3a08783038a 0x16fc01e8321020e) (w 0x28c4074045802e 0x11416f8abb02fe 0x21d44bf893b032e 0x47c19d889f1332))))) (q (q (q (q (w 0x75c1b080370316 0xddc18380d30242 0x18c000833105aa 0x34501800f001a) (w 0x192006c00f01ee 0x641328a1f0cf2 0x14640078021000a 0xd84006823b069e)) (q (w 0xa400b800105aa 0x44c1d74005801a 0xc1c069812103ae 0x276c4cc833105aa) (w 0x3c1bb8289000a 0x6600b800d0002 0x27fc4b481c302a9 0x1e9c00c80070516))) (q (q (w 0x144cc89db1c82 0x34010828901ca 0xcc4090830701a6 0x416a800f06ee) (w 0x8244ec4005802e 0x5ac02f82f8800f 0x3b40d781f3001b 0xd8424084cd0d8a)) (q (w 0x3e002800105aa 0x6bc0f980470019 0x1204266801b01da 0x80c00282d506c2) (w 0x455d82f30c9e 0x3440048160801b 0x2aec179864f0406 0xf1c09140098002)))) (q (q (q (w 0x405b8275078a 0x340044019800a 0x160a004c679042e 0x1400082d5064e) (w 0x193c2e18e9c801b 0x5c1fe800105e6 0xa655d80008043 0xe541ed82371e79)) (q (w 0x1163d3804c806f 0x227401e85c30042 0x4179864f13b2 0xfc1b04021802e) (w 0x38ea01fc00105aa 0xfc00c830301a6 0x840eb80450002 0xf42e18203008e))) (q (q (w 0x4179864f113a 0x2400b89d907fa 0x2650f8679042e 0x2a341fe8537000d) (w 0x27f42fd82a10c86 0xb541b0840708ea 0xbcc32785c3000a 0x19e400480170002)) (q (w 0xc7423a4007943e 0x1e0028001000e 0x1400080f905ed 0x5ac1b583948013) (w 0xb541138443074e 0x141d0800106ee 0x15ec0c9800a8043 0x10241c583a70672))))))) (q (q (q (q (q (q (w 0x1dc15d836b01e2 0xc1c00280f90742 0x419882d506ee 0x34455d400b8042) (w 0xbc004800b048a 0xcc41bb809506be 0x5c00283a10002 0x8dc16884088013)) (q (w 0xd8401480c7180a 0xcc416a8377060e 0x101c0f880090002 0x88a004c017000a) (w 0x400482030cf2 0x1c07b8475000e 0x2e0c00283e6800f 0xf6a003c0070017))) (q (q (w 0x11c00780190aee 0x3b40d7816b00be 0x101c2408209099a 0x405282d506c2) (w 0x3e00b80050de6 0x1437980370001 0x69425281548043 0x19b40c38081001a)) (q (w 0x2ae40fd830302ba 0x1bcc320800705aa 0x3606380050002 0x340eb826d0b3d) (w 0x84147816b079a 0x31c407803f0032 0x16fc05280470052 0xc7450181e7016e)))) (q (q (q (w 0xff4471889f0002 0x1bcc018800f13b6 0x5c00380051332 0x1a5c00f8810801b) (w 0x2664000801d1082 0x10a007c017000e 0x6600380010d2e 0x1d5c192810d0971)) (q (w 0x35443f987f10f0e 0x8b400c89db07fa 0x31c40781eb0396 0x2d2455d893b15e6) (w 0x344ff800f11c6 0xc740528a031332 0x227c00082d506c2 0x3600b8007000a))) (q (q (w 0x144e682b31d1d 0x360068005800e 0x2aec0bf80c7101d 0x419880070012) (w 0x60058005001a 0x198c23f806f0765 0x6e4133815b051a 0x1600b814f041a)) (q (w 0x255c003c00100e5 0xf0400240098002 0x1600080150d32 0xcec1ba83ff18c1) (w 0x35455d82ef1242 0x400b8015063e 0xd9c57e89208017 0x289c38b886506aa))))) (q (q (q (q (w 0x2e3440d80d30526 0x26642df869b16c6 0x2c4038811b0692 0xc7c0d0897f0016) (w 0x140008017002a 0x51c78482f0800b 0x206c5138717185e 0x2144cc88e31082)) (q (w 0x240028015063e 0x2e000840d000e 0xa7408d8ecd145d 0x68447185c1179e) (w 0x5c00a840d063e 0x17045e7400d8002 0x14006800a801f 0x420680070012))) (q (q (w 0x2aec7268070800b 0xdd44b084488017 0xc7c06a89210612 0x2c0008015081a) (w 0x204440d8a270602 0x1c4cc85bf0d36 0x54206831f000a 0x1600b80010012)) (q (w 0x3c22005c0d50891 0xc7c042816d185e 0x360008015081a 0x314c49d839f0891) (w 0x26644718147001a 0x206c5138717000e 0xc7c00288730d36 0x103400a800901aa)))) (q (q (q (w 0x546338001002e 0x19e40b940058002 0x319c00080150082 0x24ea006c001002a) (w 0xbbc19d86790802 0xc7c152811b0892 0x27c0048b8301aa 0x34002840d002a)) (q (w 0x5200cc001002e 0x4002801d820a 0x1c0a188e2803f 0x245c180d5003e) (w 0x540068019046a 0x24ea006c001081a 0x204453d80fd0106 0x16e4003869b002e))) (q (q (w 0x5418f8005013e 0x400b840d0012 0x76000801c8033 0x187c00380ff0625) (w 0x1a645c18019003a 0x400b8005002a 0x58c2e08a2e800f 0x400b831f040a)) (q (w 0x642dc8b948033 0x1c00481950692 0x542068005001a 0x125a002c001002e) (w 0xce412040078002 0x224062400986ca 0x46c14682b50906 0x14003815b03de)))))) (q (q (q (q (q (w 0x2aec1a6400d8002 0x289c38d8007077a 0x3542df869b1036 0x19e44cc8017000e) (w 0x5608d80070342 0x5400cc679113d 0x13fc39a80e0802b 0xbcc05681070166)) (q (w 0xf46f68c830852 0x21d406a88e3017a 0x204451c867912fe 0x2e3413887670e2e) (w 0x206c513819b077a 0x5c00385bf0d36 0xef41b382190002 0x206c513819b000a))) (q (q (w 0x19e44cc85bf0d36 0x33f400b8007002a 0x5a00ec00701aa 0x10b4281400f801e) (w 0x138c19a8389181e 0x158413c848315e2 0x1a00fc0050422 0x3d044904021866e)) (q (w 0x1c5c010808b06aa 0x2e3440d828f0526 0x25fc4cc85bf0d36 0x19e447183490336) (w 0x1c00a801d001e 0x1aa007c019002e 0x10fa00ac921084a 0x1c5c3b383b906ce)))) (q (q (q (w 0x7600b80d5144e 0x276c1fe8abb0029 0x2c1ec86791332 0x1c007811b0472) (w 0x140ed4021802e 0x10d400a4029800e 0x840ca81451242 0x7c44ed83fd000e)) (q (w 0x19e44cc8005080e 0xa200ac017001e 0x104a014c00506ae 0x1cbc62389ab04fa) (w 0x206c40c82a9144e 0x16fc34d8a2f052e 0x5c4df803d07fa 0x26ac1f48154805f))) (q (q (w 0xcfc01740318f62 0x238c09380291276 0x101c0f889db002a 0x1433c899910ea) (w 0x1c0078021032a 0x444224015802e 0x562017c1ab0023 0x4201bc0170b72)) (q (w 0x41c08180df0072 0x1f3438b87810356 0x344425c81e303ca 0x21d44bf892101ba) (w 0x5144cc89db07fa 0x3c002840703e2 0x1c0108679032a 0xde400b4011802e))))) (q (q (q (q (w 0xe3c1c6870a807f 0x75c0ef830d004e 0x59421b817501a6 0x104c42b84b918f6) (w 0x1ec43e687f31356 0xff401f8331003a 0x26640f8803d13b6 0x238c2e0829d080e)) (q (w 0x3c00280370022 0x541a4819501aa 0x5c33c80070042 0x1a6414c8b830032) (w 0xc044fe400f8002 0x56001800f0023 0x17bc12985390321 0xed415786450bf2))) (q (q (w 0x16ec3038c8b0b0e 0x14644cb80150c82 0x280c7b3897b10e2 0x3545c183bf032a) (w 0xbac1118061000e 0x3c00182030c9e 0x24a200ac0170002 0x7c44ec8311086a)) (q (w 0x193c5018005080e 0x3545c183bf032a 0x80c1118061000e 0x5c00782eb0006) (w 0x4200ac0150002 0x2145018f670312 0x32c00382eb1706 0xc0078997002a)))) (q (q (q (w 0x56c054816e8023 0x38bc48f833101aa 0x32c20381f113b2 0x2e0c0088997002a) (w 0x3c00182eb000e 0x36200cc017000a 0x22c00c821308ee 0x1c0078b830006)) (q (w 0xd940ee40198022 0x8fc0be80a901d2 0xcc406a814f0032 0x7c44ec8e2f123e) (w 0x265c00a80cb080e 0xbac0038b830022 0x4002800f0006 0xcc0ea4019802e))) (q (q (w 0x2e2c51c873f0382 0x29b4155878f0f26 0x24a4050801913fa 0xff4717891f0052) (w 0x265c0f8803d13b2 0x9478e8011080e 0x5404280cb032a 0x25ec5c18a031ece)) (q (w 0x1400182eb10e2 0xe00b800f000e 0x3403e824d0ac1 0x35408d800f051a) (w 0x88c15c400d800e 0x400780070636 0x17ec2dd818c8023 0x280c4fe89971ece)))))))) (q (q (q (q (q (w 0x1c001800f001a 0x2952006c0170022 0x6140d44015866a 0xac05780f500ee) (w 0x6600380d50006 0x41c1b8802f1259 0x20b423787190e2e 0x17b40c08a931042)) (q (w 0x25b400c81bf0092 0x544ec83fd01ba 0x13c427b81b7093e 0x3541778141003e) (w 0xd244bd88710342 0x80c3278223080e 0x1f424180050682 0x14641d1828d132e))) (q (q (w 0x1c0088003001a 0x560008017001e 0x6044ec85971059 0x12460785ed066a) (w 0x120c00a80b10036 0xe8c146807d0682 0xc00380050a32 0x80c327800d0022)) (q (w 0x560078a03001e 0x59c316809b0045 0x1f8c01d8b71065e 0x7340e7873f0ec2) (w 0x2edc5c587930f2e 0xd240d0851901d6 0xf40038003053a 0x32c79c8a03002e)))) (q (q (q (w 0x440068997002a 0x3600b800f12f6 0x1461383270d49 0x3600380d5001a) (w 0x98c21d80130645 0x371c44983fd1aae 0x97435a85050a12 0x46c51c8a430f56)) (q (w 0x2a4c4008803100a 0x123c1a585fb178e 0x11b40038003054a 0x7d444e888b0b76) (w 0x227c00b800f001a 0xe9a006cb83001a 0x161402480bb0cae 0x4d40998153100e))) (q (q (w 0x204111839b07f6 0xbbc002834104f6 0x1f4241800d0a3e 0x400789fd051a) (w 0xcb416580ce8027 0xbbc00981410276 0x9ec040864f0006 0x120c00680050682)) (q (w 0x3c4fe828d00fa 0x5dc0dd40138002 0x6dc251802d112a 0x147c04080130236) (w 0x1f41a0848304f6 0x354327828d08ce 0xe6c4fe8011000e 0x40068005001e))))) (q (q (q (q (w 0x4d40fe80ce8003 0x2054040842f0496 0x10c41a0848304f6 0x141988003001e) (w 0x19da009c017001a 0x14256815b0152 0x14dc4c04015801e 0x9e420880090f4e)) (q (w 0x4c079815507d2 0x1c006800f0016 0x2600b800507fa 0x34241851f0959) (w 0x2c07981ec8017 0x743d889ab07d2 0x441a58009032a 0x94101839b13fa))) (q (q (w 0xf40038003053a 0x4717891f0662 0x101c0f889d907fa 0x140078997001a) (w 0x3cc0184009802e 0x46c0ca817d003a 0x38bc48f83310012 0x4012829d007a)) (q (w 0x354001834b13fa 0x27641fe8011000e 0x14006840703e2 0x600b800f132e) (w 0x1c38c878f1a95 0x6ac37f40098006 0xd43c986210e7e 0x6545db83c30072)))) (q (q (q (w 0xdcc1b489290346 0xed417781e30012 0xd2c32784671a22 0x444bd887101aa) (w 0x3420381f113b2 0x1c00182a5000a 0x3c4cb80010b76 0x90c64f4009802e)) (q (w 0x14c3d387a908d2 0xa6c25783e90822 0x3541a58239002a 0x1c15283fd12f6) (w 0xf42dd80030bf6 0x38bc48f83310002 0x101c0f889d90012 0x140078997001a))) (w 0xb802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150544410851840753689),(1,1245228),(2,1245311),(3,64),(4,74961259813710924710477849),(5,74961259813710924710379545),(6,1245281),(7,1245305),(8,136349642858521),(11,102),(13,1117009816449097848),(14,589409936979797521242906395495947819024409),(40,1745049),(72,84627500849876327553204241),(141,14295408668),(213,84628017358712040956567571),(248,968391031161602144),(342,111225344855152481691574289),(408,16577388670),(515,1630311),(540,136903492878432),(558,14020088508100255383581),(661,14020088508101261893661),(723,13208377720163478659113),(782,153826074712310752356334116195437035700228),(918,3481969),(927,3449113),(1058,163421989087109479419942584324),(1313,3416445),(1473,212),(1477,2109531549120834369277268628602888),(1499,160950341060645181805954252808),(1815,3800421132487614603289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x73c2d382ad1089 0x203406d80d7039a 0x745db8b8b0fe6 0x247c198800b032a) (w 0xd2c004803d1c5e 0xff4008897b10e2 0x3420381f113b2 0x17ec00382a5000a)) (q (w 0x265c00085bb0006 0x1872004c017001e 0x193428680db006a 0x40c0d580910212) (w 0x1cfc396845d0a56 0x1e443c987951486 0x46c0df81950786 0x16ec00480b10036))) (q (q (w 0x276400082a50bf6 0x44203899703e2 0x3c002887112f6 0xc003834b001a) (w 0x1421c4001802e 0x2272000c001001a 0x14006800f0872 0x3c50140018002)) (q (w 0x3400284390002 0x5c180511706 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h66 h82 h90 h92 h100 h113 h116 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z4164,Z969,Z969⟩,Z1788,Z2772⟩,⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z568 u44 44),(R Z4015 u126 126),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1384,(R u101 Z2322 101),Z3321⟩,⟨⟨(R u71 Z745 71),(R Z4100 u126 126),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,Z2483,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1017 u82 82) u92 92),(R u101 Z1889 101),Z2813⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3959,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1195,Z2156,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z596 u92 92),(R Z4048 u126 126),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1414,Z2359,Z3384⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1592,(R (R Z2615 u49 49) u59 59),Z3644⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z1058,(R u101 Z1932 101),Z2859⟩,⟨⟨Z470,(R Z3978 u126 126),Z470,Z470⟩,Z1221,Z2217,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z652,Z4066,Z652,Z652⟩,Z1504,Z2392,Z3436⟩,⟨⟨(R u1 Z814 1),Z4132,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1631 u64 64),Z2656,Z3708⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3924,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),(R Z2906 u116 116)⟩,⟨⟨Z519,Z3996,Z519,Z519⟩,(R u121 Z1277 121),(R Z2271 u100 100),Z3295⟩,⟨⟨Z701,Z4084,Z701,Z701⟩,Z1540,Z2434,Z3510⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,(R u37 (R u1 Z1672 1) 37),(R u101 Z2734 101),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z977,Z1825,Z2786⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨⟨(R Z572 u44 44),Z4036,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1391 u92 92),Z2332,Z3327⟩,⟨⟨Z754,(R Z4104 u100 100),Z754,Z754⟩,Z1574,Z2487,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1021 u92 92) u116 116),(R u101 Z1895 101),Z2829⟩,⟨⟨(R u65 Z427 65),Z3964,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1199,(R Z2166 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z602,(R Z4053 u100 100),Z602,Z602⟩,(R (R Z1472 u25 25) u61 61),Z2370,Z3390⟩,⟨⟨Z788,Z4120,Z788,Z788⟩,Z1598,(R (R Z2641 u113 113) u116 116),Z3653⟩⟩,⟨⟨⟨Z247,Z3908,Z247,Z247⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2871⟩,⟨⟨(R u90 Z478 90),Z3984,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1226,Z2221,Z3246⟩,⟨⟨Z664,Z4070,Z664,Z664⟩,Z1514,Z2406,Z3445⟩,⟨⟨(R u65 Z851 65),Z4136,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1636,Z2662,Z3721⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3928,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1124 u82 82),Z2023,(R Z2911 u116 116)⟩,⟨⟨Z531,Z4001,Z531,Z531⟩,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R u37 Z2278 37),Z3299⟩,⟨⟨(R u7 Z713 7),Z4088,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2444,Z3517⟩,⟨⟨Z944,Z4152,Z944,Z944⟩,Z1712,(R u101 Z2746 101),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R Z1842 u44 44),Z2798⟩,⟨⟨(R u71 Z366 71),Z3951,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2135,(R u121 Z3038 121)⟩,⟨⟨Z577,Z4040,Z577,Z577⟩,Z1400,Z2341,Z3332⟩,⟨⟨Z768,(R Z4108 u100 100),Z768,Z768⟩,Z1583,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3615⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z1028,(R u101 Z1901 101),Z2837⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,Z1206,Z2170,(R u121 Z3150 121)⟩,⟨⟨Z628,Z4058,Z628,Z628⟩,Z1495,(R Z2379 u126 126),Z3413⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,Z1603,(R Z2645 u116 116),Z3660⟩⟩,⟨⟨⟨Z264,Z3914,Z264,Z264⟩,Z1077,(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨(R Z488 u66 66),Z3988,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1231,Z2253,Z3256⟩,⟨⟨Z678,Z4074,Z678,Z678⟩,(R Z1526 u26 26),Z2412,Z3452⟩,⟨⟨Z877,Z4140,Z877,Z877⟩,Z1648,Z2666,Z3752⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3933,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2030,(R u121 Z2940 121)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R u101 Z2304 101),Z3309⟩,⟨⟨(R u7 Z720 7),Z4092,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3528⟩,⟨⟨Z952,(R Z4156 u126 126),Z952,Z952⟩,Z1734,Z2757,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,Z994,(R u37 Z1879 37),Z2807⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,Z1189,Z2148,Z3052⟩,⟨⟨Z590,Z4044,Z590,Z590⟩,Z1404,Z2345,Z3341⟩,⟨⟨Z773,(R (R Z4112 u100 100) u126 126),Z773,Z773⟩,Z1588,Z2594,Z3619⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,(R Z1049 u5 5),(R u37 Z1907 37),Z2850⟩,⟨⟨Z453,Z3974,Z453,Z453⟩,Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3231⟩,⟨⟨Z641,Z4062,Z641,Z641⟩,Z1499,Z2383,Z3430⟩,⟨⟨Z804,(R Z4128 u126 126),Z804,Z804⟩,Z1627,Z2652,Z3670⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,Z1091,(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨Z499,Z3992,Z499,Z499⟩,(R u121 (R u90 Z1270 90) 121),Z2262,Z3260⟩,⟨⟨Z691,Z4078,Z691,Z691⟩,(R u90 Z1532 90),Z2420,Z3488⟩,⟨⟨Z919,Z4144,Z919,Z919⟩,Z1656,(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3937,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2051,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2313 101),(R Z3314 u126 126)⟩,⟨⟨(R u71 Z736 71),Z4096,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2468,Z3574⟩,⟨⟨Z961,(R Z4160 u126 126),Z961,Z961⟩,(R (R Z1761 u66 66) u100 100),Z2767,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z970,(R Z4165 u126 126),Z970,Z970⟩,Z1791,Z2773⟩,⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R Z569 u44 44),Z4016,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1388 u92 92),Z2325,Z3322⟩,⟨⟨(R u71 Z746 71),Z4101,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,Z2484,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1018 u82 82) u92 92) u116 116),(R u101 Z1890 101),Z2815⟩,⟨⟨(R u65 Z415 65),Z3960,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2158,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z597 u92 92),Z4049,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1447,Z2362,Z3385⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1594,(R (R Z2616 u49 49) u59 59),Z3645⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3902,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1062,(R u101 Z1934 101),Z2862⟩,⟨⟨(R u90 Z472 90),Z3979,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1222,Z2218,Z3239⟩,⟨⟨Z653,(R Z4067 u100 100),Z653,Z653⟩,Z1508,Z2394,Z3437⟩,⟨⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1632 u64 64),Z2657,Z3716⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3925,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1104,(R u101 (R u71 Z2000 71) 101),(R Z2907 u116 116)⟩,⟨⟨Z523,(R Z3997 u126 126),Z523,Z523⟩,(R u121 Z1279 121),(R Z2274 u100 100),Z3296⟩,⟨⟨Z702,Z4085,Z702,Z702⟩,(R u90 Z1543 90),Z2435,Z3512⟩,⟨⟨Z932,Z4149,Z932,Z932⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1831,Z2791⟩,⟨⟨(R u71 Z363 71),(R Z3948 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u121 Z3029 121)⟩,⟨⟨Z573,Z4037,Z573,Z573⟩,(R Z1392 u92 92),Z2333,Z3328⟩,⟨⟨Z758,(R Z4105 u100 100),Z758,Z758⟩,Z1580,Z2541,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1022 u82 82) u92 92) u116 116),(R u101 Z1896 101),Z2830⟩,⟨⟨(R u65 Z428 65),Z3965,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1200,(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z605,Z4055,Z605,Z605⟩,Z1475,Z2373,Z3395⟩,⟨⟨Z790,Z4121,Z790,Z790⟩,Z1600,(R (R Z2642 u113 113) u116 116),Z3654⟩⟩,⟨⟨⟨Z259,Z3909,Z259,Z259⟩,(R Z1074 u69 69),(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨Z479,Z3985,Z479,Z479⟩,Z1227,Z2222,Z3247⟩,⟨⟨Z670,Z4071,Z670,Z670⟩,Z1515,Z2408,Z3446⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4137,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1641,Z2663,Z3722⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3930,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1125 u82 82),Z2025,(R u121 Z2935 121)⟩,⟨⟨Z535,Z4002,Z535,Z535⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R u37 Z2285 37),Z3300⟩,⟨⟨(R u7 Z714 7),Z4089,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨⟨Z945,Z4153,Z945,Z945⟩,Z1726,(R Z2748 u113 113),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,Z991,(R Z1843 u44 44),(R Z2803 u126 126)⟩,⟨⟨(R u71 Z367 71),Z3952,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R (R Z2139 u41 41) u44 44),(R u121 Z3039 121)⟩,⟨⟨Z579,Z4041,Z579,Z579⟩,Z1401,Z2342,Z3333⟩,⟨⟨Z769,(R Z4109 u100 100),Z769,Z769⟩,Z1584,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3616⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z1032,(R u101 (R Z1904 u69 69) 101),Z2839⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,Z1209,Z2188,(R Z3155 u126 126)⟩,⟨⟨Z629,Z4059,Z629,Z629⟩,Z1496,(R Z2380 u126 126),Z3424⟩,⟨⟨Z800,Z4125,Z800,Z800⟩,Z1604,(R Z2646 u113 113),Z3663⟩⟩,⟨⟨⟨Z266,(R Z3915 u100 100),Z266,Z266⟩,Z1080,Z1958,(R Z2885 u64 64)⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,Z1232,Z2255,Z3257⟩,⟨⟨Z681,Z4075,Z681,Z681⟩,(R u90 Z1527 90),Z2414,Z3458⟩,⟨⟨Z880,Z4141,Z880,Z880⟩,(R Z1653 u92 92),Z2667,Z3753⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3934,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z543,Z4008,Z543,Z543⟩,Z1341,(R u101 Z2307 101),Z3310⟩,⟨⟨(R u7 Z722 7),Z4093,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1559,(R (R Z2461 u44 44) u64 64),Z3534⟩,⟨⟨Z954,Z4157,Z954,Z954⟩,Z1737,Z2762,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u37 Z1880 37),Z2808⟩,⟨⟨(R u1 Z389 1),Z3956,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1191,Z2150,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4045,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1411,Z2348,Z3351⟩,⟨⟨Z774,(R Z4113 u100 100),Z774,Z774⟩,Z1589,Z2601,Z3620⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,Z1051,(R u37 Z1908 37),Z2855⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,Z1217,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z644,(R Z4063 u126 126),Z644,Z644⟩,Z1500,Z2385,Z3432⟩,⟨⟨Z805,(R Z4129 u126 126),Z805,Z805⟩,(R Z1628 u64 64),Z2653,Z3674⟩⟩,⟨⟨⟨Z293,Z3921,Z293,Z293⟩,Z1092,(R u37 (R u7 Z1974 7) 37),Z2899⟩,⟨⟨Z500,Z3993,Z500,Z500⟩,(R u121 (R u90 Z1271 90) 121),Z2265,Z3261⟩,⟨⟨Z694,(R Z4079 u100 100),Z694,Z694⟩,Z1534,Z2427,Z3501⟩,⟨⟨Z921,(R Z4145 u126 126),Z921,Z921⟩,(R Z1657 u92 92),(R u37 Z2716 37),Z3758⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3938,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2052,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2316 101),(R Z3316 u126 126)⟩,⟨⟨(R u71 Z739 71),Z4097,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,Z2470,Z3575⟩,⟨⟨Z964,Z4161,Z964,Z964⟩,Z1765,Z2768,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z4166,Z974,Z974⟩,(R Z1813 u100 100),Z2780⟩,⟨⟨(R u7 Z344 7),Z3944,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u121 Z3026 121)⟩,⟨⟨(R Z570 u44 44),Z4034,(R Z570 u44 44),(R Z570 u44 44)⟩,(R Z1389 u92 92),Z2329,Z3324⟩,⟨⟨(R u71 Z748 71),Z4102,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,Z2485,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1891 101),Z2817⟩,⟨⟨(R u65 Z422 65),Z3961,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1197,Z2161,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z598 u92 92),Z4050,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1469 u25 25) u61 61),Z2366,Z3386⟩,⟨⟨Z780,Z4118,Z780,Z780⟩,Z1595,(R (R Z2618 u49 49) u59 59),Z3651⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3905,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1067,(R u101 Z1935 101),Z2863⟩,⟨⟨Z473,Z3980,Z473,Z473⟩,Z1223,Z2219,Z3240⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,Z1509,Z2401,Z3439⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4134,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1634,Z2659,Z3718⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3926,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1117,Z2011,Z2909⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,(R u121 Z1280 121),(R Z2275 u100 100),Z3297⟩,⟨⟨Z704,Z4086,Z704,Z704⟩,(R Z1550 u126 126),Z2437,Z3514⟩,⟨⟨Z935,Z4150,Z935,Z935⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,Z980,(R Z1839 u44 44),Z2792⟩,⟨⟨(R u71 Z364 71),Z3949,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2112,(R u121 Z3036 121)⟩,⟨⟨Z574,(R Z4038 u100 100),Z574,Z574⟩,Z1393,Z2339,Z3330⟩,⟨⟨Z759,(R Z4106 u100 100),Z759,Z759⟩,Z1581,(R Z2564 u49 49),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R u101 Z1898 101),Z2833⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1201,(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,Z1481,(R Z2376 u126 126),Z3397⟩,⟨⟨Z794,Z4122,Z794,Z794⟩,Z1601,(R (R Z2643 u113 113) u116 116),Z3656⟩⟩,⟨⟨⟨Z261,Z3910,Z261,Z261⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨(R u90 Z482 90),Z3986,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1228,Z2250,Z3253⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1516,Z2409,Z3449⟩,⟨⟨Z865,(R Z4138 u126 126),Z865,Z865⟩,Z1646,Z2664,Z3724⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3931,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1127 u82 82),Z2028,(R u121 Z2937 121)⟩,⟨⟨Z538,Z4004,Z538,Z538⟩,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R u37 Z2291 37),Z3307⟩,⟨⟨(R u7 Z716 7),Z4090,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1556,(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨⟨Z947,Z4154,Z947,Z947⟩,Z1727,Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,Z992,(R Z1844 u44 44),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z368 71),Z3953,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1186,Z2145,(R u121 Z3040 121)⟩,⟨⟨Z581,Z4042,Z581,Z581⟩,Z1402,Z2343,Z3335⟩,⟨⟨Z770,(R Z4110 u100 100),Z770,Z770⟩,Z1585,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3617⟩⟩,⟨⟨⟨Z156,Z3883,Z156,Z156⟩,Z1038,Z1905,Z2841⟩,⟨⟨Z444,Z3972,Z444,Z444⟩,Z1210,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z632,Z4060,Z632,Z632⟩,Z1497,(R Z2381 u126 126),Z3425⟩,⟨⟨Z801,Z4126,Z801,Z801⟩,Z1605,Z2648,Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3916 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1087,(R u37 (R u7 Z1962 7) 37),Z2887⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,(R u121 (R u90 Z1265 90) 121),Z2259,Z3258⟩,⟨⟨Z684,Z4076,Z684,Z684⟩,Z1529,Z2415,Z3469⟩,⟨⟨(R Z889 u26 26),Z4142,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z1654 u92 92),Z2668,Z3754⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3935 u126 126),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),Z2034,(R u121 Z2944 121)⟩,⟨⟨Z544,Z4009,Z544,Z544⟩,Z1358,(R u101 Z2310 101),(R Z3311 u126 126)⟩,⟨⟨(R u7 Z723 7),Z4094,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1560,Z2464,Z3550⟩,⟨⟨Z956,Z4158,Z956,Z956⟩,Z1755,Z2764,Z3795⟩⟩⟩,⟨⟨⟨⟨Z61,Z3866,Z61,Z61⟩,Z996,(R u37 Z1885 37),Z2810⟩,⟨⟨(R u1 Z392 1),Z3957,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1193,Z2152,Z3084⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,Z1412,Z2349,Z3373⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1590,Z2604,Z3632⟩⟩,⟨⟨⟨Z161,Z3896,Z161,Z161⟩,Z1054,(R u37 Z1912 37),Z2856⟩,⟨⟨(R Z465 u26 26),Z3976,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1219,Z2200,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4064,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1502,Z2388,Z3433⟩,⟨⟨Z806,Z4130,Z806,Z806⟩,(R Z1629 u64 64),Z2654,Z3689⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3922,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1098,(R u101 (R u71 Z1988 71) 101),Z2900⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,(R u121 Z1274 121),Z2268,Z3262⟩,⟨⟨Z697,(R Z4080 u100 100),Z697,Z697⟩,(R u90 Z1537 90),Z2430,Z3508⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,(R Z1658 u92 92),(R (R Z2722 u49 49) u61 61),Z3759⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2057,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z554,Z4013,Z554,Z554⟩,(R Z1366 u59 59),(R u101 Z2317 101),Z3317⟩,⟨⟨(R u71 Z740 71),Z4098,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1565,Z2474,Z3577⟩,⟨⟨Z966,Z4162,Z966,Z966⟩,Z1773,Z2769,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z4167 u126 126),Z976,Z976⟩,(R Z1814 u100 100),Z2783⟩,⟨⟨Z360,Z3945,Z360,Z360⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨⟨(R Z571 u44 44),Z4035,(R Z571 u44 44),(R Z571 u44 44)⟩,(R Z1390 u92 92),Z2330,Z3325⟩,⟨⟨(R u71 Z749 71),(R Z4103 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,Z2486,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1020 u82 82) u92 92) u116 116),(R u101 Z1892 101),Z2824⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,(R Z2164 u122 122),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,(R (R Z1470 u25 25) u61 61),Z2368,Z3388⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1597,(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3906,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R Z1072 u69 69),(R u101 Z1936 101),Z2869⟩,⟨⟨(R u90 Z476 90),Z3982,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1225,Z2220,Z3241⟩,⟨⟨Z659,Z4069,Z659,Z659⟩,Z1510,Z2404,Z3443⟩,⟨⟨(R u65 Z849 65),Z4135,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1635,Z2660,Z3719⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3927,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1123 u82 82),Z2022,(R Z2910 u116 116)⟩,⟨⟨Z529,Z4000,Z529,Z529⟩,(R u90 Z1320 90),Z2276,Z3298⟩,⟨⟨(R u7 Z710 7),Z4087,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2439,Z3515⟩,⟨⟨Z943,(R Z4151 u126 126),Z943,Z943⟩,(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3854,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z981,(R Z1840 u44 44),Z2795⟩,⟨⟨(R u71 Z365 71),Z3950,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2117,(R u121 Z3037 121)⟩,⟨⟨Z576,Z4039,Z576,Z576⟩,Z1399,Z2340,Z3331⟩,⟨⟨Z764,(R Z4107 u100 100),Z764,Z764⟩,Z1582,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1025,(R u101 Z1899 101),Z2834⟩,⟨⟨Z436,(R Z3968 u100 100),Z436,Z436⟩,Z1202,(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R Z621 u5 5),Z4057,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1494,(R Z2378 u126 126),Z3410⟩,⟨⟨Z796,Z4123,Z796,Z796⟩,Z1602,(R (R Z2644 u113 113) u116 116),Z3658⟩⟩,⟨⟨⟨Z263,Z3913,Z263,Z263⟩,Z1076,(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z3987 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1229,Z2252,Z3255⟩,⟨⟨Z675,Z4073,Z675,Z675⟩,Z1520,Z2411,Z3451⟩,⟨⟨Z876,Z4139,Z876,Z876⟩,Z1647,Z2665,Z3735⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3932,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1128 u82 82),Z2029,(R u121 Z2938 121)⟩,⟨⟨Z540,(R Z4005 u100 100),Z540,Z540⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨(R u7 Z719 7),Z4091,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1557,(R Z2459 u64 64),Z3527⟩,⟨⟨Z948,Z4155,Z948,Z948⟩,Z1730,Z2755,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,Z993,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,Z2147,(R u121 Z3041 121)⟩,⟨⟨Z583,Z4043,Z583,Z583⟩,Z1403,Z2344,Z3339⟩,⟨⟨Z771,(R Z4111 u100 100),Z771,Z771⟩,Z1586,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3618⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,(R Z1046 u5 5),(R u37 Z1906 37),Z2843⟩,⟨⟨Z451,Z3973,Z451,Z451⟩,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3211⟩,⟨⟨Z635,Z4061,Z635,Z635⟩,Z1498,Z2382,Z3427⟩,⟨⟨Z803,Z4127,Z803,Z803⟩,Z1606,Z2650,Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3918,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1089,(R u37 (R u7 Z1971 7) 37),Z2888⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,(R u121 (R u90 Z1268 90) 121),Z2261,Z3259⟩,⟨⟨Z690,(R Z4077 u126 126),Z690,Z690⟩,(R u90 Z1531 90),Z2418,Z3477⟩,⟨⟨Z917,Z4143,Z917,Z917⟩,(R Z1655 u92 92),(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3936 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),Z2035,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z545,Z4010,Z545,Z545⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2311 101),(R Z3313 u126 126)⟩,⟨⟨(R u71 Z733 71),Z4095,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1562,Z2465,Z3572⟩,⟨⟨Z958,Z4159,Z958,Z958⟩,(R (R Z1760 u66 66) u100 100),Z2766,Z3805⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1002,(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨(R u1 Z398 1),(R Z3958 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1194,Z2154,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z595 u92 92),Z4047,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1413,Z2356,Z3382⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1591,Z2613,Z3635⟩⟩,⟨⟨⟨Z164,Z3898,Z164,Z164⟩,Z1056,Z1931,Z2858⟩,⟨⟨(R u90 Z469 90),Z3977,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1220,Z2205,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4065,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1503,Z2389,Z3434⟩,⟨⟨Z811,Z4131,Z811,Z811⟩,(R Z1630 u64 64),Z2655,Z3707⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3923,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1100,(R u101 (R u71 Z1997 71) 101),Z2901⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,(R u121 Z1276 121),(R Z2270 u100 100),Z3263⟩,⟨⟨Z700,Z4082,Z700,Z700⟩,(R u90 Z1538 90),Z2432,Z3509⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3760⟩⟩,⟨⟨⟨Z334,Z3940,Z334,Z334⟩,(R u71 Z1163 71),(R Z2059 u100 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z567,Z4014,Z567,Z567⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2320 101),Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4099 u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,Z2482,Z3578⟩,⟨⟨Z968,(R Z4163 u126 126),Z968,Z968⟩,Z1787,Z2771,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
