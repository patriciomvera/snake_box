import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2432843 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 286725) (lf 286725)) (lf 10994736881380318609451) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 112711552868493) (lf 16644276252) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 105181121517887267174711324) (lf 17114718431)) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55531042086981) (lf 128108474179749) (lf 3326251)) (node (node (lf 8338730055520019054755) (lf 17047683198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832738501) (lf 68726792478765) (lf 3178845))) (node (node (node (lf 4630618117) (lf 14227767303) (lf 4630618117) (lf 4630618117)) (lf 90673421184014633310388236) (lf 119311441764553) (lf 17114783975)) (node (node (lf 1140957193) (lf 16644374568) (lf 1140957193) (lf 1140957193)) (lf 2039961) (lf 53332690034775) (lf 3285391)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 8412670172895966150788) (lf 131407277777095) (lf 3506487)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 130307497500845) (lf 3391845))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 1794139) (lf 8523833451)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 4094124077) (lf 53332555735073) (lf 3293455)) (node (node (lf 2214846487) (lf 2031695) (lf 2214846487) (lf 2214846487)) (lf 99135754491495030974873608) (lf 7047258185) (lf 3342661)) (node (lf 56628540203047) (lf 5839151123) (lf 140203773485231) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 138548666662936) (lf 110512261111941) (lf 110512261111941)) (lf 450611) (lf 9224371956933029675162) (lf 1711436586065559612)) (node (node (lf 10182981046451145162756) (lf 12482895930) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 11732412989545260630046) (lf 7181459491) (lf 3522847)) (node (node (lf 53328528777233) (lf 16644751446) (lf 53328528777233) (lf 53328528777233)) (lf 1794253) (lf 7315742763) (lf 3440973)) (node (lf 57727649128487) (lf 990910679573217476) (lf 1007735) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 9076798001593970114710) (lf 1126035161941164210)) (node (node (lf 918828891648401540) (lf 100066832859176) (lf 918828891648401540) (lf 918828891648401540)) (lf 65425170161703) (lf 121510733455517) (lf 2089209)) (node (node (lf 1677910025) (lf 15302418532) (lf 1677910025) (lf 1677910025)) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3178801)) (node (lf 55528088969251) (lf 14832738445) (lf 8389501005) (lf 3318163))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (lf 130303739125925) (lf 136903762043081) (lf 16577781943)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 94905178124558541550665770) (lf 69825498701855) (lf 3449251)) (node (node (lf 120409073868947) (lf 16644636744) (lf 120409073868947) (lf 120409073868947)) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 3440955)) (node (lf 95119098552453) (lf 53331750363153) (lf 1067481769849749676) (lf 3539301))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 6376087635) (lf 16980599019)) (node (node (lf 945853788618670227) (lf 13893025846) (lf 945853788618670227) (lf 945853788618670227)) (lf 68723570860061) (lf 12986944728738332016672) (lf 3211543)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 119310502125765) (lf 136904835916005) (lf 3342663)) (node (lf 127005338443943) (lf 14295916691) (lf 1144045712428351662) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 100066027552796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959873587) (lf 53332555816989) (lf 16980484317)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 680003) (lf 15369789603) (lf 3178789)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 1925339) (lf 16040960235) (lf 3375445)) (node (lf 10920940892388331929608) (lf 120960776315076) (lf 1007699) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 53332287348809) (lf 8523800631)) (node (node (lf 1302673) (lf 109962437656616) (lf 1302673) (lf 1302673)) (lf 11437512780695877238806) (lf 123709890863261) (lf 2040033)) (node (node (lf 14563877015) (lf 2031811) (lf 14563877015) (lf 14563877015)) (lf 117111478853765) (lf 61029808365639) (lf 3424565)) (node (lf 24741763391493) (lf 663631) (lf 68726792429613) (lf 3440993))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 129753983303844) (lf 136904298930389) (lf 2040041)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (lf 102816351084699) (lf 105785658223678075989245982) (lf 3211529)) (node (node (lf 4093911069) (lf 14228774996) (lf 4093911069) (lf 4093911069)) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 3244349)) (node (lf 774711505958748292) (lf 1008921229322191048) (lf 7449960551) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 10201194520) (lf 22541666230281) (lf 22541666230281)) (lf 3288719405) (lf 14832853203) (lf 17114816731)) (node (node (lf 696339) (lf 125356540198966) (lf 696339) (lf 696339)) (lf 11658900734477227884572) (lf 15101305041) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 125358553464916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7969930299079227113608) (lf 136904835915945) (lf 3490121)) (node (lf 127005875364007) (lf 1744981) (lf 7449747505) (lf 3391859))) (node (node (node (lf 7379454317793767399558) (lf 109961632350236) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12550856883) (lf 68725987057749) (lf 14093884496544902529118)) (node (node (lf 47832447049751) (lf 138550948364346) (lf 47832447049751) (lf 47832447049751)) (lf 1728707) (lf 1876069) (lf 3375401)) (node (node (lf 6644097059) (lf 126459138850916) (lf 6644097059) (lf 6644097059)) (lf 6241755205) (lf 16846282987) (lf 3359063)) (node (lf 1044928033423917192) (lf 103367511432038939215151174) (lf 679987) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 53332287332377) (lf 17114800375)) (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 1499289) (lf 139103053652125) (lf 3195139)) (node (node (lf 10404368998033204142098) (lf 17047249022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907840311429) (lf 108203214782563847118798886) (lf 3359031)) (node (lf 55528088969221) (lf 1712335) (lf 130307900350637) (lf 3539297))) (node (node (node (lf 73735) (lf 16912449543) (lf 73735) (lf 73735)) (lf 1433647) (lf 136903762026649) (lf 8523849851)) (node (node (lf 1204243) (lf 16644407340) (lf 1204243) (lf 1204243)) (lf 137451504287898) (lf 8265145767599913156766) (lf 3162383)) (node (node (lf 14765236378) (lf 15034081376) (lf 14765236378) (lf 14765236378)) (lf 40136939708425) (lf 57731273498665) (lf 3547567)) (node (lf 30239724216359) (lf 5839167571) (lf 8523735087) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288702993) (lf 16846151899) (lf 9372081034554964132026)) (node (node (lf 696345) (lf 139650191573046) (lf 696345) (lf 696345)) (lf 69823216705583) (lf 7181475939) (lf 3195163)) (node (node (lf 122056462254230) (lf 139652204838996) (lf 122056462254230) (lf 122056462254230)) (lf 8560262142083443753096) (lf 128108474212521) (lf 3244363)) (node (lf 26940786663461) (lf 12544200349672429731908) (lf 1657385143260479536) (lf 3449251))) (node (node (node (lf 9887797112474236461060) (lf 117658213859356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550824083) (lf 68725718556749) (lf 14093884494345342271550)) (node (node (lf 118209782161559) (lf 1695811) (lf 118209782161559) (lf 118209782161559)) (lf 55530505183301) (lf 13134550210374361710628) (lf 3506473)) (node (node (lf 12013838499) (lf 16644882534) (lf 12013838499) (lf 12013838499)) (lf 100344827939109294114897932) (lf 7315742821) (lf 3490135)) (node (lf 58827831877675) (lf 119311441748167) (lf 2023635) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318601250) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 34638307680295) (lf 123709890978005) (lf 1148555360443678942)) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 55531042021381) (lf 130307497435301) (lf 3440941)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 15906480325) (lf 8389501029) (lf 3277149))) (node (node (node (lf 303109) (lf 14228185172) (lf 303109) (lf 303109)) (lf 90673421238057828838834188) (lf 136903762043093) (lf 17114783959)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 136351657033880) (lf 69825498701915) (lf 3293443)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (lf 1630279) (lf 131407277777063) (lf 3522871)) (node (lf 95119098552483) (lf 5436448841) (lf 139104127393965) (lf 3424613))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 6376104027) (lf 8523833435)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 4094124061) (lf 12986944728738600517712) (lf 3326223)) (node (node (lf 4228128799) (lf 2031823) (lf 4228128799) (lf 4228128799)) (lf 99135754527523827993837576) (lf 7047258153) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 102157552558725185994768402) (lf 140203773452463) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 483379) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3178785)) (node (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 1925325) (lf 7449960547) (lf 3227987)) (node (lf 57727112241161) (lf 120960776315090) (lf 974947) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 12214255623) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 1777753) (lf 2023543)) (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (lf 11437260579116744491030) (lf 139103053766813) (lf 2089185)) (node (node (lf 2214797321) (lf 15435874371) (lf 2214797321) (lf 2214797321)) (lf 117111747322053) (lf 1062975421309026468) (lf 3211569)) (node (lf 3020202019) (lf 15906480269) (lf 8389500973) (lf 3342687))) (node (node (node (lf 11074084997) (lf 15033491552) (lf 11074084997) (lf 11074084997)) (lf 130303739125901) (lf 119311441666201) (lf 16577650871)) (node (node (lf 5436088337) (lf 11543273516) (lf 5436088337) (lf 5436088337)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3482023)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 98531217821735768159698950) (lf 9076870068535266394278) (lf 3506491)) (node (lf 125905692598437) (lf 5436416017) (lf 1135037413930401964) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 6376087579) (lf 16980599003)) (node (node (lf 204819) (lf 116560447045686) (lf 204819) (lf 204819)) (lf 4094009373) (lf 12986944727638820388896) (lf 3277079)) (node (node (lf 4228112407) (lf 17047347326) (lf 4228112407) (lf 4228112407)) (lf 128107668906183) (lf 128108608659657) (lf 3375433)) (node (lf 100617059360931) (lf 14698602707) (lf 7449976913) (lf 3506545))) (node (node (node (lf 7379382255801213173892) (lf 102265050841116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3691405347) (lf 68725718605909) (lf 139105000063196)) (node (node (lf 47830836387863) (lf 125356808634426) (lf 47830836387863) (lf 47830836387863)) (lf 811075) (lf 15772475619) (lf 3211559)) (node (node (lf 2617548835) (lf 16644833376) (lf 2617548835) (lf 2617548835)) (lf 1053962173398220994) (lf 15906726115) (lf 3391829)) (node (lf 10920940892388331913224) (lf 1761367) (lf 1007667) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 53332287348761) (lf 7986798679)) (node (node (lf 1433745) (lf 11274936360) (lf 1433745) (lf 1433745)) (lf 11437512784544503480342) (lf 139103053717709) (lf 139654890193120)) (node (node (lf 118757524684936) (lf 16912449603) (lf 118757524684936) (lf 118757524684936)) (lf 125907571875973) (lf 61029808136231) (lf 3473717)) (node (lf 55528357437477) (lf 647239) (lf 59930162339885) (lf 3473761))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (lf 129753983303820) (lf 123709622493337) (lf 2040025)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (lf 138001260044443) (lf 140202699612375) (lf 3227913)) (node (node (lf 6241624093) (lf 14362001487) (lf 6241624093) (lf 6241624093)) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 3326269)) (node (lf 1368103) (lf 941365585509941392) (lf 8523735147) (lf 3506535))) (node (node (node (lf 40133852274697) (lf 13892780056) (lf 40133852274697) (lf 40133852274697)) (lf 3288719401) (lf 16846135515) (lf 17114816699)) (node (node (lf 237593) (lf 126456051843126) (lf 237593) (lf 237593)) (lf 34638576148527) (lf 1013431976714764496) (lf 3473689)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 8560226109437932765320) (lf 128108608430249) (lf 3539273)) (node (lf 6715398561535624495238) (lf 5704933445) (lf 7315726417) (lf 3424627))) (node (node (node (lf 1155085) (lf 10469629980) (lf 1155085) (lf 1155085)) (lf 12282388643) (lf 68725987057741) (lf 14093884496544902529086)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1859779) (lf 57731139264549) (lf 3408169)) (node (node (lf 87650737709102135901454371) (lf 16644866148) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7315497029) (lf 16040943787) (lf 3408215)) (node (lf 1400875) (lf 103367511432038939215151126) (lf 13651140118577370775602) (lf 3441023)))) (node (node (node (node (lf 872488965) (lf 1695751) (lf 872488965) (lf 872488965)) (lf 33538393350187) (lf 48933972287513) (lf 16712130791)) (node (node (lf 1695919) (lf 123156577386536) (lf 1695919) (lf 1695919)) (lf 2039991) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 87421711769747) (lf 13422420040) (lf 87421711769747) (lf 87421711769747)) (lf 125908377182341) (lf 108203214755541699262988326) (lf 3408183)) (node (lf 3020201989) (lf 1695943) (lf 139104127639725) (lf 3309923))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (lf 3288719399) (lf 123709622395033) (lf 8389615723)) (node (node (lf 188435) (lf 138550008840236) (lf 188435) (lf 188435)) (lf 137451504222362) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 120956816408716) (lf 15302516836) (lf 120956816408716) (lf 120956816408716)) (lf 48933166948361) (lf 7047274569) (lf 3178821)) (node (lf 56628003282983) (lf 6107603027) (lf 110621361574202983892762670) (lf 3211631))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 3288670225) (lf 14967070875) (lf 2072701)) (node (node (lf 237573) (lf 12482797626) (lf 237573) (lf 237573)) (lf 69823216705567) (lf 6778806307) (lf 3244315)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 876621) (lf 1117020816129196200) (lf 3260747)) (node (lf 22542605918217) (lf 119311307530437) (lf 1657385143260282928) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 837769598262853778) (lf 68725718556701) (lf 115457101795695841518534718)) (node (node (lf 118209782145171) (lf 14227767363) (lf 118209782145171) (lf 118209782145171)) (lf 55531042054213) (lf 13134568224772871192612) (lf 3522857)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 14027432133) (lf 8389501035) (lf 3539287)) (node (lf 58827831861283) (lf 122610110881991) (lf 2023603) (lf 10200743943))))) (node (node (node (node (node (lf 1106053) (lf 11275395112) (lf 1106053) (lf 1106053)) (lf 96218878664867) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 34638307680279) (lf 123709890977949) (lf 17114833145)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3457325)) (node (lf 24741763391523) (lf 13758931085) (lf 7315693645) (lf 3211615))) (node (node (node (lf 565253) (lf 14362001415) (lf 565253) (lf 565253)) (lf 90673421238059478307602444) (lf 119311441764505) (lf 17114783927)) (node (node (lf 3288473609) (lf 139649252048936) (lf 3288473609) (lf 3288473609)) (lf 1531963) (lf 69825498701911) (lf 3326211)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 56630687899719) (lf 128108608413863) (lf 3359035)) (node (lf 125905424130211) (lf 6510223437) (lf 1135037413930598604) (lf 3457381))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 6241869907) (lf 8523833403)) (node (node (lf 12013723795) (lf 109963377180726) (lf 12013723795) (lf 12013723795)) (lf 8389107771) (lf 12986944728738600517664) (lf 3490065)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 99135754527527676485877768) (lf 57731139051561) (lf 3227975)) (node (lf 88859811120685952352403462) (lf 14430150867) (lf 1076488969238724782) (lf 3441009))) (node (node (node (lf 110512261177481) (lf 92369446043676) (lf 110512261177481) (lf 110512261177481)) (lf 417827) (lf 53332555817045) (lf 16980599021)) (node (node (lf 30238247673875) (lf 116560715481146) (lf 30238247673875) (lf 30238247673875)) (lf 565315) (lf 15504023779) (lf 3244321)) (node (node (lf 10625473221738958618640) (lf 139652339056726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1794243) (lf 7449960491) (lf 3277139)) (node (lf 10920940892388331929636) (lf 118761551708356) (lf 974899) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 53332287348821) (lf 8523800679)) (node (node (lf 9961593105864873607174) (lf 11274838056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512784544503578662) (lf 139103322218709) (lf 2072825)) (node (node (lf 10330573015638421454856) (lf 15436636262) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 125907840344261) (lf 1062977070777794724) (lf 3375413)) (node (lf 6778298403) (lf 8707854109071898083468) (lf 7315497005) (lf 3375457))) (node (node (node (lf 13221568645) (lf 15301640199) (lf 13221568645) (lf 13221568645)) (lf 130303739076749) (lf 136903762043033) (lf 2040055)) (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (lf 94905178115550791936065562) (lf 69825364418591) (lf 3547567)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 127008023060679) (lf 8781695141208057757862) (lf 3522875)) (node (lf 125905424130181) (lf 6510223377) (lf 1135037413527748780) (lf 3408231))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 104576584825608357357961242) (lf 16980598971)) (node (node (lf 5704458259) (lf 117659958689846) (lf 5704458259) (lf 5704458259)) (lf 8389107757) (lf 15101321437) (lf 3375385)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 128107668906181) (lf 128108608659625) (lf 3408201)) (node (lf 127005338427555) (lf 14430134419) (lf 7449976881) (lf 3539313))) (node (node (node (lf 7379454313395251101828) (lf 10469531676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691405331) (lf 68725718605853) (lf 2089087)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 1614019) (lf 15504007331) (lf 3227943)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 1679437) (lf 16846266603) (lf 3424597)) (node (lf 11342766217) (lf 52232775720983) (lf 811091) (lf 3359103)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 48934106505241) (lf 7986798647)) (node (node (lf 1302663) (lf 13892911144) (lf 1302663) (lf 1302663)) (lf 1107986125593821334) (lf 121510330736797) (lf 3162371)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 65427854647335) (lf 3506485)) (node (lf 2751766533) (lf 778319) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 882795696314450053) (lf 2031623) (lf 882795696314450053) (lf 882795696314450053)) (lf 1062944631225090188) (lf 136903762026697) (lf 16712016089)) (node (node (lf 14026940553) (lf 125355869110316) (lf 14026940553) (lf 14026940553)) (lf 102816283967642) (lf 140202699579551) (lf 3178765)) (node (node (lf 121506572230797) (lf 14362992726) (lf 121506572230797) (lf 121506572230797)) (lf 1646665) (lf 1908841) (lf 3277119)) (node (lf 30239321546787) (lf 1008921229322190992) (lf 8523735143) (lf 3539303))) (node (node (node (lf 40134926016521) (lf 116558433779736) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 14832853147) (lf 16846250171)) (node (node (lf 204805) (lf 16644489270) (lf 204805) (lf 204805)) (lf 34638576148511) (lf 1859683) (lf 3490073)) (node (node (lf 14966579355) (lf 16644735060) (lf 14966579355) (lf 14966579355)) (lf 8560262138234951729288) (lf 136904835899593) (lf 3162443)) (node (lf 8486285992611741450374) (lf 5973385285) (lf 7315529777) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 13892812828) (lf 42334217805837) (lf 42334217805837)) (lf 12282388627) (lf 53332555702301) (lf 14093884496544902398014)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 1613893) (lf 13134568226422340206660) (lf 3424553)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (lf 5167947789) (lf 9224444023324234498218) (lf 3424599)) (node (lf 32438747504683) (lf 103367511405016791359471638) (lf 2056439) (lf 3473791)))) (node (node (node (node (lf 73733) (lf 1105999) (lf 73733) (lf 73733)) (lf 59927477755949) (lf 53332287234073) (lf 16712130775)) (node (node (lf 927837191354318982) (lf 125355600674856) (lf 927837191354318982) (lf 927837191354318982)) (lf 1384601) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 102815008792731) (lf 13893173320) (lf 102815008792731) (lf 102815008792731)) (lf 7822338331541218279556) (lf 108203214782563847118569510) (lf 3424567)) (node (lf 6778363941) (lf 1827023) (lf 139104127590605) (lf 3342691))) (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (lf 4228259887) (lf 136903761928345) (lf 8389615707)) (node (node (lf 221203) (lf 139649520484396) (lf 221203) (lf 221203)) (lf 1126002723126591642) (lf 1843297) (lf 3244303)) (node (node (lf 120956816408716) (lf 15435874383) (lf 120956816408716) (lf 120956816408716)) (lf 99135754527527676485877828) (lf 7047274537) (lf 3195205)) (node (lf 56628540153895) (lf 5704933395) (lf 140203773485287) (lf 3244399))) (node (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 11215841098488869093392) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 696349) (lf 13087752250) (lf 696349) (lf 696349)) (lf 69823216672815) (lf 7181492323) (lf 3277083)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 12175328519692063703106) (lf 1117020815994978472) (lf 3293515)) (node (lf 57727112241189) (lf 121510330785989) (lf 1657385142991847472) (lf 3219847))) (node (node (node (lf 95117487743109) (lf 125354795368476) (lf 95117487743109) (lf 95117487743109)) (lf 499749) (lf 68725718491165) (lf 17114816751)) (node (node (lf 118209782210711) (lf 14228676692) (lf 118209782210711) (lf 118209782210711)) (lf 46734143692805) (lf 13134568226422339960868) (lf 3195179)) (node (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (lf 14832771277) (lf 7315742765) (lf 3359067)) (node (lf 10994520702001000833058) (lf 122609976533143) (lf 2056419) (lf 10201653272))))) (node (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 112711552966797) (lf 94569274638376) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 139103053766869) (lf 2089213)) (node (node (lf 2214797335) (lf 15301640259) (lf 2214797335) (lf 2214797335)) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3522861)) (node (lf 2751766563) (lf 15906611405) (lf 7315693613) (lf 3277151))) (node (node (node (lf 4630814725) (lf 14362402902) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 136904298930391) (lf 16577781975)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 34638710399019) (lf 53332690001951) (lf 3350935)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 98530627489893313900199942) (lf 131407143297191) (lf 3391803)) (node (lf 125905692565667) (lf 6510223433) (lf 1135037413930598572) (lf 3506533))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 6241869851) (lf 17114833147)) (node (node (lf 12013756563) (lf 12214460470) (lf 12013756563) (lf 12013756563)) (lf 68723570860077) (lf 12986944728738600452128) (lf 3178773)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 99135754527527676485861384) (lf 7047028777) (lf 3293511)) (node (lf 127004935774371) (lf 14698586323) (lf 1144045712696787118) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 94568469331996) (lf 110512261243017) (lf 110512261243017)) (lf 417811) (lf 68725987057755) (lf 139105067180253)) (node (node (lf 47830433718291) (lf 117660227125306) (lf 47830433718291) (lf 47830433718291)) (lf 581699) (lf 15772459235) (lf 3359011)) (node (node (lf 10625756950164884652048) (lf 125359358771296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1925315) (lf 109412288176133265261609002) (lf 3342675)) (node (lf 10920940888539839889416) (lf 120960574963908) (lf 1007715) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 12482723847) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 48934106603545) (lf 8523800663)) (node (node (lf 1187975) (lf 13087604776) (lf 1187975) (lf 1187975)) (lf 11437512784544503578646) (lf 123709890928797) (lf 2072801)) (node (node (lf 10268893321) (lf 2031683) (lf 10268893321) (lf 10268893321)) (lf 125908377215173) (lf 1892455) (lf 3391797)) (node (lf 3020234789) (lf 1695823) (lf 68726792429645) (lf 3408225))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 95119165653132) (lf 123709622493385) (lf 16712016089)) (node (node (lf 82209907429036952849055752) (lf 116559775957036) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124557991190806554) (lf 105784551419033653416149022) (lf 3178761)) (node (node (lf 2214830107) (lf 14227767375) (lf 2214830107) (lf 2214830107)) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 3178813)) (node (lf 125905692565637) (lf 123709085556937) (lf 1957999) (lf 3424615))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 130853629149350) (lf 14967087323) (lf 17114816747)) (node (node (lf 237587) (lf 123157516910646) (lf 237587) (lf 237587)) (lf 8389107741) (lf 15101305049) (lf 3408153)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 8560262142083443769540) (lf 136904835915977) (lf 3424585)) (node (lf 127005875298467) (lf 14698569875) (lf 7449944145) (lf 3359091))) (node (node (node (lf 7379454317793297612932) (lf 13087506460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3959840803) (lf 53332555767885) (lf 69827243663423)) (node (node (lf 47832446984211) (lf 16644522042) (lf 47832446984211) (lf 47832446984211)) (lf 1630403) (lf 15772442787) (lf 3309863)) (node (node (lf 2886000675) (lf 139653010145376) (lf 2886000675) (lf 2886000675)) (lf 5436448837) (lf 15906726059) (lf 3473749)) (node (lf 15637749925) (lf 48934106488855) (lf 811059) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 53332287332425) (lf 7986667575)) (node (node (lf 1433735) (lf 116559507521576) (lf 1433735) (lf 1433735)) (lf 1499305) (lf 139103053717661) (lf 3187075)) (node (node (lf 50031738740763) (lf 17046683715) (lf 50031738740763) (lf 50031738740763)) (lf 117111747289221) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 6778331173) (lf 909391) (lf 139104127639781) (lf 3514795))) (node (node (node (lf 1105927) (lf 2031751) (lf 1105927) (lf 1105927)) (lf 129753983254668) (lf 119311307448473) (lf 2056315)) (node (node (lf 114358941221000) (lf 126455380754476) (lf 114358941221000) (lf 114358941221000)) (lf 137451504287914) (lf 9371954918371161194702) (lf 3244301)) (node (node (lf 10537353356) (lf 15033172047) (lf 10537353356) (lf 10537353356)) (lf 44535120453701) (lf 7047274597) (lf 3350935)) (node (lf 56627600613411) (lf 1728595) (lf 7449927727) (lf 3359083))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 14967070931) (lf 16846119099)) (node (node (lf 5704458245) (lf 138550679928886) (lf 5704458245) (lf 5704458245)) (lf 69823216705591) (lf 6913040483) (lf 3522841)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 8560262142083443769480) (lf 136904835899561) (lf 3195211)) (node (lf 1384489) (lf 6241820741) (lf 1657385143260479568) (lf 3252619))) (node (node (node (lf 9887652997286160605188) (lf 116558702215196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12550824099) (lf 68725987057693) (lf 14093884496544365527102)) (node (node (lf 118208171548823) (lf 13423370312) (lf 118208171548823) (lf 118208171548823)) (lf 46734412161093) (lf 13134568226422340206628) (lf 3457321)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 7315628109) (lf 1941613) (lf 3473751)) (node (lf 32438613270563) (lf 103367511432038939215052822) (lf 2023651) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651620) (lf 123709622509781) (lf 16712130743)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 2039977) (lf 1826911) (lf 3260675)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 8412634141899923931268) (lf 135805726957799) (lf 3473719)) (node (lf 6778298373) (lf 1958095) (lf 139104127590573) (lf 3375461))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 7449485359) (lf 9150593986187843141784) (lf 8389615675)) (node (node (lf 679955) (lf 102266795671606) (lf 679955) (lf 679955)) (lf 1126002723126591642) (lf 53332689952801) (lf 3260687)) (node (node (lf 14765236364) (lf 15436734566) (lf 14765236364) (lf 14765236364)) (lf 99135164195684672269221896) (lf 57731273269289) (lf 3227973)) (node (lf 56628540137507) (lf 6107619411) (lf 131407411994799) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 16644243480) (lf 110511187370117) (lf 110511187370117)) (lf 1466419) (lf 16846119067) (lf 1711436586065690684)) (node (node (lf 696325) (lf 109963645616186) (lf 696325) (lf 696325)) (lf 69823216672799) (lf 6913024035) (lf 3326235)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 1679555) (lf 1925227) (lf 3342667)) (node (lf 26940786663433) (lf 121510599237829) (lf 1657384043480219696) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 169328817618980) (lf 105180088500219139439820828) (lf 17114816735)) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 55530236715013) (lf 130307766132933) (lf 3309867)) (node (node (lf 12013887651) (lf 16913465468) (lf 12013887651) (lf 12013887651)) (lf 15906513101) (lf 68726792478821) (lf 3391835)) (node (lf 10994736874783114616866) (lf 9076798002144061571270) (lf 2056403) (lf 10469212167))))))
set_option maxRecDepth 524288 in
private def p2432843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc1184b11837a079a587c5d70bbe16cc12d89e2961b08341184b0b893e1a0a584c7e50cbd1cb639c872c960f0aac38687258fde1c92374c4e903011a562f784f68343000c0d086950fb61ba24dcc7ef13711e7600184e30d4a1cdc3ce4b0584160ada581c655056d1b6e10681808d370464001869b0db52c061c3838904652bfe0218045107e189414a4afd84e22bee32a820f056d2be616782c510d512b625684ab13c52bde1e983d88dc71b8c046433789860cdc1f84165811a0594371c6b90fb61b8a57ac5af0bb9101e0de85b50a39100620085f9080d2bce31c866095e3189c196840695df038c024811295db094c12d82e385c61b1e363808c8d7f1efc35f42bb875a096c2ee42b58576180415a4aeb832e22d2574c26114d9289622a8ae7026e020c5124ae788a6115415c4ae591d223cc25288e686430bb41904ae38dee07921e9c5ed07a613e2570c0f508051c4631c871088a3114422783fe95bf0e041be834e95bb06740c7889c95b709844d94ad98cc217a41ec4ad787720fd256ac369093529361d385de931b139429448dd8ca623744c647118e2229343304ad381c6127c2014ad18ae60852567c1a3041608ba566c20b03012b2e090813895930efc25083f0958f18e433a4ac580fe04fa561c7db0d2a000a39fc7d70e7d2b0606c80dd02c91ace3eb86b2957f188427686088eeb1314354c6a90ee92af62028407079612ea55dc3e707d20f1421f4ab98c7e2ade23b86608ebf1d7c1ae4ab5878a0f92559c1970a8607aa542c4d70a7229a454284f6956309841484aaf878a10841f14aad890e1182555c3a9068928661628a189553180c2994aa78f4a13da552c4dd09be264a551c2610e692a8607480e5133d283624f84088def283437b4a9f8cbe2a764ec85de953703b430b828e8aaf155c284470984ba1c240464a998f4a13d250bc65d0f4b285c3d24a87883a2a1a36bc5830cbd1b463ec86d08d5b1ab436b46bb8d76023254bc70f0e992a561928a9389ae145a548c863151f0a844c04a8d82aa04aa355c6ab0ded2a2e07a80c88deb1f6437a4a89870a142a543c3a709951d663ac835c950b1e843794a8385f6150427e46478c8e2a06346898094ff0a844314a7d8a9a141a53dc087027d1e0e18a850a832306440f5475b8f061a861ae86a10eb529e6043823694ef06e4169828c94eb17fc185842107c11b563cb86d494e70b045394235841e08d2539c263136529c62a383a7068929be2728627065a152c2974a6d8c2a06f41464a6b89ee179c32f4a698a7206f40f24a67837a14fc0f34a63890e298a3b8c7ef0ee1299613882b88e6b0b3413f46c78d7e1efc39a40e18006038434a87db0d8d298e1e383e694c31394187854b0a11297e0d6831b0a1129760c1827e94b7269c5284a59878e0f8252bc7190fbd1d5627385048d2f1a5c3aa835c94ab135c27b4a53875a177a528c6390cbd293e4d3865e949b1f643f24a4b8ad2171c12582b69493055422d84ba8cf30ee41f946778cf2178433b4a478c8a0aa2522c5e50bd619d2521c99b04fd29060cb8972947f1f943b6c7d90ed928f630882d7051d28ee10382b694730c3c2824a378b6a175a51ac32d08111d5e3ab835c946722fc16088a69463082c15e4a2f892e28b61e283e29457193432989829453129433a4a27886e044a225c60307c5111e2258447098d279e23884ca8f57279c3d54a2584f209dc00b4a2389ca1412510c59f0a0d287e505835506ae0c341da4a1d865a189c2024a1b8c72164432f4a198c7e1982509c61b0c3a0cca500ca13140128261128a090cbd285e3e487e6942b0c3c2844a1386ae0d5418583b49423005c507c2ed05de0d52506c6ab0e25282e1cc839b06ad28263f387058f921c12503c5df09fa28163e187a18fc61e82501c3c707c528061ab835506f60c82354c6a90f2127fe30183e493bb0a744fe46d98d921f7436c476b93ba1daa4fec29f10bd27e64fc88428dfb1f7437e48fd91fa005a4fdc29d13f30a8445049f7904624c404e49f5887a10dc4aa47a38fb21e8a4f9c8dd1022005a4f8c43d085625824f7c67113db1fb43c649eb852227a638c86f093cf1fbc3e049e585ae19d24f1c08d06ba1aec3ee875693c30bd41f243db8c060f6c284448d891a0f8a3cac7970f29277e26287e18fc227763f1878e93b70f1420249d9934a1f0a4ebc5d90ce227563f687c08f5f1f643d747238d5a1c8a4e9c79f0fdb1fbc3f649d18f5e1f643f949cf8c9a18224e6c153018603fa4e5c4a50989272624b866a938f1fcc38ec7d90e392716346892a93871fcc4e0c7d90ee926fe0de85188e2f1ab438b49bd878a0ffa3e7c5f30cc21f3c3f787de93770f241f149b98f9e17ca4dbc6150a3217bc14849b580fe08da361c7490d4f023435386c29367063c13f49b1859a26be0ce827e935b0a7c44849ab832e09fa4d4c42d1241269e4c887e4842f08dc1198177042d26963f187e0879f0f3c30449a38f3e26863f787aa8e331fbc38c499f8006023434c87dd0d751a76001869b8d3a1a6a4cec4f713371c4c4ccc7c90f49265e02481f0932b1f8c3b5499380060d7434d87d70eb126463548710931f18fc32f470f8fc61c3a384c6b90fb61c224c6c64f0ca20daa1b3c367002d262e30b80ed08260fd24c4c1c10b6e14624c3c3f30be20a3a4c2c30f07c1) (q (ReplayFast.packedGroup 6 0x7a25cec1c503d10e36043838c97370b5414747bb8f7616ea5ccc947002a002c00987b68fa724c43e94b9784aa07aa5cac2df05ba1aea5c9c18909ed2e460b084ca9687177c5a183ad0d75007e0f2801f03d12e3e5c0826911812e3623284c497170bc4179860897130e9423784c2970f1a643754b4b8c4e152c5a54b858b3e19aa057c163015d11361dd846509461132371c143028a19d20b3c6e302cd2e0e1cb83950ce12e0617482eb137102be028825b075a02ba5b6c64509522db25a1c5df0bb20e945a14b7f8c8a0b645bec5b90ce52dee2d7852a96f312a45564b778536235a5bac6ed03892dce2da860d0ce12dc62bc84d909ed2dbe2d985790bb12db616d867496d70c342a5850493af14f42da89d696d313dc0f284d5036614aa5b3c6490b2e19aa3e9c00b0fa52d9614d88d09647002c5914b638c32187c46c4aeb831e2baa07ec0fd08092d8619185af0a512d7e3ae871296bb135c29c84f696b71e843a64b59832613da3cbc8c9002a002c009879696af28142ec40fd81fa12ec1ff4b558f2a1f2a5a9c64514512d4627285490a0d2d3e3228b40969b14a4297824d0b8d2d2e19684e514de14a412685c703a615a40ba85069693034406f8992968f19c44e183f0940f095c2c383a7140d2d16232846f0ebd2d0e2d987569453183c5144b418c1a16d43394b3f8d461d141944b3d8e9e1f12590c68d0d7d1bfe34389808dbb002c59046bf90be07fe06c8954811b023435f86ff0dba07fc08c82ae9677128c25489e29673015c2a381ea95532aa42044b378096079a59ac6fb0ea52cce30881b90b720a34598c9c70ce52cbe017879a965b100420286810c0614a2595c3a513c52ca62b28b2780061bfc0ff46d98182046436c80f2964b015c5384b23802a004c3be4b1f80ae107453847d3802a1f4a3c3c1b9163d12be3c384ae96430054009879a963f06d45504b1d84ae177a58dc5df15f71bd43e24aad87261b0c1954aa58a92139451ec5090a0e0e0c18e4a01832607aa48cc6110519245631085bd0a5124460a980c3020524362ff83e2921316f42758574920b082c5818014920309e457d801291fb09e457384950242004c32a82b891ef195c23048c38802100c3138330911f139c304486f84f209dc1b2484d824a195c532426784ca099c34e482b90462c04119838507cd208e1c3838307cd1f5632b87d50571207e13888158ca60ada02ec05d016d1af625184a50ebe1a8435e86a509b626e2400c09d0fdf047415a47e38bfe0f923eec60707cd1f6e432819710f91f66130828e8faf0984146452d8a5a17dc29847d582520d923e9c0130f7d1f4630382770f930bb41f347c7943e2802207c617081d005e41580168f6f20ec3db47b18ffa1ec23cdc8370f351e5e40687968f7f208c47e4789904e1e223bfc8330efd1df6400877c8ef320bc3bc4767907e1d9a3b2c8050ec91cde40c87368f73192c51e436b903e0daa177c04705dd0ece1cd83b286670e6c199432f87360cba198c39b06610cae1c9832a86530e4c194432787260c9a195c2e706550ca61738328864f0b9c193436b902a0daa00ac01506d5002e005836a8027004c1b54017920a005a3dbc915002d1ec642680168f37244400b47979186005a3c4c901002d1dfe48680168efb21bc00b47799212005a3b3c919002d1d9644780168e6f23dc00b436586ca005a177c2ef002d0bc6178801686bf0d7c00b42ed85da005a179c2f3002d1a9639b86a48e671cdc39947018e6e1c0236fc7370dbd0d763c4835c811b1e2404640038f12000a3a3c7890e8d1a7e3df869e87871f5c1e146ed8fae1bb23a2c7d70e891d5e3ee87568d331f7434c473d8fba1cf235cc7db0d711ce63ed87b882a31ce40a846fb8e721bea383c7390e0d1b9e3ec86e68e9f1f643a746e18fc61b82362c7e30d891c9e3f18726815f1e5c05747638f2e1de23a8c7970ea11d863e487c68ebb1f243d845678fde159a226c7ef089905ce3f781728be71f542f946e78fa617ca370c7d10be5159e3db856689c71e6c271444d8efa1132362c77f08990f0e3b183c28d831d9c1e146bd8eca0f0a1bcc76106f10d763ae835c82e71b9c0b941518dc20542057c6c5015d0236360808c8d731ae404646a38d7a0232001c6a300051a7e34f80028d4b1a940014a0f8ad2171a19bc411066d28065078a00944b0d945124aa180762a82525c2eb15491b1e1cf8a4a881f103c36349898c2a262251ec3c7155908d62cd8234947709c451d4a1384d228f20e2c03d0389070e01e81c287870ba41e144e385d6138a183c2e5060d16ee1cb85ba89630e5425844af872a12ba184c2e506110c16172830480b300e402c432b807e0caa194c03f06510c9e01f832681e700ec07943b385de284a18ec2ed063901b6020806c80d30104034406b808201aa038c04100e10e661cc83b2876b0e641da43b187320ec2080c0430201040e021810281ff010c07f41d5808a07522e2c39f0b89074e02281d289770e7425d431f85da0c7a2e3c39f0b8d17261cf85c889730e7425c44b7873a12da199c2ef06650cbe177832e86630bbc198406f808201ba568c24b15a129261ce8a48939b010c4e64b198b6a2c5e26b8518962b189c19685288d8f0ee407683f28d7f1afc04642e18ce6176412986710bb2053c12d86c705c11a6634c80029627) (ReplayFast.packedGroup 6 0x1a34478869118b1204638c89a10522146c07183230809009e14d88bf109206f446f853f190a239c01384230cf70364472441b8536098445f4027853622fc42481bd11be14fc64288e700ae143c40883310cf61bc40f481e704b6094c20d8261004d106e0c38c8a804f0a6c45f80270c2a304c20d467b804e0a6c45f81bd11be14fc30a89a114da1462013c027053622fc42481bd11be14fc64288e700ae143c40883310c2a17bc2f38511191219ec0f486f10e321fb414880e30802127c3448c8e8cf70a6c45f88490a1e204419888df0a7e06f464288e70bde179c01385111912135c47584df09aa187430a810511c6096c1298c8b05221c743f9867b191a23941e289bd093e055c1f280ff062a031430488dd191f19c44794c8d853622fc2f781bd10921854148871d0fe6137c2f3880f11b6238434488f3019a2e545a0467b853622fc2f781bd1092185446f850f10220cc429f8c8511ce137c64488e1101e179c013851104b6094c64582910e3a1fcc30e88db13b61004472849f0d1223cc0668b950cf5322e30e8849053622fc46d88e101c62a844ed80d711c9322614d88bf109206f429f8c8511ce108c643c8e5188f03644244027853622fc0de88df0a7e1854013851d14db16d420dc68911e50d0e0de8615052229b407482e2804f0a6c45f826111be14fc424829b117e015c0de87b50df6079c0f487b30ea21c8c64288e70c3a143c40883310c2a0a4453680e3004e102c20d89db11c9009e11e829b117e212402b88db11c20d0c1a28027015a311a642c61501da10541928c8307ea17c42f6829117f2146a641c6150ef61ddc391875d052217bc28d4b2d865a2cb263dc1bd18f62d02613c68d11e218e4336829b117e2124076861707d623a45728a290ff21fdc3918763184d32062f883f498ff0f14211861d1806276c0ab83e318fb113c25d4c7b938e0a4a066c0cd01ae1a6263cc26b05212cc6308852f0a5206cc2d78b310fad2a160cb8a8498db26943794ac98c7a2b24636866098ef17e41f24c7588ce31ce31e866098e3198432f837708ce1d62637c65d13b228da636c9a50ee5312e62584c298d7129c25089e298d3118c1f14c678d76319606586988d2b1a5413f4a558b06065c52a4a9d953a198a631c5e70cb931862a1819703c907f60fe856689570efc255860f0b6a0c945a34c5f85ea0f9a62ec53d0b6e177262dc57b0c76197a4f9c4c51886237c21a89f298b31a244798ae50c7216d433849f388c60fa41f18311079227ca62bc5b90b66278a4efc9df0cc131561d3853b146d314e2c18541153d2cf602a83ab18a22cf42ee49d193a21472628c53b064a0d12627c65d189b1f842614c4b8d520fc2549c5370c1a16d45494b198a6e2c6254ac60f0b6a2a52624c5eb0cb9311e0c38aa0988b09cc31481cf0529310e1d384c898831c8c3cc4c258e421c743b187f3184930fe0c781ea984330842824c3d8d721ad403c476b8ed60f6261ac641186930ee1dc83f098730f141f04c378b6a2d0433b8641167530d632189e29867129459d8aad05f20cf2618c5ed0a2d30be24383e2985b190c3384c2b86220f92595c3ad165530a60768c2788262a6c2f883f296bb065c5ae4c2587e617a45144c2386460fda5a4c46508de2d22610c0330639307e1d385470bb930762c385d8935709844d54c1b8a2e1ecc3d787630fe60fc460cc5e917cd305e12b8b38982b18bc1f04c138a7a06f42da829117f21462608c3810a19303e4e38b4090930a844244c0d834e06bc1b34c0b89ca14ba604c0e3093e230a603c60707c5301621b83e48d971b9c3f2469f85220a3434f814b0d9603ca601c61d084626f25ffc24917fd2c1613b8b04980309e409082b897ff05ec10a4bfd864e1d143ac46c38a32145c0dd86c3064d2fee0de8a6d0a3a2fe63ae871e97ef1f8c1c0890c97eb17ac3394bf3877e0f044c94bf184260602075c27304ea0bb2073c0eb01ce267a5f7c19304ae161c542426b84d609b434c4bd1861e27fc284477588321dd42074b5b874e106c02b858317a20bec2f384f516b60d1a5f6c67113ab27542eb4beb94a227642ec46d18da21e425f4c9990fce197a5f3c60f094a19c25f2c65f13b2175a5f1c583032e2f8632f8bdf934e09fa5b0c60f0ee21fb41f88b610ce12f764d38a1897b7186c29785290ac309340e940c18556030415482ab0ac2046436f875e97b3162c12b8a9e97af1d8c39049ef93de130a5eac32d0a5214bc07e824d06d2171a5e8c4190b06150c02b82fb17a12f4e16b826916a6271c54d4b79874e151c32e87e50fce1fa43a787610f2a29c42ef85d70986094c12d85b516f12f4623883a7179f19741a38bcd8e9e1f925e5c26905ae29b44e38b4e97930b5416986a2978f05040a684c4978b050c1474a7784d229da5e1c26901d22e6a5e0c5ed0a352efe3ac84db0d392ef63ff886d13c52df63ab8b9516fa278a5ddc083027d2ee631484ed039e14aa157c269055d2ede0c38698976b0b5c33942af85ae0aba5d9c15d01d204323adc5b30ce511fe3ad847e9763051c1554baf8b1219725d6c391072a130a5d5c391072e175a5c9c4db17252ea6102824e974f13942a58506974b0f2c3044a358c4e28d20c8c1850d3a012e0258190830b06140da81e48f0f0a343c3828e974713a42854ba1810600d25cfc1eb02d6))) (q (ReplayFast.packedGroup 6 0x30a632a856f057d23de09288f69833180c2824bf1861e10dc4ff46bd97021af2368c0510da12cf612d8b3c940f064c5034b5b8a822d6a5dec2e717791f5600687d4891b0f142464bab89de2fc2587c045008e14b22d6c39b073e14b219bc4710c7219843ef87ed17ce10343b883b90c1e12941f887e50eda0f643f48795066e28a4123867902960e5c01d84c5098602ac35187450b6a0ca22d3c5a706c616b235ec3950d790b865c182e087232eac58741538722054a368c3ad0da12f563158bd49783185c5e04ae58c2630621dfc3bf15c92cf62a38b3c940f151c50342f985ca0be2609c39718ad2cae1c88b2a97fb0e5463549878c2e261a20dc03d08352fee30b8c2897e7184460940e78076039a5a3c61517f5275e30689d6895b0e542564b3b8c1e2d1a505c39516751f1e50587c6977b0e545fe4a558a7a295239dc2e50e752cb63108b2c8957190c2554ab985d22fca439c873177903f631580fc920b09dc48242c985922ae262ec25318b92a5629b8a9491e3152c47847d184f21f42586c59916192fc613b8bf0889b190c2264b6b89ca2daa556c03f155932963158ca49213193c484491589d6245236ec9430db914960228524988f195462343b3808e0eca199c04706650cc60238330961b069c5864b63827e04e404181210ecd0e664a5800b07311866669861916c603644ac4cd38c3229fa668c6f704fd3336348896e96c71864662861919a22d8c4bb4ccb998224b25b1cccd0c3a259430d897d129220f45b1860b0bf2332c431843907ca0f8c17a8497130614e426b81bd04c2065c27c879f0f521c644d087170df60a443eb851904fe07940f380f1048e0b1405282e29997186430d897d053e229429c84d716c606f430e89650c1617e40768ccb04c2065c148871b0f42278427c42bd841e0af2668c6190c3625f45b1829f114a18744b285f919960f94187892d198229fa667c30f07c9320e1d3853b06792f061488c830e3e0fd43ae8bc0999b186444280d314fd2ede13f80db176d332e21a8439125a33044314cc98bd2262a660c1bd1981331e4d38662998b0a7c4524cc385fe067c27c4cc18a7e32121ccc94b002a004c3b341538baa054a1bdc37b073132fe4aa83c512c132f603e8cbb805602da3eac2790022001c3ea4c318a760c943b889a118620fd265cc2750f3532de2cf823697fb12942518bfc8eab0c3c2ac8754996b15346054c338a820e9c20e86390b06197462787e50fce1fa4254874f0ec21e542eb84cb0b6616e40b18c32996718e42c1847308ce315c5f64cb18b0e32ac5028a36865f011c1974caf8f2a310a656c60707fd32ae0ce8587191d306e29d85b5183532a627681c70a55329e1e483e6994b0f3407d84089947048409e4ca187520d1a17cc2f905fe264a64fc6390ce117ce3b185f28fc310741d387e0993b127c2634ad9932a269456c410194be0c6c08084e7092a12240054c9b87ca0f8c1c0831e8fc3057c23b84cb0fc2198a64cc65f0bd20fd2080ca5f0c060f9a061c0c3020127664ec865c8b97103423884a50c721f943c887f30cba130c2e58be6992f0b5c5a948e18b0623846494c958d1a255a649c583191d32463088b950d7612a433a4c8f89ae14dc27b45d18c7212946478be70ba217346274c8f8fe21fdc4d287950cba17542614c8d8c1a2c6260cc4a50b6a322c3d987af0ec61fcc60c83f29917135c29b851882a72cac2e885668203054c080434b8a560d2c2994c89886e0fa2246c41f091914962928330990f03644a74c7381ba2c8e069885493bf11dc4ef4ab78c722ada43ac87516451dae3b584c298cb17a43384c1b864a183c20884a51836179c2f68b4698b3250c2cb859d0db914c63138553065a14c2623c64d0cae2e625d2c6510c462e92544c38b151109ee00a801300160dac13d8b8a988318ec2bf865e984f0e9c2614bbf89b22efa5bec5b50a3103e607c862b084a276a236c46d18e52de6098813309952b9625083368e772b0c39d830494db1bb435149f3831a1a724cfc19709f923c62728a6f0ac22c52053c0a5014e177a477c0a701461322445c8ef004f009c14f888a91cf0f1421183e291c718ec2c0865e91bf0e9c46f48e18f4a294246ec0d518c92126049806a901f03b43568723021a050c54d46d182c6096c08685df0ec21b4a20dc1b9036a267a013c0271092311c472869111d2104c14d88bf01da185c1f5841b0d1a23c440788db11c21a244798ae5184e0b7416f80d5019623744718291036a1a645ca83ad02c61324368810c91c718e420987210e3a1b543b187950fe604341f98be702c60efc2d98c57165611cc26148dd804e2124209829b117e03b430b841b101e236c470805102162e5434c8169036a27cc62082908cf7055c07f402791ce009c476884911ba237c19686910d1231fc33d48dd91ba1a4447448dd9092015c473829b117e1a34478880f11b6238425e841d190e0f14211868911e631fc1d386390c220c8c538874b0e9e1fb43c88c6916f2130c26585890af612a4251816316f90d0e6348660804f21240138343086a19ea1a1c53d004e212414d88bf0d1a23c440788e104c2237462388e5078a0f8c1f28463061e23ac2c18a55150a1e7c3d1825b04a61c643f283430c72197246ec29b117e09840de86151092239c07682910e3a1fcc14d88bf0c2a) (q (ReplayFast.packedGroup 6 0x150c07e858317c6034c27b82c5059a22043d1888b117221343f289050cba2bf423186dd010e328c3cd831707cd03f63cb8c2507a2330c305866d0c1a18443078c250f2e03f44b0848d083e25ac1d3840b0896015c4b9854314820f4465f81050bc62c645eacc5f09f12c6619a87a70ea20d1c17a8aba891b183c612879707a232fc66183e281fb25fc1e889611252108424680fc8e231c4413f479797aa112c0eb860f0c1a178c2f08797052625c467d85831632342c27b47978f2e30942258bd503ae18442f185e11a3e0cd467f829b11a2065c6414d1f8d221844336829b118a0cb463f4cef858a2f8a641c58309ee342c4734bd58c2230941e88bd50536034c4f44bd591ce1e5e307861117a9112e67784631906222c22582c50c1a1e5c4bc8835121e309430785e514321fac3f287170e9e09fc06a80d30196060c0c3888114c21a6424789290e8625ac681c41d06562c92677c797184a183c1e88cbf12c233bc4b5841f07c533be22584bd0cb61e5c336869299a31794282850705ea060c1a38a9704fd112e3cb8c2507a225fc2258cc381a6250a225c79708961a3c4b54a3f8c92192c36e444b897a320c445860d0f2e25e43078c2507a232fc22585350a9624a402b8cc31172063c1608a3e99872e145b3864b181e1b72225cc83111618343cb8979184a0f4430786110cda182c22580570a8e334466188b9031e28fe12b8a3e9987167c5c28b671446192c6614cd185822d9c45c859f19de288c661c3150db9320e306879712f213943078c2507a232fc30888d50c1609c430486550cae31be36e8c0f092a034c4404c0f862a0f9a469c46311cd1e5e14d809b0c1a18443078c25181e19b42f0880d11a623341e284230d22233c63f8323065a231420e8b250e9a26941a182cf058a0b34434888b114e239c3cb88fd041e16646068230984b07fc30880d90536232a607c68d16ed2f5614d88cc9733150c27b4b918536233a58cc0d9140929b6138888a947f179466881ea81fb25e44b088d5197e2554494832d137a03f422783e2940b257c473895293d3235c465849710d126364bc8961125229bc4b9494b886a251e18783e8889725e44b088d5197e2554494842108962f524a1c9551102125c4bf493f92ae220c24a8489173124ee24b8487092621d2225c603065a10844de80fd089e112a49cc4a5184924d650285d692630c94641491d875a2e42399c73305a123e63208b2a91931a943a4489581960354352409b92860a7c04d4853874e14ec238863918dd026e04d8894903710d45e845ad8b12198a04dc09b128511f6041813c8803162423e8662873b162c32f438f95420a42099c1bd163104c609981310989071653681c4813716b41c7893f03ae0a6c318809a871f0a6c4648689129618e41c7839b981e2ba21c7c4010f820a6c4648689129616d431c81bd0c2a14f4348893904c223e440d82dd05be0e3c1488bf30e3a13743f98b7309462cac51b85dd0b1233aa1c7c68912961a4449c829b11920e6c1ce80e30542214c1c780ed1a3d1006344894b0b6a18e414d88c9037a1854348893904c20e6c1ce87190fda340c1488be701c624d4200842d071e214a46ec5e916e516b63468946873f0bec2c183d9147e19721c7c8c905be0b741c78057123a10d4498438f91921844130840b03ae23e440d839b071e0e7c69480ed094a16b449f861b131a026c2a7893b124a24740cb89e9036606d429988dd09aa1b3436787710f420fcc5b884f7198613e41b98ab88b5b16b44984d2987360e7449a8c03126303644984d2789b605ca4f4c29113d2079a692c17b03a533a634c85b919d126362a4898c8d67016435986a2923309a448c45ad887210d44298cc11239026e1cd809b073e186c29485ad09da074a691c19703cd348605d8290931b0e6c1cf861b1319347e20089349a3b09b407282909553189c5544b5d832e290c5ae4b578b0e32ac29b8b5695072a0c2a087a30f8a0e9c2eb4d1b8a9e2c52673cce7191d340e3f6871915d2236431c8b408527065c4b8428b852617941454a6b8e2626444cc87e514d528c6580813e920b082c681800f001228c409f8b01120934664a880d910b60a844b94ce199c2211a68bc9591a2b03645484d139602126a688c95101b2216a687c8971a1b03644214d0b88c6285a684c54319ce2d72569c6550ca6171a561cad30ce91abe02c8ac30d5d341e06c885e9a0b125409f4d03801e0024518808712092b360e38acc9057082c582800f001228c448285ff105534064b9858312fd1e0e0d385a10f052c6e59c83a7163533fe4928541113933f62cc85a1002933ee67d85430a7a25c267dc89d0a6e227a492c5430a8e249267cc58309f933de185849507c133d62f0865e99e7015455548dd99ba237435d491985ae246256ac36315a933c606d826699df167c325866a9463049432b886f146133b621a898499d7096c1298a0a99d31bac0e24ce78b6a2d5a503c2fb140d339618d87dc99c72f7c5284ce18542235266fc675048e19c266ec16300a2043266dc65519b3084415b4cd78df607aa3cbc49509121e5a66ac657024a0ae2581c56f160501ee03d813e95c30f34570458f8b1e334e239866298d706540c3869c959b09dc27681a3159928062a28a0081ff0f144de81571936001c07f4b7b83662dea62bc2a110c1) (ReplayFast.packedGroup 6 0x2aee2a48c0a94bb0fac2388955197e10946344a49911e207a031c063013928ee4318611108d01c651d80708aa3166c36e40718aa201c40ff49978916126436e410b8b2e142a038c551021601c44bc861514b9149e4b0861312f1042e55d8d2b0aa225ac085855100e21a1c4bf8aeb0aa225cc4bf8835121e0fac287807103ae17842f28d0119ea1fac3f287170e9e26c413f80d501a6032c0c688810d4a1a643a4870b0656149c494841d074e1504629834517ca014c11f825c8a4f0f14210832d0aa629241f18915067f122436e410b8aa20f14038854d0216193c328881f0dba208c511410b8aa22c4c49480710d0e25fc575841d09ca01c42a685510bca182c1d38b2519ea1fac3f287e90e2e1d3c3ca827f0306142417a810b196a0c8c4cb833e82170bd41e2860b09ca18242a68a5f038e1e6c062810b0b7a149c40f84b30811042e1d3841d0c1614a4191833f02162c2c6214b258aee162c28381ab11712c4e1e28421199d2bae16782c5059a220444588b90ca62b34600879b0352020c117820f15fe04fa55dc0710aa2258430b8a5d852e235249fc64f111d0d261f1834907cd24ee1e8893b127d29261e2842119ed01c62a888a100e228ee3458d2a936b004c0058015002d213600581b0903f0c6c18a836b0dff004c00a82ec8b8b004c00a800b0efd14562f18a4880e3036403843dd8d0e25fa07ec4e90c1101c62a8896b12aa0f7440f86ff078a03f44c0851500e2193c3288c6e8a2b24a42a383a7083a015c2f18973148234042ae84f70f521e9c3d186fb0ea21f140f38b250bae06cc19185150b5e14b44bc40718aa225ac4aa83dd103e24a402b841d0dfe25fc2a383a701fa260408285e10c1601c45ec88b9109a25e42ad8b75030626d44f086dd09661a0c2d785c517ca092c58949e1862a168428649b589ce1664668484d8aa21bfc4bf884d074e17842a38bd91172034c44085e509ca26d4231849509120f7c33086dd0fd6166438b8a5d0a1526d630583c509ca18242a88057083a1bfc4bf83a70bc2151c5ec88b901a6220441a890f128203f44c089b5181e1b7425984610246035406587dd05ea0c6c1a3879b0e9a05a44d2869d18b631c24dac55101fa26042cc890907ce083418d879b018e04e2426c547074e107402b83c515d61d344f0834680e30b3c16282cd1102222c45c882b18021e6c18d81af01062aec01a8495091201c436e85991369207e2a88955078a10843058d290dfe15444bf80fd1302178c2f08ccf12e6290468085431a3e034c27b82c5059a22043d1888b11721f94415865d08c60fa43298c0106220bb21eec5510dfe25fc40f81050aa210fc4b0861711aa28ec42683dd1a3e25ca51dc0fd0aa22604327865117ee1b721eec5511252151c4b583a7020a10fc07e898112c2185c46a861312f21784305884d01a62f6444088b914760da42cc85bd12121a0c25c8155026e04e4041822719720f744474a3b94762bfe24484950db928ee55d83e3062a34b2426c2cf058a0b34440888b117220ac4268afd18021b743cd8317892a0c5a40fc55112c2185c46a861312f215444bf80fd1302178c2f085e5103e25cc5208d0117c6150c27b82cf058a0b343d18881111622e43f28653105629941388c011476197408e8aff0f36118c03d809c903f2f842728a610a960b141668a39111622e4114881e8dff03f42a886fe94d729ac13f4d3186220fa2697c0150e6d32e61398cb897c30f441878be112f2184c4b08cbf08420f925f0c5e10bca152c2728a611472060c2bb8be09a5b0f1c36e4d2b8aa203f44c04d298086011c20241ed83da0d5a68fc5e10bca2f8a685c14b021933b617a8cec99ff13940d5850899fb15dc5f24ccd8d1233325bac53f0bca09fc38a87130ea21aac1a2851503cd1ade5ba86b699db118c1f44aeb8bc226941a140ff878a03fc2024add95ba2bac44343dd8c060f7428545518d12154233dc67b07fd330e3a7833c8963132c22184b0920b0c3c60c8cec8aa30a7c07e829b11b2185c4b2861512fa22942a885e10bca18c4348868d12de260c5f180d912ee25642728b4b18fe24b41918057083a0e9c2a38a7119a21d342bb89a519e9026e04d89049947026c67e482b813620aa13dc09b04f5040604d81008017026c00540138136004a47ec09b11f9240604d89009003026c40040158136005255ec09b1579027604d809c933b267413f4551853e03f434685510d12320a55fc65304ee2afa641c8bd059a260a2a8c68d01fa154444582c50d12260a515c137027e11540954551853603f430585510bfa194c51586550cae236416783990c2a22144be86311462081c69285c70a55154634485509493065c2c184f68aa31544082829b0d1a03f4305898311b20b3c30a8617110a25f44b283630c6618c43488a31040e34942e3852b0c06181415c89cd1492100a518c0871461154614d868d0d122c1407e898311b20b3c30b888512ca30043b380830aa20e6409281368aa303f45828c010ece020c10782b7045e181c01980d912b2108c1f243198b420c6218bc31707d10c660d783190a1903f62a8861111aa03f4612c29711412c6624384930db91e5e4cc84f48aa3184407e848d85360a7c44444598aa2153c448444b88b2182207ec09b08961e5c4b98a410c1e30941e88cbf0c2223542f185e10bca)))) (q (q (ReplayFast.packedGroup 6 0x18a624a8489162d187e30f8628971f00fc01e851a91b7236c3228b8e9a7f04843bf4d3d801600545c54ce782821b8c2f5828e95ef1fb438c85b903722bda522c7ed0e3205240a38a45051d28862a68a209667095c59940a18c22028200dc03900352c3630a8b0c8bcb10342f24ac18a8e2b02561c035158512d62a284b498f7183463d4ac988ce2b22599c53919cd0d5e1678356938f0b74599499d8c1a2672050c2d7138d006e050801a977f0bac5df4c318c2630c25b1c09b16c532c629b8cb0961b14e458645e58c1e1792099c60d0265178601f85e09a4b10dc61549058aaa241267fc54d19fd1e0e27487828fb300d43ec47d7806a1f5a553c385154d09261248d249443139451046298c5225e269dc26b051d34e609f80830f3534de2838a3d0b4216640054d2f8026002c6974b9d973e2e7269ac65718012c5e58b865500252fa62a08be8895b0c841a843a3874612b267cc3a106a12fa617d858317d233e2699c53f114134b6235866097d7162c2da8bea99cf064c2c38ce696f71c643f6891916f619ca695c0310639347e4e18a449a2707cc10f4cfd8496085a61ec49919f9006e00d8c3c99fb16743354cf184ce0f0c4dc4cd18b36083c1184cb588de0e942654cad89ce141a64dc49918fb168c3354c6f84ce09fa617c643094619d255fc5ff0cae195455f4a1b80aa106a0d1c1a3038e07c2085c4e7021526c64d889a7143530261e38c2e97eb1a943604bdf919a306c462447d824a122c23e4ba982d6070a5abc5b516ad1e962c185430cba1e944cf4ba58c3a239c1f2830f0662300c202815718f92e8613c8608969312942088c2695871c643f68ac30fb120ae6048674862f20ac30385ff078e0f2417882b7062e083c0054b3f922618e45c04b2d89da09dc4e74b2591fa0f8a4cec5b51339271e3228919138e19d21e7c279079d12d620b84b4962f09e409082bd00252c360de8b1695ef2fd41464ad58c8a222a181c1990605285e02f8a16958b17ec656428b807600f41454ac1874e0e4255fc81f07cd2a9e018831e9477186c2a48a3a9193232419447978a7e24a2305c1250c151586297852902ea15823b7c76f0bce1e5a51dc4e517b614bc004817515490c0e18184f89457326c01983e4943f33cc5fe4a17862606bc5d049df881a25524cec9a10fda14642f38b7291bb23741f9406780ce2456187855906a924262f585e7133923de273857491df22c460d88ac8a2b047409b4255819e14520eac25503a905ee138817a8f93128c5c646e5878202ec1fa467f85e21f220eac8ef03d505ee0bd81d480c70104031417b852a05ec15b460b891604e20eac295056e09240ea451598d614522f2c4a5187517861c98b3e8a2b33c413f44b585f61e840cb84b489b31264042813e896b13e425a84d909b62d2225ac2fb0f42265457b43578c72277a159c3c711ed03065d880c08413002c00a8b24838b00f40e2417d86360f9203ac58d00ea0892038c29910bd00d60388a3b10be00d44bc861518a50566553865e82230b144454035947631bc343897f0d1625ac038885f0bc20a74450817d08e200d44b98d010a86285a01aca3b18de1a1c4bf817d01ba2204038885f0532235430b8961053a2284345896b0a1e00d4205842b022224a41d3854719a222e410481590a2a1e6a0acc837161a069c1ab84b502b2047c5ba8a790db9082651d80dd110211c441a890f01720acc4458a1904121f943f48023030e31ac3a787950d4a1b9426184cb0e9205141958cf315810ace3298c00841317941628bdf143100d651d8c6f0d0e25fc0be80dd11020f44038885f0532235430b8961053a2284345896b106e082407b80f5021e0acc49483a70a8e334445c83570f3606bc0418137027e28ac01a81250702126a1abc09b145601fc04e85c3039a2ea2159c32d0a9623c45378355122a287c1ab817502f60c345d380b3045e16aa104ca3b18de1a1c4bf817d01ba2204038885f0532235430b8961053a2284345896b041224a41d3854719a222e41598515835e020c11b8137027e11545ba42b394760f44038885f022601b404980b1158a04dc56a845516ea344c10b820b056630043cd42098a962cb20beca3b00e2217c14e88a118de1a1c4bf868b12d617842f28cb512520e9c2a38cd1117205f44b98d0117c6145416282cf0f46222c44087e50ca6026c600865d0f36118c5dd417d947631bc343897f00e2217c14e88a10d1625ac65a8929074e151c66888b90532235430b896112aa109465f88370bc2182c272817d01ea0f9418d82ed157e069c484888b0ca212cc5d282c50d0605fc2d78cfd046105f62728425080612cc33f868116ea18240be820919ef0c6c67ac1af0a1524263c18b0d0db9082608983e500da1404058823682fb13942958a23121205f40e98209103d33462f082cd17b124265118909103d32d60388a3b10be0a6446a861712c225542128cbf053a22844bf85e10bca333c50e89731a0203d45f185430a2a0b1416682cf0f46222c45c88810fca026c32e879b08c634c2637c0711476217c4c0861118a70a6446a4a3b80e21a2451d4a17942e1452607c9830c1e258a51dc2a1053628ea5fbc99711012f863a6833c835b06b40d2879a944306ac5104b758b42166436e4a2f884a28ba592c0130f612c2e0058013002a1de2575c489103d) (q (ReplayFast.packedGroup 6 0x33742a988048b9b058c26545c5901a0a6c41b446f859a11ba0fdc1fb12f10b1e31f82c688730b342c58a5083f707ec34889688527191405d40bd84fe191405e41fb9b4210e406c895303f610742098979124e257c3468689052625ea0fdc0d912a610e40fd8463006a034c06a80cb0dee21fc4bd8495091217144bc855f0d1225f431c8af30fbe1fa43b887950b9a058c0ae81070d7a0cd4149895f094a2b8c6a085e0852710d425e83c5174a25c414f82928d7b07ec2318331124e309c5a4849f1806257a2e6c97d12a607ec23184bd006a24f448588310996131454389cb074a128c493895f132610a41e28ba504ca1af44b844399b1a07ec419897b059e0b14166887f11da22dc04d85cd0efe0e1c06c8953091218a42e2856f0b3225c41178d4312f207ec231883308720c5c1f2477f83f625ec16688b7059e21fc16288ed0efe366a502c271056d227e1d6825b0bbd21763f487a71ac51bde06980d912a6125c43f41fb9b1a25ec0fd82cf058a0b3443f8d3f11d9173604d8d8a83f7363c44f8d9510ba032c06a89791b1a25ec06c895311ce0ccc344897d140a12946cf8035127a242c41881d7052625c468f8bd9124e354447683a700ae2b042c4857b03f617342338c4d15e517363ac899318d62e7c37b8d9883f71624252863904a6096c2e885cd08ce2f9c0fd87f702ba32ba560c3a70c72197c54f8be5189e1f7c3f3823f08e6119c3f6876116da2b02149c58305252f666c6897b1b2a21746cf89790d1225f406c8a05094a0d5c43f81d712a6239c19986391a3e249c6a883a717b234fe69f88b69b3f367c6d0cd9510b9367e4bc841908262812149c4f1113e33ec14981588613009418447bb95ee316c528866308e61d5c3dd4067886e019a6cec1250271366e06c89528eff026c314849509121dfc2e280831aed34fe04d8139177634fa6ccc263058a09fa6cbc6290271362e04180870efe362c6004d95854225e26c9c3c5084a0f8a6c8cbb304c200d466e829101aa032c20d4cf184c60ab2471c03519e111be47180d508dd363e14f897895ef18f4233865c8097095c02549e585ba2bda1cec64513c90b1e163839c887324f448588310d1a1a2421c843512f625f442e8c33124d363634689789b17195c32a85c49b132d9c18d8a630015206e2aa881a9a8318e45798d410fbd361e6518ba28b0319842c0865e991300941834a8d892a0c2c64440f781ee044a53ec4e514f9295e22d8a8c864300c41c283208acb0f3407a840482d72ba452b8a18817b0b640118a47055619cc2b2816d017a2c9a05dc2d900460b5c5098919148e19cc05d816b1651361645f827e9b07181c69346ff86220c2c37f4d81853a22826a4cd490ab2019c52f81a505dd2ea60d987d694d717e469345938b2608941ba84fc91bb076c5d445ef8c1e1dc43f688dc82b329ac48485ef02b106ee2db81bb0a3935fe02a8d7d84b607a25e0c2d710552ed63228bb49363063c0f24775864a2f021fcc3f9065d103e0298163021909ae16689b081af11c43088639094a0ee459680ed0eea103c16f82dd02c61dec3b986bb0e46035c135435782be0d5a6a9c6551aa52a6654c865c97c30e9c5ec4ad995b22f826bdc25b04a6278a2bfc63b0afe1972571c4a507ed16c60c78261037a2b8c39a42db8136021c041867f0fa23354480414985b60aac0a486748a2f16c428b4d7984c60674160827e9aef083c1194d7584260ada6b9c74b163d0b6616c82a9048619ca6b8c5a10b32004a6b7cb0d0b9a29a26b6c36106d216a261cc423187135ae1f983f101e217822f1c2570bc526de4d087190b6a14f40de89b69ad319c433b823d1869238e4718c709acf1a3445c4d0b884a2ad20a6c14d0fb132b60a18d0a817f02fc4dc4aeb87ca2bac1f145678b3232b22a8c1ab021513862d1855083f71aec4f186990c7e316c2bd84e103f6159c3ef4a0d941a310a6aec3870b55253e4a7842312b526d624a8489136927ce3ac863d18e111be065826688cb26944698662833f067c4f943d788de11941eb8d5c9acb05c40b584f698c7318c27b4d638cba179c5cc4d618742175a6afcb9f03d206ec07348bf84c2098c45f4c818c2e3202693c36b002634f22f1c5430326079202ec37f00b909ae066826b0bc61b8267ccb75117101260248cf88bc7178c0b882908403080469345ad88f216b2696c63d1a592e0e5c18639128935765df84f89ab709bc0fb8a46857b195415e4d2b870a34aa610cc210a0d099e34e826703161cd26acc00d000a1ec2653c28d051e07040df8aa09397104c4e54101861e20dc2ac81011ab20694653867e9ab30c3c1edc3db07cd27a61e889e907c52cb60768413094a2cb268fc4350aaa0c3c1aa834f016a01a40158bd097f718e436b4b2d92722a6c68f8bfa939f2cb44e743e18bfe192432583e09aaf21e44348cc110fd273e4e7859584f20bba2c0c4670b2a16043af4d558cae18226a9c657103d145e26e85169aa3353c44f8547124d353e29d853d1121353630e89da990303b46404b7b8c222dea640c7190ee232021a2c0cb18d500fe01f8039068920ae3f687190c8a20ac5094d4b954e0fa2640cc81153531b66368a5081ff108c30e80fe9a9315645e84d459a8a26ec3cd4d478c9a19aa6a2c31b07d1350e01982ec87c3207c1f04d418fda337a50dc04f1435) (ReplayFast.packedGroup 6 0x9fa3b2c25713611bfe346896c8dc70a8442c405380a62aaa359c2cf156d02960de8261006a0a44574814b14d2348c11e80a50d650d5e2528356852b187c14a467f878a153c30442db8fba2c0a002c00505b519ee00286fe8c6b00145e045c5800a350a2a2c0051a7912b6002882a862f001418b446f800a19fa075c00501d510f60028c0c885b00145c5439f800a21ba1b5c0050fa10bb600282ec85e700141794365800a0d921b3c00514210d7e002836685e300141784353800a0d7a18fc005100107ee00288c281af0014512409d800a027204bc3830a92142204ac1c70a51023e002837d070e020c08e8a31046e081c65e809c808f12a437184c4808b10d41f2404388420ffa020c423006f19ec202400f8c7211ba006c4710a820bec2c186350bd217b454c4005906e0a7c1b58837011e011c020800f000a003401b80450e6e10d4021852f0f8d010e41b82a10b8a0014007800d0eca06f404a8037106e011439b80430f120dac00b80470f62347c076841315ca1de204ac005001e003441b86890ecd0116007800d000a20dc022868d0f6d011601b8095000a003c00687650a8a0cd40218789106e0dac00b83530b8a011c02283a70d121d9c3088639183612942a681fb0efa0c7c2c18c4f08c62fb42d785290f5e14aa021c837008e010c2118d4c812b003c002800d06d6005c41b80470086102c2088d4d0f1100de002800f001a1d941a98097012a023c4fb843d0e6e0c741b58837012a011c007800500860034344868d0ece1edc01b87b101ae1e24216861d1579035e31c800f000a00341b5801708e2105c1dc8c1b073e1df201bc00f000a003441b86890ece1a343db863906d6005c23885c50c220e9c20b8095008e204c40e803700862d6c06b87790efa1e242da861d13de2af424f862f081230642bb89d918a910f60478097012a27dc0078005001a0dac00b88370b8a204c40e80370d121a343b387b7095a10a421e878901ae1ec2256c35306d6023c1da8837008e010400287c70aaa12b2417c2570b611df641781fb8efa07ea4b8ca7d03f5143e2878d5692d3273c0fd495f96f607ea4a9cca903f524f651081fa8347068c0fd417b8a1e05ea2b0c56103f5249e51d81fa8a4f143c293490b99fe07ea22cc45903f523c668d81fa91db2bc40fd48b78a1e33ea43fca3503f520fe56681fa8a6314c40fd434b869607ea41dcaa503f520ce59881fa90632c540fd4827969a07ea40cca2303f5202662281fa900b23c40fd47fd96c207ea3bfcbdb03f51dbe5b581fa8da72e9c0fd46bd96a207ea313cbb903f518865b481fa8c372d2c0fd45c994c207ea2e1ca6f03f516fe50e81fa839b07340fd41d183a207ea0e4c1c903f5071e0e381fa839f073c0fd432d865a07ea291c52303f516f62e181fa8b4f16f40fd455b8b7e07ea276c4ed03f5148629081fa8a9315240fd45538c4207ea2a7c62703f5153630d81fa8a9715340fd45338aa607ea297c54f03f514b62a581fa8a5714cc0fd45298a5a07ea28fc52b03f5146629781fa8a2714a40fd44eb8a3e07ea272c50f0b91109e27581fa870713940fd43338a1e0cca198c50f06610dfe287855a86a70d4c1b5c691106d0d4e213837f070620dc023804106d620641a8862f06a50dae28c800f000a003400b842707060e1c41b8097012a023c3b789f71872209c1b585a310622024289882f0b8a03b420e805704ae280437886f90e321b5435e436b801e00140068017074e14642e28837011e025c04a876f13ee109c1c383831872209c076841d0aee011c0228513105e169c2a0877f1066186c45b880500ae0dac36987610bae16bc29685330f5f180c60a477f906e21fc2e245138b8a1df40fd8cc10a251df641b8047008a186c55d476f81b2146231ac2fb082e11c41cf876f07b1109e2138513916e2012213c8370d12109a1b5c363001e0014006810d02be1df41b58a7a884f0d8c1b08837012e011c022800f0b8e109c28988330c3614cc2a785490c06206441787af1ab218d46948827082a1a443bf46358c6a20da3bfc5c5001e20cc3d78d5911da20fc3088837012a204c40e8037000a003400b84bb074e1dfc41380ed094a2cb416f868d1076160c61986d11965144e28985198f5e1ff2289c83f106e14644178555103218d441b85c51982209c30e8047001e0014021800d13b603643df4427812e0d8c2e388ed107e0d8441b85c5012a011c022800f008614b40fd851310321ebc6ac8cc10a32209c417861d084e1a4455e4427906e171466088270c3a015c04a8047001e0014021800d0816109c00b84bb074e10243018c190a0e0bd40c18347166a1bda3d7c2a1106d144e04b83630b8e011c022852d03f620fc289882f0a3317140de8c8d0f5a1e8441b868d14aa20ea289c5c5012e0d8c2e38047008a14b40fd81bd107e16d44768611106e01040078005001a0c34282835306aa13541d7840b085210f428c8017104e35643da87b30f5e1ab439187630fe6144a476c047008a14d429e852d1065151629a8837008e011429f8545106620bc30d8c0a916f0a7c41b487f998220c614f8804901b26bc4cd8caa8eff011c022804315510dae244849506d51bde02b8b108d7b1714409881d00ae3642289c3350b8a03b42528b2d15c60fcc16e82df0be217a41488be70a2616bc41985e1161e))) (q (ReplayFast.packedGroup 6 0x6e1c9801a92930e4c61a494587262efa0b2c39302c91c261c9870885f30e4c17c494187262d1249cc393186524de1c98c9092670e4c61b492f872631c220dc3930835248e1c98c6681830e4c06042e387260b8a361c3930d85240e1c98b42909b0e4c5e441678726059a3c3c3930f0d1d7e1c98b948eb30e4c4f1447f872611fa1aec39306b91a5e1c986968d430e4c350475787261d5a35dc3930ebd1a9e1c986a68d730e4c35d46a387261ae2333c3930eb1191e1c986a2811b0e4c04643e187262bb21c2c393149507be1c98aa0802300441f08902802328fc0f783e10c8e19243268637117e222c4aa88d505ae037444089970cce04e4043811511720b0458389b2800f001c00881b083df28fc42688a103de0f844aa89230bfa14141c283810ccd248e426864b0c92167400580150b3e06c414f8c58909b1a34426491b8cb63252481c2991641213651f85fd0c963164285838115120f844aa866781ba04fc440462f81ba22021f0c903109a124c1f0862f0ccd21363468a3e8ccf199c324864b103e2132333c6490c96207c2ff85fd1236199c282491b8c92192c40f85ff0bfa07bc28586678cce0f9a481c6490c96207c2ff8b1907cd23a63468954909b192c32485fd0a0a14242ce859f08bf005442644578e9a0d1a225c4570895117622e845f0c1123862db82510bb9233e29683831471010e19680428527184414948c78c2a329a256c611095922ce30b8d6a90bb160c42e42d98c8a0b620a4c6450291226e31f8cee8def050c67344b5872612d229fc53f0ded224e30889e490f7185c5964101886a040242cc6111489183e307893880cf10dc0334053883a014a0ddc53d037521462a38d7e9053183c571440f883a103a2b2c42b0ac91a4e3088bb4873b18441ce42b389120aca269c4371a6112f625e8692893b12f424e449b897a126a21fc4bd087d0ed625e83b4876312f41d844bb897a12ea25cc4bd097112de25e84b6800b134c0024485890a0012241c4830009107e20f8004887710ec00244d189a20012266c4cd000912462488004875f0ebc002448f891e0012267c4cf000910ce21980048d231a44002468b8d160012218c43100091a3e3478004885f10bc0024813870e304237fc597147110662ce876e872f153c196851887270e4c4a04395835625c21c9c2a110a20a7c44986ff072a0e5c1c98035102600143468945083224bc344829b1292231c64f87f70ea21d8c58f891b105224cc40ac413102920a61968c7e8833204c00284191026001432d8471175a1a243c689490fda2e0a40ec9ab16be2c3237fc6ff103a250401a8893072a0e5c1c9829b118e06f43448949193e14f44e8481d853e250240ac0ed07ed204e34889408dff251434689408dc703145244621859a293a1c7c513104e15a440c40e7862e0f8a00bc2d712bd0016459881d0dfe039c16782c510f623a404d8005177621bc00b4005903a1bfc07382c511d20b3c43d809b1166204c4da84890c52083c32a8017140a020c119822f0ad200cc002896f102a0ad42fd811d0d121a0c1518d0b0971001640e86ff01ce0b1447482cf10f6026c4598629002e26d41078083046615ac2b48655140a233c130801908c6204c44d800512ce065c2a18583006a24dc48188290c72271c32e896b0fbe1fac3f2871913421bec3d1813317260e3c29789230dc617561308197006a032c59c869904b62e543c3438f8a9a1bfc2c188131136150c5c9893712060a8428f862110b206cc12d838e800b22cc40e8005136a18a410785990a3b10f411840e79026226c37f83ab01ce259a1d5c5830a86065c0ac40e781ce21ec4b582a101a62162073c8b30756039c474881d12d6152400289b50c5210f42b3400591662074002813e875725ac66682a110b21754409889b0a7a1bfc01a866d0c7216d44708967129e14743da87ad0f661bec4d287510ec6316c330865f08c60eaa4a7c8b310260c8c68f8923064a31fc4ad48e1832e23822eac813113606f45c840e78dfe204c44d863f04c62f8c4b380e70e1a1c5438989910ee21d4435587e518b6198432f846312d61b8c1d5c8b30aee2414491894f1026226c2a386ff0b1200d449b89031052015c4bc8195030e25ec20a8325157225b41fa85d50756357a4bdc8b311ce256a4bcc8131136253c2a386f7172125b620a8c50929f204c44d85470aee0e0c35e854d0a92060c40c82a105ea216402b8b3903ce17540d9834106461462073c96b1026226c37f8d99030622cc31f826317c6259c4b685c91246151c1c18187004600d41e8881d126e240c2a685490d7a025c2b3857705ea207c3e883c70fbe1f9438c874f05422164069805710f626d4575897911ce102c4a7832f068e14641d581b30536039c14888ce92db25b44b549799026226c38c8a77172125b6409889b199a2f2c5c848c398d6037c63748b392d6321c371486f8242365a05dc263058a18fc01a8a190e221f7c38c87250fda02ea41bc5af0a55207640e8b9112d5019e1878067156a0cca40ec8b312d61bfc2c58261059a207439a89910fca2944666481d831e2072415c4e905e5207614f889a87b70c3c1ed8bd090270a7c4b54801870618223e8c2c5131d159619685648f8f10842df46ff8dfe25aa3aac5970ea91ebe21b8d488f13246450981c301ca2e1a3bec2630586) (q (ReplayFast.packedGroup 6 0x94410d879f0f521e8c1d289a10fda22f43e28a9312be25240a984a10b6a0c9c3a4874505b628dc2ec80ad074a1a9c16f893285b715f42c68bbd185a199a095c12b12aa04ac48d41f1883a217a0e3c3e714960fa2095c68f092e0cd409589c90bfe004453483e682570cd43468687092e0b6c0958b671b120fe440f84ff1b3a071c517813f065e022404985c70532222c0f881b31302258460d852883e3260446a8961094a02820e3c497066a1a3416d812b1b1204e45b383f9103e048c2378c091b3a0f1c28184ff0cca10fc09f80890162071c07ec62b01f9071e2bb8687054607c40e383a70a76222c4c088d505ae26d21fcc4971b122d9c53183e712de005417842db892e0e2c09f412b866a35b434684970b5229bc1f383e90bf20f141e483f9087e04fc09c82db06be02240488a3902550b6e09c80730ad615a46b6857700120b6c095809905320a740e98add0a5634cc02083a71142095c2ef87cd0e0e1bec1128765037a28ca537c335092e29a6553813e94c3309446a4a4f833a13f200bc645002d292e1e2843e9473195413b8d7484031c64630826d003a096c1004161875a058426348bd82ba0b7c45e4407865a101c2a78451155d28d622d81550971101e2a78406944b0e0c2e48a39030615dc67149eb878a153c5614985878a107c1f1497d885e25f2477cbfd1165080638c826113aa1f5c0a586b90c8e1bf434c819f040122f607488590952054245dcc5f133d22e62d38682916b10940fd48b182aa2612376c6ed0c8d22be27482770c110a4e1498d98915b052c1f048ab8c7618f4333401d803a008c0f3426d84da3482139c5d904e6175a400c0111001101e1e28421080d0d161a28d988f0315743c04273815a1c2207ec27301f9229e20088a69153160c52748a7859e11b412a8c5b0ccd221e17a834090cf138c4dc484593d60fa23e4c4e9139516fe25186430f92337c055804702c9101e19685bf14c226f2020c8450082034c4334041908a010406c88ae82e314f4203404191720a7c443862d0c6618c434488bd025a2894453884504c2359c45d810511de05c44558041104e22a444d88b491570f1451288a7108a359c45d8639146a22ac191832d115a2c7c3a5874d1586269416f8807868609f458f875301aa1bec02b854712f2079c12d8a4882e3221c45c8689117a2894453884504c200d451a88ab1162104c076887b05be05c4413832310521dec356872301aa3374524829082e3289445388b90d1222f44228a3510f60b7c5e980ed082609846b388bb0c72221c4e380351156201c45a8add0b060eac2a186d114961784414877b0ee61c8c3d080d5019605c414848278706144c41385610ad21af2477c887144a229c4228d67117628d408288b91796268c44588b514d20ccc68f88ee94d32894422810511720f140208ccf066101061e28b250081268e0de8a5513463232530c1570975293e06585430f420be427e8b9301aa1cea525c8450a8e015c0eb8a35074e10746b388bb117222ac40388b515ba0be436786f30e9a079c1a382ff0536229c5d98a498196106a17cc5830a8e1e844d280cb1726267c5b88af705f129160de89d49477152440c4a358d2222e2512c29b1171288e2438a58908b211415088b894430ee420684a50ff928764b08c1b12510d5e20983569437109c2ba4a118b5e147a4d4c9f1135224a21bdc37b12c928162c1866286f732344ae4103889e12e205ac3e906f6024405a81131376364c14c810287b715641ed4a0187920bc24f5c3c906220bc2397c05f02251a8e162886082e3191c351869d0e5e05c427b85830b0e0b42399c7330d7519be635864687830f0407783f28ac702ac0b284c48a231fb4288832917ce1d0c32087568a2319bc4dc85110ac60ca43a28666826311c43c680ab098a04c40b240ab815613123b3c13104fd1a860d98287184614a22f6c3830a0d14463f68771094a17b41f885e70a222f9a055c0ab098512be35084ae82b316440ac44f58cb60b141678c8311e60e6444243038afe2e4c32e85e709ea0c0c180895a87332d8c04d839906c60da458b8767041e020c117802b0b8a27ac4ac848f1302280418f80b7076210d418b80449403195466c89f78c0e27ce31983e493d72d8c04d839906c60da458b8767010635dc2cd83d109362796348898093c70e7c15c439996c6278c1c380d70731278e4f189e5056a089c09b49e5824a0e6404d8121011e1d9a4f1c09b14f208dc1188083041e1d9c69a83988333066459b4159833a05624ecc5490706147a4eac035156127460288d7c939f09846918aef052108762ee821d0bad272e2ac8a14936b16d44ea8b4e8f030cbc289469799fa08ca2d2c36106d21692240c4810d2e1e024d8c383002d266e130803513d6348a4cbc7231425264e03281f0931f0b3c23b8710817f0d744ad84e3017d1f4e32a86570fa5261622d84ba92fb0f1c241898492f7063c12b897996722cd458f496f80222d9c61e80128e7f096c20d40438a9e0f1402143f5860a1cfc333404d864a0e9c3a8876318a20fd41fb804d0782129c34e864692d70a8442740118d1a00421c9c39313e517561c985d4814b0e4c0524581872616023ddc3930f75003e1c9800e838b0e4c0e24967872635ea4afc3931ad10f5e1c983d692b70e4c4c948c78726231a4a7c3931435) (ReplayFast.packedGroup 6 0x260429a80410a8a222c13484f1121e0b146cc8a25132225543f283b918b60d722a2c981050215142e788810546049432b8a1713c5173e130898e8a8b25f44aa862f090a367228ec9910fca1c34392871904c218e416b82c514321f445098473018113b60de80cd071a06cc2788547131a13b44bf81b5007a1a3c4bf89551302243c06880df01ba1a6444087430c160ca444585e51386325a276c547125225fc1b483c716320c3c1f3438d837a0e34276854712fe24a462c88ce89db03344c08639071a07740de85471252233c253cb7500820f6613084be871b0e3427880cd1302184448781bd036a06cc01e8955094e11c42a3898d094a172c1dc89df0eda27041ec85e50782009446444a792fe316429a81bd10320bd400884f1071a03340d98547131a277c4aa83b913021294308890f0cd6118c3b583d90b9e0e941f88768871b13c4066898103ba06f40da81b3007a129c4aa8547131a24a41dc838d0982098436e855f09e2243c31c84bf01ba01044408b7506ba222c1078b170a390d7631c82610c2202ec6cc847908d60d7438644c18d1e25fa1c6c981075e0c3420c897f0c72098406e8881092212fc0208b75071912fe2c586210e69129e06681bd130214d42a38929119e31645ba826112fe01041668a2486bb0d7443343dd8a8e247a0d3c1a700810dee66789470c0e0f241e383870a89033634480cc85bb151c42741b999ba0354524415f8a8e21c2098c0150016004c17740cd85ba07742a38929019a217c345813107ba057c238836d037201021b6c58b059a331c55141b988e206e419fc88b05072f746cc41e38fd61c5c6cc41b98ca22c1406e888101ae300469c415f92aa27d41e38cce826306f429a855303660b741c1851f0a8e24a4066868b09e226342d385af0a3207840da81b9007a1b740f1813112aa233c1c38946826324a420c897f06da185c487832309e20f441dc840d08e20a0c098815f083225fc238840d06da243c191833e83c724a420c897f06da217c30b890f064613c420589f508e20a0c0f1833f875a0cfc2bb876e867f0ee42ed87c10f861dc44ca89a507b2197437280250d3a22aa141c4710772185c07884a715ae312c3bd87730ee2174c39189a50f1a197426285eb1789078e42f892913ea11c41dc84370816243c098815f8d722ff439e863b0af619743f2876d19120f62098c95513be0ee42388c3b18961dcc3b885d3134a04c433140cd8d1606cc16e84f1037a151c4c680ed0c2e24a429a85530706147c2d385190646078c20980cd13162b5c1db85e912aa233c2bb815f0d9e26941a48463163219744bf415f821a057c440834910460cfa066c1b305ba13c40de8547131a104c066828301da19b40f181dd037200f43bd87170d5a203c66e82e30d0e36644bf40cd83660b7427881bd0a8e263407686171252243c29a85530706147c2d785190646078c0f081b5037200f43458687082625fc64086cd0f821f7c5d9810d19ba1ae40668955119e15dc2ed84c1097e0fdc3bd872318922a6a16ec5430d1225ca0ccc4ed05e506262a180ed11fe27440cc8188850b150c07688ff037a0a1437889d103320b740c4c1ef031204240f342dd850a1bc40de825318c10a160de861501da1c6416e896304c20a1414642dd934206f4278868506f50a1607489a1050a160c0de8c8d0c2a150c26b8b8f150a2d7416283e08323185440840ad96ee258c348887b05ba0b7c451825708261294076892b0cda303c0828913107218b4318877712ea150c05685870da2191c2f083f70ef61bec06581908eef129468f830f06460ccc51d83f7070615dc3bd877713821c8c3b087f313aa06cc28f85af0bb60eec47c86708f93095c5f541ab835601023a4c1d1013914461a9836509350fc625287ed0ee22f9c1dd86770bd617a428883f08e8b11cc5d746c784d20b5c523467b878a1f1c4e6890d180e0ae2332c6530d0506de26f81b716f918f667a8040871f0e0c1c7461388462ad220dc54d0a92209a0e0c4710cb9014e30882df0ebe106c63c404d864a1d440298613190a03b40df81c1009918d62c18a4c8b530a1c4e8819903dd0c5e18b8c2a8a07181c2ff83cb079a0adc582842d041e0c6400543038cba18f418144d385ea30e2224c40d07b1111606e895486170f1418544438d3a03c432343f9883e26f2193c32709950ef6224844509850eee2518c2c864f110c264431187b20ef41dd895a8617107c31a42db909a1f5a10dc25914a507162ff86490c9619ec1f34101834a1f22044c8e90256010434689290112217c08082db0436071216dc497155d0716020897310be1a3c3438981092e25840e2888b05b619344e4836306161f7415b86c717fe0c2c1f488230c0617e41a542db892e28fc4e485a90ade0adc16d860706220f9a0e2c413094a161c0ce80350582098c5e98d7911aa1c3438a8713184a1c943f687950d5626642a182d90292178c5c981d503890b6e1b582b681131a34095892911d2125c517813f151a134c14c8089016204e44888a26820324a4080888b0582098c40689730437004410d410192521a1c4c0864d0202228412b8b5712e6086e1878c3d07f1040632689c912521a3c3438981106a243c24b829711aa02b44b9830f18b2040452c4153886a0f8a056c261006a16d45ab8cab09ae32c429b880d04b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2414f8865053602bc114850f06620be442080ff07210be614f8865015e221414d8869179621ac42082290a1e0cc417c839181b221da17cc61d08460f1430989bd13b600dc1f18d53089e1b8a114c29f10ca221414d8869015e21043468883134621f431980d910ee347c0afc333078a333a057c0af10ee036442040af910a0a6c4348841053e2194057887102be08a443e87db05f21a3444142f9853e219402b886d0ffe18e42c182f908620dd438d86f303ce06d406a85d486eb1e844d2899f19da197217cc2610c72271c2c18057074e107417c89390d9e1f0c233847317660e42114c87110d2221414f886510da106c3488323065e2c7c21183c50d1a1d2c3a9874d110622f44d28639100d02be2a68885053621a4130829f0a5e1a3444180af10fa209c51285c9119e2be416681a7035e16642d0822905de21d409482b4815f21a4130829f10ca1a344418639138e1a4421a833507a200d4420886d0ffe150c0cb83ab0b062be4057846308ce11cc33d88790c5a104c43d86d105be304c43983f10f3e2dc2057c68d1106160c14f8865032e150c1308639138e1a4443687ff10ba1e9432e87df0fd61f9445e87a301aa032c5c983bf0d320dd405786b88f571eac62a49e3854212f206bc27902420af409b808701ae1b72474c09b159623a24f0c54111210efe3ff886d006a065c2c185430f4a217432e87510ec61e543f287a30196324c5cc8b9301aa251434c873b077e1d0c68148a9832e22a2264c1a70991272646c8ccb1149270e5008ba08c6314e431844ef89de08342ba498d84d22f1c5cd431196e213f427c858507ae136c188484586461d2c538483791ce108c24e838107c9143e438850f10810f6642283e2808320dc283402d805a01020dcc1b900810c5e1ec804084330c5c020412b843204aa044c2190111140e281804092df32dc0204399873201024a4cc7d00811a5e34b8040927b33dc02040e781ce010222fc21908bd001e10c8006872b0e54020490b921601020d1c1a3008120fe41f8040923708646ae408f811e0102480cd77008123f66b88040848f091c02044e189c20102314c629008115462a880408acf159c02042bd857a010247ccd37008123a669c8040919324f402048ab99360102453ccd1008111f623e804090df285c020486793c2010242cca310081026e04d804086330c64020483799460102408cb0500811e0e3c18040901f08645ff443d887a01023bbc90100811d6e58080408dcb2b3c02046db84322b4206bc0d700811b0e57e8040846b08d4020407f80fe010203ec07d008108ae1158040844f089c0204205840a0102107c20f0081083610680408b5708642d5422d845a01022cdc59b008116662cc8040845308a4020408381060102105c20b008106c610c81b0842b086410a4217842e0102119c2330081021e04380408103020402045a18b4201022d1c5a3008108c61188040846f08dc020459f8b3e01020d4c1a9008106be0d780408d3f193415b468580a22e5a123c4ef0db502160428d04840f081c0204245848a091c3eb414d829e0532117c22f008119ce320875a8153059405180a903d118b642080ed10f101b6130806d030e09fa036c26104fe0654316402d80da00b44ff8cf68c6306f458681970f6a1c8c37d801d014913266c38040896312c4264462f934a229a136c01d04da0382316c26d0d3d14a60d985288c431c643f689190ce606cc41b45f38536217a2f5c2571839176e2c38b1c89530cb429543f9970a01021fbc62b07f10d7614f8898849717d42fd85f70a9a19fc4b0423f8bbe08fc2eb41dd8a7a16d41d383ad074a129425486c309ba282c5de81ba837306bc2858031196d05463f6871909520b7c5e388590dee0542066c35d0d2206e42ed81bd0a9a033429a81b30502075c06c81dd12b20f7447d8383104e0e5c19186211299077608285431a2106e61ae80cd03721a440ee8547125907760dc81dd0a8e23d20eec1b906ba06f41fb8423124a092c346826103ba00f42a3892b0c72173c25f815f00820e3444580e7013623f417781af0636025a1fbc1b906ba06f42a6853503660cbc28c8383124906e61ae81bd0d1a1a441258323065a17ac13080350bb603340ee89171306259427a80ed082609fc38687150ee2320436a83f7029e06e22f5c1bd06ba092c196832304c21a4434685db03ba17cc31c84bf0bd517ce489862112c517ae02081bd06ba092c196832304c200d434884350bb6077401e86390b9e17ac44585f30c4221e404d831701ce23f4177462181da104c43d882905be1dec35681b88be70ba417588ff0be6262a2f5c5cf17a623fc1c6424b84c20d74348868d037a153406681dd0a6a06cc01e828103ae14a441385190bfa181421385c704960adc013854312ea25dc48386390b9e12fc1c645e18b9e0e322edc35d0bb606f42a681b30542150c2a3885b109e2764467830f086a15a43f1837a8bb717840de835d019a06cc0eb85430a8e1a442ed82a110b5176e2a689d90b5e0a84140841b06462154427861b10ae176c2f4c68d10c117861ae80cd14fd176e1dc8639094a103459d4545820a0a8a1aec35d09db150c4b943d981362eec437879a871b366405d84670a3909ae130826a86bb03344c081dd037a06d40d9803d03ae13c41c684ed0c72151c4c6892907b2) (q (ReplayFast.packedGroup 6 0x2ea1c6c54712510c5e2e780af106a243c1c683171115117607d83c508ba0322124c2490ae9113646a82cd14b62a8a1f8c1d71a9d0d2e2a3831f938a24a2181c48b015d0ace1388d5485271224057428d8bf2180c322862084730b3456d422184c20b1414941d183a2147a0e9c2d70959028e189863c812b034c047c62f13090226069885e810b0354133407b929a03b4465403192a602542a7832e805309e413b802905421e6a014c0850d1e021430584d900160a84343815f04e2235441a890f011e0224300825f00522d9c335807b027225cc2bb85690ade0c7c08a8239053a228412b80310366093a018c543006a318437886f50e3211343e2828d05be240a014c29d0062017c15080850c161364005868702be00d413888d5011e02241e880290c0217ec30288a1031e19a412b80a30226038c0e98457122225840f98137094a277c03981030cf225cc3bd85870e0e08820e9c035158a0c8c196817117f22912051c8a1006a235448789f1094a040c4b98b33014616bc2ba82490695040e18985050a6a14b40de899d0de21d92051cb3307e100c614e808f010a02241508929082e182c26c800b0d0e057c13888d5025a041445080310562074c38f87930fea063c231883502061f043e683a704ae151c44986190df6132c05181ea8063021430584d900160a8404780890c0a04dc15a802f006215bc2858a0712e5074e3b088a112520ac4081c6010c0a19a42ba83a704ae151c57a40858542023c12f81d30606118c042815f053a22841cc897e810b074c18180290566023c3038d2504ee040c042800b0c0217ec34186db0b820ec415a831f026a016e02d80b68147028c0b241d38542023c26689550d160a740e944cd82be0a844bf8639011e0a744bf825f114212de0c784be86071f74018813e80530a84047825f053a00a4181868f02be22844bf848f831e11f631c84be88ab30fc45143038d1600a614e82a1011e0c0c01481d384e222844bf88d5031e11c41b64029854209c414e808f04ee17ec302860b09b2002c34388b1097612dc09b80990fde055c014802f0062074c2b9811302160fec29588a111aa2fbc4b94303811e022414e82a10c0e097c450897f12aa063c69287351252091638987610489040e247843307c5023e0418103011e0c0c1b1c59b1201040e041851502060274266802b027e181c2478d25010a0a461d880b6811f020c28a813702060274266813f0056020c04784d1016d023e22a808f0935040e041813f026e1154158810310b2002a081c083026e0ac4119859b04e2020c28a813f026e09dc13c84cd0b8a040c0af8035054200ac158846304be15dc2b4824f0366278c267811301c625fc31c865d0fbe1c6414888d482070d8c15884550c0217ec30285c10bd611f42ba81030cd2342c24d44cd810604dc158822e88fb13342f543038c0211f4455800a8403034423885430b0600d457b857f0606256c3cf87a90df608020c8c1910de117ae2e086648b730c3c4be84c887e310342528543140e17ac3e087cb07e21e545c441df896a1d342a1841705f60e9c1a38055067a1fc43c7871b03be16e42d986190d4e2ab44a08b488c3300d40a686f71885077e25a874d0a86105c17d83a7068e1fc43e1871b032e00d45418c1f077615e42c281df12ce0b7c3eb4047808e158a309cb55098516b65e589b087231c343ef83908a1f224460d889889eb24ac60d896288cb06f433387650de61c3c56d445792220ad20a7c14f04e50e66166818f0e21057e4c0829f1502260c27a815f0a6a260430c85ad04c20a044528543019a151c29e8977125a209c19689651a2e17240c1827f0e1a1c644ea80ed1521057e4c0863302bd0d162c48cd282bf260466289811a2a25644f28a8f0d1a260c43181d70d9e25dc1a28d1f0646057c27a85ad04c20a0401a861b0b92233c4b281830aee104c076827f0e1a26443b887e519310d164f289811a2a2564547868d13061b3c4bb81d709ea218c2d68281125a143c1e280d3015e0d1420d8323163e25ec3a68399134a23cc31f8342868b260468a895913ca2a3c3468983125a0e9c43184f5083a034c057805703ae1b3c4bb85ad0502143c1a2861308ca0bd422b46cf89ea0eaa036c7df0fd61c6438b806c87f300441fc42bb8f7a191c2dd82ba8cf70c3c3d783c91809199e1658089015d18be24780ae89a7098c31f84be840b26941c841cb8396081437443458a7a13d406c8959075625dc48b883d0aee162c2c4857b0732009c317846308ce2414333892d083a0e9c02b83450e2a1d44628834709a62592317c4f501b225641d58977122e20f450c87eb0fca035406587170e9e36640c1818710361a944968741083a0e9c02b8309068d091612b858b048916b62d688d88c5b104449845d5859e1c3c31745ad8536260203ac257031e01d2287c965065e272420d42458a8e293211ec88b032e1df2057c0af110108ee12285d9047608f43eb44a183662842094cba3041609dc6a982b6824f2804602408184f20adc15c82070252049c04e8777010208da1dfc3c50f8d0e460688d2d0b5a316c46186668403065c130871909b606d43eb81730482080217ccaad163e0592114c4a1171903fe2da8639006a09840de89b7148a2fcc63d86f10f821f7c38e84dd05be214460f87450fe633ac4af40af8542) (ReplayFast.packedGroup 6 0x324a0fec5370bb2135c01a8719134208ec645825d037e1c2c37e81fd0ead053e2da87df0fce26843f6876113122dcc0a78b4087e728d40af42898fda1dc401a80ed094a104c14483f30b5e3192144c7710e3203b4252887b051227522bac0d3092d08d61f28a2b154e08d20abc3bf0086055c60484ba8ae710142b7c157097515b649a84fc85ef105c19283a70a7a11c456c82f7006a0ee46258391040a26843a685170376287a15ec12105791276092813888930ee422441378fbe1fac38b80bc817f2e0405f412d825a1272057c137015d04f609e80ae892312440574485890a02ba03fc07f015d020e04180ae892f125c0574087810e02ba24ac495015d126624c80ae824b04940574135826a02ba08fc11f015d047608e80ae8237046c0574123824602ba090c121015d12f633684bc8acb19b432c44bb8cda12ea272c66d09c9155e33685c682bf1a0c0af45538d16057a28ac5a702bd12ce259815e89db16f40af44d98d02057a267c67d02bd1336343815e89731a240af44ad8aa6057a253c65102bd122e327815e8913188c0af44838c4a057a17cc65302bd059e17c816688ff09843b340a5832e029223dc0d91151117632285ac82a318440a841dd8c1a0772185c61106150a2614486a081cf11cc073444d84ea1172145c28b1a75106e175879c880f14f43e441b98b3e06e21fac26311350fc630886f6845310341144129834e04a203ac2cb00e90b9617283f487bb150431a43cf8a86176a0dbc60d036d01060d38040878318544df41718c1a05c20acc2cd02b10ece32b83ce8433195410c41cb834e072a1d7c61707810e3e21b872e871b139c37f43598c920d621bbc4e709990dbe2a689d886c3153c2b243598b2e23da15fcbf10cf5090e0d5855680db00d4036421584862ca2102c70f040904fe09f8a1882ef124c4a440bd8fda1c9413182c5006a02f2015c299053a235411c88a0800f0e341878007078e0d840578c050111001e1c6853d119e001c2a985c9005605dc0bc818318b225fc67c836f0bfe134c15b888a80570e3429e88cf19f2172429a81d7036200ac10a830f085e0d642688946842b001c1c6853d0aa6233c2e4818319f20dbc2ff8607162631644bf818309a6222c003853d0aa60ddc10a86830db60ada10ac4b9146a026410a82be86ef154c45c8a3518510dbe62c897f19f20c3c1f3846312360db449f84d314da23521b0c48907cd0d2e01d803d13aa202a137c07d035208da0a3c1470db108661078a1a842700d431f8263170107de365865e83c300e401e81e6827f1f441bb847e8257034c06c812b015d04ee0c984db03ee09bc5c9817303c2087a081c3c70866120c1f140d799aa02ba066c46308f6028647480ae813704fc05740298c2e09a43734007805213b401480070a86254415080d900f7150c42d4029805201ec15082dd000e00a406c83dc80f70e34014c00700f62554683807b02762354066800712aa14f41c1815f03ae086406e80af0136106434784a50142222c01480111802335434f86dd18b2084c10781030f35026e1308835121e057c4bf848f10de0d2c445809b11d2035c3cd434b92320b1438c83908433186c4b0413b80f604ea09cc139015d04ee003895501b201c203dc53d03ae1a4410c813b000e0a8442a894d0826057c0eb829b1196106c03d80cd064627545eb88288277075c29e82190d221534150838302be036442b813b0bd1086614d861a827711c431c8535081a1294510878d0fbe130c2e981c081cf0dcc1b78c4e800f14f4003409395fe02ba003c0e70696057c29a813b0126001c1d786dd0a86109c4b985c9119e33e437f818312fe134c31c83611606222a049c97d09d9001e1c78219069604ec21780e70a6a075c2a18973061e17244678cf906b2001c015879b00d2189c0498a0e871f039c1a5815f11aa150c4b988cf18b233e44bf835784c2123a10cc0e70532235409d834b02be1a3c4bf85430c7225cc2e488cf12fa060c253413b81ce0d2c2a18973061e233c09d85ff0ada086422983e68433208c36e413b82be039c1a5854312e614d409d830f071e0cb44b088cf0aee08644bf835719f20ecc42f82cd14a21fac38b8adb18a50ece1c18639106a243c1b08609076e0fc438687df001d0d8612f84b686af233c2e4838312fe0d841b483c70b5618240d7825f073e0444512421981ce0d2c2a18973061e0864467413b81ce0d2c29e861f11aa033409d84ec845b235452083168277187c0af85c9119e060c2bb813b12fa316467c844d12fd04ee467830f02be04ec4bf821994c6316209dc8cf0b92187c12584a50aee060c46a844d0b9e33e411680a1015e222c24481250275039e1a581d70542039c1d9854d1a3e22da073c53506960a8419a815f03ae14f42a1869105361a3410c80e70706233c022857706ae18e4166848f14a217c413087df108e23341f8c4a508261ff21abc0ad10c1039e42d897511a2257431c8261096e039a10cc435080d039e21a835717a602bc44580e7013608643148778808b0c3c2e481a7035e2804022434b871a1a440af892506960fc41c6854d070618e432d853503ae151c40b88f50536231420d8261065e18cc1e284b7091612b4445883701ce026c31484950e6e34bc266c599127912b61e2848b1116195c304839f063606bc284448b91a6))) (q (ReplayFast.packedGroup 6 0xe74509828d0b5904ee4aa840b082632fc1f140779a3a03940e1840f0dd9010e2b7805d008500de1e2854f065a10842b787d5006d0176149845b0271000600080d300ed012e0f7828a800301dc02581d7020a082c09d800101b20fd444584b900b906362c18543032e1f043e1871901160d2c239847a80bb0be4151895504e21b0c32886270db9012e03b8223031a222c34380010c4a0be414f804b0572180415b8121024a01fc107879b0dba0174137404b8002189409d865b04f21e6c04181a9046e08bc2d2820f0562012c36e418d8276082c2c187d10fbe1c641a58687041604ec16285530b061f443f587170196098c13f818d01aa1f7c10986990fd21e543f387610e4a1c6431f8001006a041414f8a610d7e2f0c313819f047609cc35c8215088d067e105813b020a154c2c1829f0d7e0b143e887eb0e2e032c131827f031a03543ef82130d321d0c0cf81830ee21c6431f80350a6a14dc2a0861509e60ca40fb83b703da027c4c9884d175107b625683b50402174c0af849f102a25842988421065a07b2100c4cf09b213b428a809d0dba0a4c33641f58bae113c30d414d8b76175a045c9a50f42318a03bc0770972217a03bc4fb0276154c10582a10532235403b8477059e26ac4c887e5140901de09d80010aa6082c1fa888b00ee118c238809b0c2e163c4aa4077841604ec41a88d50002160c2a983f505ca12b444582f90a86243c0cb803503ae196c42e879500ee24a42ae800d074e022c5c984f709aa179c32e87df0fd61f9c38c86fb0ec2175c250826c811724a41d38543106a00d43cf87a30e321f141ee85d704b616bc0a08c9d02bd01de0cb885d0f2a20d446a858307ea0b94256888b0c4a150c487803500ee19743d287df0fd61f943f387190df61e8c3b08b71172613dc01284d5011625544fa826d01c2189c14781b301720a4c3cd86dd071e083c28a84a908ad022e012823b006a03441ea869d0576022c0a68141098901de41a88d50b060fd417284ad1116189417c8543121e065c01a85e717321e7c3d487190df601dc4aa89f50c4e0a3c4e7829303661ddc36e879b041e109c28a838f02be14ac1fe845680ef150c2c181970bce2e643d187c50f3e1c6411d87e50c760fd417280df04020e9418085d70bbe0de42dd825b03ea01da172c197037a2a1417287d7115a27522c7c08306d513ee4fd89fd1085115607181071419112e25684270a2a147a1c3c44b013906461308543032e135c0de82e5148a04241428d23078a108c0c842e589ae1c6c38f87a10d561d746b78b9885830a7c45142238536309210fc64f1145080e24a86dc83eb1ce435a413b897201e6266897e80970e1c09e400189720002010c2cd0755006e2a182570b0e0b040eb819d006a21846bc85db0e1a1c4c38187190d56266409d8225043e164c22a85e300961a140fa801b00f22f0c35b4001899a00044bf82cd0756082a000c687099a082c0ce8553053a0a7c341890f12fe1c4c4c88591059a1c144cc87e50d7e0f440ac865f0fa2163c6208af70bce1aec27d87010a820b940008021044a088c12882028d170b4c3ac468984d22134463428b85c60a2c35c468789722282341ca61154625fa1eec92907ba25fa2f5c2f90bd51a0653187dd14d60f9a33ec48912c119ee1af867984f20af2336c11f08c1199608f813881ef10ac07b465981061e6a147cc070c2d0506130823b02ca050c0a0828e8ca7145410c4651824a0ae205bc1250db9018e04e8063016d193e14f897e87870f0c42646359a260ada30dc5af02bd180630d86010139189617c88108c2f186c300861701351446105892513c1082e4b9820b0542034c42d444b89da057a105c9730536194c105863511a209843278975091e22721c4c0af05720e24041839f0935081e092811d09360274103875a841725cc68c82a110b6082c47586530ca2189c22588e712ba2f4c5b2444b9a320a8442d864f12ea082c47582c504c6194c31c8651006a241c41684630526286414180bb16161f7c3f480cb01aa23442af87250fda1e540a48b7f052e22740c3844b164e111e1d68163055a111c34d420b8ca6194432784bd1a32189c1058625027228e40928b0a8417346431382931616195410788110eee0adc15a8607026a08bc2e289f280fb01fc04d80af024a048424d875b00fa082c2884653897225ca312c1390136048431246518d2225ca327c68d12e518f624b8aae8ad715ac2b48830828f30bc0a3422b824a04f411582b48c6b0a7c4b941eb929e07aa314c75912b6039466e4627892a021c04d462581061de2311c121015d188615c811d0139186e17c861a8c030be4300461b823a0ae230bc07f013918564b9854112510df6256851509160924295407d80fa0e1c1be8cbb046d182e150897e8c03081c15b45f1810620443db82790bd7048415c444b806a0b640a48922883f18bc20f8d4b013506661e28d250ade010c1b0854f073e066422542178cd6192410b45db93221e8c34a42f3801604c400a801305e614aa2e9c4ad0bfa129c24581310a25171e253848b0db91706160888a82af10840ab456f877e15bc02145bd9b2625822d6c49f01c621fa2d3c1971486267a2bfc5770b1606ac28343558526280a032c355069e01941da41fd8b06197c3a28af70fa214dc0ac85d7075a07f43cf825d84fa) (q (ReplayFast.packedGroup 6 0x2ae130820b01be018c1e8800d01ee150c01a8a41106a243c00080ab132a1e84068831107a60c040598643032502ce00680010416018c00d89c70dc2136c4a2869d09461cc436282d1073a045c3fb87950ac502ae130820b01be018c1e8800d01ee150c01a8835121e25fc000871b0de61e3c3f880a50b7e01ec5c484c50156064c1f889c702c901ee494801b10be018c000849f094a25844d4854f065a23b41ff8ac501c617fc1e58a1309c2222c6a382b7041e2fda006c0d9041602cc066819700c611c40008639026a01ec00685830f4a213c0e0808b05ea1f7c3f287c30f4629545cc854d0a5e13545108857085223c419685af1ac20d3a09ac2a1019b018c000865b097902ce1e880da80c702cc031869112a9018e12e82a10036097401a80010416085414c88d504d6290406e868f12fe18e406687a51a02150c4d182fb011624a438d86f3014210ec248848509a2273c36e81b3041e0ad408e81350386018a10ac001111609ac520820b0d1e25fc16282151b3100de000855d0f020cbc01b426b93f609763488d06844b19e43cd4201810e080209bc0010416256c34c867316de096c3af4037806e1462059c1370036082c05984330542089431781c909820fd4445424f859e26aa126c5ff1021054e500815284471c641858a9b12c102ce11280b304460b14445824d00361b0c317829b0c4e02de05b8138849b02cc09b8223058a222c11281d7003618bc0e484310545089605982cf0447082c09b83ab0165086e30e828484271954408411b852a046c3a441d581de110a0e4c90d1022084a09bc1370d22228209bc29d039210bc00d800104160a7c42f890f106a2984260858301a618bc0ea888b0fa20b5c09b41d583aa084a10ac9a717f5084e04d83e90272020c09082ec83930a740e4868f0c9d084604d86270403311c2f841c98036072416782c50c5e222c14f81f783aa04e404d81210cb1075640886e50cae195404386dc8393088c00d800104162fec3ef87eb13421c5c0ea829f10be24a4069862f0136189c20f813900fe2584092811d013a2a540e486dc83ab1c641a587ed0e4a000401a801b1116236c110869114c106a6228819d8ae60ffa0c9c01b00021904322873281b727ec06d8d0e82b31f0c3d0825c81ef036c07b88a081b70a7c0ea4077854224a2010c19d1251006e00d820b004201da00dc213041601dc2a182570326036c2c3815907a20a8400d83a716360f3c0d488608037036c00d89c482b301dc10585430326161c0ac83a7140e0f3c4ab81a983ee1f120acc0db0036247c06c896a80ef082c03b801b035205644488297118905662a0815880ef084c06d848d01b60b0406d821105420f4400d819d0cce080414f888d100601dc42142138d22036a108c0db053e225c1508d0c8403036c00d89ac833b0a7c28840db81b6082c010819c8393072410881c38ab6093a0cec1c301b725fc347820b0b0e006c49483a70c2a067412b85df0f8a064c06d897f07a207de33385da833b25fc347801b1252298406d897f07a2185441a890f0cce01dc27d4185945227b45a4407784160e9c0008cb104c206743088587083a09fc2ed89090e1a1c5438987910f8a1fcc38c86d51332086c11f861909fa13dc49b82ff09b601dc34c40db803624a4000820b12aa036c31c818483db18443af8ac6830b06741668be881b725540ea897f0416006c4948a070d1d01d614e86be8037000410580db003618e40f6401b83ee06141e880db00360cd4346829b107201d446b41f7821e036a0c2c0db00360a8459180dd0035036e0fb82010036022419a801b106a0f4462980758596082c2a182570326161c56d82610bb6169c38980db019e1c0c3558075030a1cea100c445003507de00d81ef81a613ea0abc15712c107560ff84fa8037000400d8639041607540f6c19d059a1b5c3f5871705360a7c55183ab1111075600d820b0042006c0e1ca6103530004135820a81671a3c348897e8037006c348801b09810126418856b072e00de1268556803701240008335041602cc15081a903ae2ccc14d868d10c2006c0568037111506a6059810f853e03de34688a28167082c0ce804907a2161c4bf89430cce02cc12b85430bb61c0c112807380e6026a059c00104162284530826109f620344d785330e1a0a2402ccaaf12c1012602481ff00b2325202fc29f112d016606c8049809217a442f404993ba0cd410581a9038627e4150890f106a25fc4aa804912c2277c6298001094a095c105819d01be034402f8ab3030a1a643a186b1065201642f286a903a9017e1dc8001094a082c37886f30df21dc444987a10f2a22cc1eb80aa8093082c000832d08560a8414c88d500921704326826106c2153c4aa8835121e0674059846306062fdc2af805f01ee044c0f784bb01c6037c5628cdb0c42027c087879f0e3207b43ec410f8002082c2c38b5909fa179c17a8301138e0d4450583a10c260f3a02fc42b021e017c2028a3905e107be21580010416161c07b81130976038c5628cdb0c42027c1ea8a4f0f3e1c643ec80df03db034402940b38c9a10ac19680010272026c08e8125064212ec476810f0cd60d441c580b3076901261308257033a161c56d85a70bb61c4c17a87c50d560f3c0248ab2838700041058b3309f506a62a189f8833f0cb43f6871905ae) (ReplayFast.packedGroup 6 0xa6c0788c251482082c2a18497106a00d404582630002191402380630502041400680370aee138422083c707c6298c17a899f0b4e1e7c3d487a30fda1bec3e28b6d16fe035406580a5113e1a6432384db11c60fac5a98be7087e0a9c2d78349069a14a40b940378042187c01c829b184a075c07884970cd617f4324803b038a00da01dc01b0072008414d80f1092e19ac51f8087184a075c04582a50c7a157433586490bfa187c34b81d1042d008601c803b0002018c01c8021003603c40458645092e011c105861105ae09a44e38bcb17a601ec2bb85a30b36026438c87250fda03341a58bc31232284c6178673015606d4072808c8133150c3cf80f3133e17fc17a868080f700040318bd31796092c16b81d70c8a1a3433589610bfa192c2b7855d125201664198017083a015c42240218072008401dc68d11a90086023803901e2006c0458021013215dc02c803b10060a7c41a405980020b5c1318063169e26d43fc83ad0e460354463403b803600e4078808b00020b5c023806317a6008404c859b0b4615dc1058035092e196c125805901ce0e9c07b874b0f1a1e7c3e080d5047e00ec3fc872300f500ee0008063074e175c2d985df047e1074006801b16da30bc01d87090902029c1b88ca081ef000416b864500361c6439287ed1232284c5bf839d0d2619cc0d980e5093e16bc17987b9022a0abc0b780d5164d039e448829f125101660878058819b196c346831f033e2582010c00100c6196c10585370a82008408788d517a6055a04cc00100c600e4023801b01e2022c32282a5092e196c082800d0d1a19ac46a85ff0bea192c51f8bd3010e258410b823314ea02640f9831f0c2a12ec09d83e7027a0e9c17a8115139a0abc20487290646330a045c49711161a346a3822b09c101ee48c8d650f1100e601c806300020a6c25e403b80c6006c265823f0bbe058c384803f102d00e601c821f007200ec24688d4807700e401a803b0416135c29b807b06962fe45c7407b800216d410585370b06135c03186390036053c5fd815903f9010e050862705261b7201dc047003603dc01c80010416160c01d8043004e1f443ef87eb0e321c943f6871706960882021c20b0b06011c03180010c72022c231865d0fbe1c641a5893908b20a241ae80630002010c4d6403d8a3a02f201dc063097a000201cc04701ee0004105803911ae25fc130803b09ae064410d8bf2807725fc000806311ae153401d864505ae2f4c4b18423078a27ac3a583e3052606a42b78323163e24aa01dc97f1116006c10082110c4e02bc49d8c470242083c109822f0b8a27dc15b40398072082c29c80010c1a135c0318639008e065c01d880b0b0606341fa85b51732274c170403b8416268c0004039808e03dc084804700c6000431c820b07ea222c01c880b019a233420984a50076118c045403b8416150c2c18063000218e400687a50cba24e406580d501ce1f9439d87a3172500e603180010416160c2a1818d113e18e4066807b007600e401e899a80f7082c06580d500c601ec23980010c7209844e3803508f61c6c379878700a60a1c0c4408b8036072409c809b086a04840418aa708de09341f3407b8416150c2c1819700f6022c37981e08213011c0eb854481ef0034031800104162084465895701b618442c1854304c2063444f807b08ce11cc23d80d501961c6c37987f1026e1e1c02981b50212348a03dc0010c7209844e3820b0a86065c2c186110cba022c06580d50fca1c6c37987a30f0e014c5c985a8808f01ec0238ce101ee1a3442f40f781e2125c00d80630002082c15080a10c4e364c4458a3f12c219ac64b857709c21fc41e387a109f603ce2a188ba81e3196c0068c9512a9011e27d8047016720d415087fa808f000403b8063008e02cc0008639001a082c42a885f10ae033621183c511ce0f9423182f50f49011e00d800d00ee018c67080010416065c2f0888b0c7200d425280470816104406688550a86160c1ba871b0f1e1f0c3f881c9113e118c0f681410f4a1cf42638025074a0c12066c00100c602ce15084bc808f01dc00d80630002082c0cb85e104c2129431c80350a86011c2c189c7074e313c5f6846708e616cc3ab80ab03da1d643af87f90fee03c43918763130d02ae105854300c6096c44f80550f9a1bec55940778c162182023c20b0a86006c130888b000200d400680630c72160c4e3807710aa217c4278435008e072203bc077000218e400d8035001a018c10589f505422554116804786ea118c3c787f1008d029637586b900a2096c5ce407b853217ca006c0d900f61a3403d800d18ad01ee1e881ff01ba217c629801b00020f44031800d01ee29044bf8835121e082c2a180ab014a118c050888b179601ec3d080d101be0f5a03dc0010e361fc403d839c814b018c1e8800d01ee243c41a801b0156082c2a18261148225fc00080a513be2584059870f0f42037c13f80d107a60f544cf84f90b0a179c26d89450d3a1a6425186c50e621b24168839d022e1fe40798996816724a442f801b0002082c38d87ad0fe204cc1b0807b073a222c32688110f360284041836317ed02ae0318001041612d40ef87ad02650296130820b01be018c1e8800d01ee150c520883512fe0004055827f0e1a1c5438987190fda224c3ca86ab014a01ec26283f10ac5)))) (q (q (ReplayFast.packedGroup 6 0x98441a810507a200f4167898f156e11dc3f287e90e9e1e545a48cbf12c2092c4fd84251b2606a4003806d07ca0c8c0ed8886807b0a7401e82c51116010c1078115046100f6450800703a224a41d38261106a18e4082803507a200f45288a9f0fbe1fac38c87170df609fc0c381d904d900f601e88a10c4e074449483a7106a07f41e885770af60a1c04c82f505e6102c2088355197e258412586dd033a2974048852501761e6c5d5888a85e7001c1308835020a00d41e882f30fbe1fac3f287190e2e1bec3a7827f068e061c0ed826c85e720d431c8af3125e118c52e831701422584635888b01de0b5c3078a12807b20d40fe821f03120a242bb80430882294444587df05ae00f2144c10903120552048c4250a9e03d45708355022612ec048802c801300244bf4223831e305a004c0090446060c46a826108f9088e42f80d30012235413081d11252217c41a82cd0c7200d40fe83d10b16123c25f8a511142062c0cd87df0fd2080408b81ff0f2a042406580b50b56157c2b4800d006226e417682890446222c090827918510a260f883a705120ef45fa4009801206ac151400990be034c0e882eb00120a8a178c65704b5088e16b822280130024100818905e10bae15181fd0402045c175879a85e3080401881a31092155a175c25d040206240aa8293024604e2000c57f00010ba6415800085cf0ddc00040fd81fa0002051c0a300010b961ac800085a33394000424384860002003c007000101160228000825304a400042bf857e0002006c00d08350b2e5898000858316e400042b988ba00020e5c1cb000100b60168000835f06bc00042b58aa200020d5c1ab00010ace3aa8000855f2fc400042a7887a000214ac59f00010a3e4648000851b33e4000428b872a00020dcc1b900010a1e49e8000850b219c0004041808200020d3c1a7000109ce1bd800084df28ec000426b87f20002134cccf000109764858000835b06b4000425b915e0002127c503000104060808000849b25bc000423f9002000211ec8cf000100460088000846b25f40004233939600020d0c00d034108b61ed8000817f003405f421f8bda000210dc36f000108661c6800080cf019c00042179296000210ac8130001084620c80008417249c00042018a9600020ffc971000107f61c1800083df206400041ed8da600020f0c00d0611077e296800083a3172400041c9900a00020e2c9470001070e2e18000838320ec00041a58d7a00020cfc4c9000106662a48000812f025c00041978ede00020c9cabf000106466a98000831b23f400041898ace00020becc21000105de68f800082e73514000416f91f200020b2c9150001056651e80008217042c000415782fa00020aac81f0001053e18c800082831e0c000413b942a000209bcc59000104d65b3800082670034271411b911e000208bca5f000104562cc8000821f165c00041098a12000207bc4ff000103ce0d2800081e30c4c00040e7801a0c1a06dc5a1000103362ce8000816b0c5400040b38a020002055c31b0001029e2828000814b141c00040998a160002046c50d0001022e274800080f7139c0004077861a0002038c30f0001018e2ac800080a31554000404782aa12ea01dc9850272026c061808300fe20242378275023500de1e382b2804300041c1850b06fa207a00dc001070624f409482191aa628042758608800b10cc31781391376072452b80b5000900362788001806e000414d8001008e01c2000c00d0036008400089551196018c06d820b032e173c64a401b8036011c670401b80760144150801b0d1a008400080630416065c2e7808a80371a3410585370002018c26b80210036011c03b80b30c721acc2c1814e80a3082c01d84d700020084031883500a2065c29c81330b6a034c3da87ad0f66207431886fb0f421e541d38a6709f20cec5bc403b804200ec0698ce0807700ec03d868d05420084045c0d310c101ee0288001006a008400680630416011c42f807b047a222c386864505ae1c643f687d9145219d40718cbf12c2127c1df88b480f7011c42f80510416000401a803b12fe018c0cb807b12c2129404589290822023401080630e1a1e3423f408d80c6104400d8001007625fc1d384a50416150c41a81970fda02345a4878f0f2602643d08761163219a45b882190b5e19dc1dd85d70bba0b7c2c2896681331e3c3d0801b0416351c2bb84e1078e03ca046c7ed0e32018c1d3801b000219340bb820b0a86065c010846308ea11a46a385770b3602ac34082f5133e15b43d38c130f2a1862045c00d13ea006c326817710220f646048b190cd21ddc10788a7165e08ca03dc01b0002018c1e28425033228b411a8b1880a313ec023c0d3004100ee10580010042018c35987eb0e2e093c0f740398eb218a40da89d08043008401bc90f05421a3414d88c104c2082c01a884b0002018c00688fb05d60ba41738913167e18e42c187df0dc219743b984631316239c47f40218036018c000820b008e00e401080f1092e022c01a829b106a30942a18a41006e00ec6478d090f3e094c12d89a10fda06dc5b680d5124500ee10584d70a8600d400080630aee19ac2ff805116da00ea028c7f10f422f5201dc20b0af2161400085b50a8619140318b7f16e60eec6758a0b165617740288cd70f9900de00d80390042) (q (ReplayFast.packedGroup 6 0x5c3468000802f000425c80010536005c423826110c218e400d8577053e210c25b803701b6045444582090cae00f200dc0010536005c430884704c206940c1847d000209bc05a81a50066060c348829b002e218442587fb108e069c3d885cf0bc218cc44583550eed005e00084b90002006c0228577053e01ac31c82cd0cbe1f7c3f58717002e016444540178a9a06640fe801714e62222035c29f0aee066434881fd1146063c12b806b12560124056406b8a8e2c6a02cc19903fa016451c8b0304be09e423e835f030602ac08440598332153414f81fd0b56246c05a8c39012e158410b832e808b006c000854d033207f411e81a504de00cc14f81b10ac205d40bc832f043618cc33f81910ae215942298a02803700040cc854d03fa006c06d8115053e011402c803d0322195c04b81310ac101664458645053e006c0cc854d0d2207f403588d71256228c16b805880d722fc445829f0aee1a4401a87d1058a00dc3ef87eb0fce202c46088c511121c943f687170ec2151c16c814901ee361201ec03d053e15340cc81fd10221dfc17783b3026100f605581af012d00de2a6819903fa1f4400b87de803706642a6869103fa08f40d28287051609bc0c181a70ac202d42e28a0106460cbc31980370cfe0644445803d0036235a01ecc69050500de0628279180e07ec4458463089e04b414189e9003724ac45181d31ae5000601b84cd006e00044bf885f0036154c1408a61031e0b34003861f03fa00f42bb82571636134c494888b03be09c417c867f008e01ac3e685d90b5e0adc407851e80d70be40c787070c69011e17c851507e630a201ec28114c2063c003823d1252162c12b8b1a803700dc2a9885f000200dc30f81fd00360a341e384a70c1232e405581af0212034c01e401b85022984003861f03fa08f414389291972015c20e83a7002a182431b801b0306011a00ac3c7140205040e781a7048e005201bc90f000200dc2f9806b125204ac004403b8022125c335403780020a044bf8a6110be18e401b82cd031e00ec05f857704ae034c504862f00e502fe166828114c208f4494858b18da088a01dc28114c2063c16680070c7220d401a803b0aee29443ef87eb0fce1fb438b86fb0ec229cc13f80cb04ca03543b28ce905c100ee166828114c2001c11e8be1125100de42f800112fe00dc069862f007500de1408a61000e20d401a861f03fa02fc2bb828d006e222c3e887df0fd61f9c3f687170ec22dfc5b68d9901ef032c44f866e817f0a0453080070c72187c0fe823d050e24a465c841d00ae0e9c00d8183034e2804304804781a6011c1f3819305ea222c1a38a971b31011e2318453092a0a0c36e86551115006e11e8929074e0a045308007106a00d40fe809905ea0d1c3a587530e9a1c5c4d287450036222c16282631b32316c63a8195030e02fa00dc1fd013202d405282871972187c01b801b0db900c613a83c5006203ec6528047019101e605581c6806311341b24001921e00040188078816709e42f54031800a217c018806b025624a2035c071047a298c09b403190be00262ba826a8003243c32d8001000a154a000c8d5000a0004004818310be098425681fd006224a401081ad0792134c25f888b0c6e2e82018caa30e1a1dc438c8261095a07f40ef82cb12c203b44ea81b30a320c8c66484be8013217c06981af034e060c25680f702060a340af80b3038e118c24a82830dba194c445400184c200140e8892900020024010c8a1048a08e2004c1d1125207c441a84ad006a07f41e88201022e07fc08480b50b8e02442d583a70062144c2af835f14020cbc05c811b07d609e444584d30c7e0b1c0c5819b0fca1fa400686a50dce1e541de86c08003000416782c511161894175400190be034c42f81d1125200044508057000e0e9c0f881fd00d60a3404c802105ea055419783470ca60f143a5874d0e9e222c38c89a50f8a18fc004834280d7217c0e8892900ae001c1d381f1095a07f425383c7052600f430483e7043e0b441cf82f50aee222c1a38bcd0fa100060e8892910be12b40fe8201022e000414282890fc2171c1e381030c12068c0bf806b016208ba0afc1af034e06ac25681fd0ac20bbc0c680a702aa122c28a82490895040e50084a705260d541b2843f024612cc23040f7835e069c50081ab03fa01c411e81df07ce036c08a8561052604c2070c09907ca1f8c08a8d82807b07441aa803d087d00260e881fd087e002401e80e108c60f7c3318577013103861e284ad03fa0f9c0aa80f7091614541be83fb02bd00f61e281fd094e0a4c259867f07ce118416880f7018e0bb40bf8230801307440fe8109043e0a2405583df0aee129c3e8823b0cfe1eec1b588df0bad00164bf800911aa00f40024091840207f40ff81090ad202d42d5400584c200142478d80800b10cc1308005059e02440c181a70e22118c0b94091886620d40fe8103051a0a24143809902aa024423180bb1116084c00d82790f3502460fe8173180e243410681810a4613ba002c4330c5e0714002403d91aa00241308835007a060c2e7847d0bc2069c0d7888b044a010a01ec261106a04140fe83d103a224a401e82cd0b16123c23e8a511142062c0cd87e90402045c0ff8795021202d42d583690ad200c43cd80b901c211dc0968b490b7900f60e88929074e) (ReplayFast.packedGroup 6 0x374494829d1142151c12b818f074e00044aa84170c2200444878835005a19ac2318bf7093228e4035802f12c20ee42528b4918961dac3cc833919ad00be00c80110cd612641d883030066151c1d3854f00b6042c017805280b7153c00c80110cd612641d883030066151c1d380011a56014e057811d0976034402d860705620b942d785210ab61774204809d0f82038c04f871900a61f6202dc01119b6016c310406b863a06c4085402d819a04dc181802c8067004403b866a8007005446a8261000225540fe833503be000c44585c105ae191401989610a9e0cb441940338c8a0b5c30883b9192e1fe43f887f70e5a1b843b186c71ab617940fc83290e8e04ca001c00d0422077c19a88d50002255448788350092228400189610772103425280dd005a118c5fb855f021e07bc17a84490ed61da41d283ad0ee2224c477402d826a02da00ac001001a23544aa829504d6118c00a8929082e01dc035888b05ae19140c289610d7e00b4046849f01ba09ac0198bf6811b309c4f6839c80d700044aa80dd00d501de00081fd03de0e040be406b801a09ac00881fd17ee20440dc867a802b00341358463051e228414a88d50002255419a81df002a07bc4b082f50772103425284490ed61da41d68771112622ca02ec109014a0bd42bb8bce80b32f3432e400d80922284000895512fe11c446a800d008f063c1b6400d8092017415188a111aa00044aa80dd12fe00d4000895508e2243c41a800d1252105c2a3802911160b141418391040a034438c878f0f8631ac53b898d0576191c2bd889e80530be40508047071100364bf810500022554238890f106a0cd40ef8059111618fc1628283143206540c387e501a21a943b6874100d625841dc8029089200341ad80e680d70fac0e181b300d9017602488a111aa0984000895512fe11c4035839911aa25fc02488a10002255406e826108e2243c41a80bb11160174494808d00ee2582046c3a70a8e105c31c803508e20ee425285cb0ba21b9c3b58c4f18961bd417e857b067203445cf800c80ef01dc0d381af0f360f340908279151501de00080a100e60a3424d8087046d01d60d3815880b3028403980590936069c0d780870c460d4a039c657024a0e22002c54f07d60e9c2a3841701ba11c45798391040a01b43f5874d0f1e1f0c0d98151000a279a02ec90f1142235441a800112aa11c405d888b0c7209840fe833503be01744b083b9081a12942e589c70eda27044598449075a0bd46278577014d01ae02482a280bb07f40ef81c91062070c40881cd15a5016610a849a80ab000435f4049800201d2023c07d040d011606d8196807b01dc046400583fa146428f83230b5e33cc60f825302cd000e00280028067153c15383cd01ea08fc20480c70a4202bc11382e4805b00040fe8099003734ac12640178696232c11088e4802b0a2c001400583fa077c02440038a9e07f40ef832d0ac207b2000c0010542005c002868f000613340024003805a24a4002800307a2199c46a8011006604dc00d88a1002a2584335846316921e6438b8ada802b000c002802d07a2199c0008425078a005444581d30e1a2b6a019c005005a24a41d388d5121e000c00884870066258400d88a1000e095c01e85df0aee19aa01ec257031e104425287c10f9a1f2c38c87710fda1bec3ca83af0c3207ac3b24033800a121c6c98000805b000415f8003000a0004038843703be074410882191446117a00ac00103fa10942a783c500b2055c0164003800a07f414a82870006187c65c8015047d008e24b826a8007001414a823d051e00041e884cd04d61a3c01d8463090e20d448788d5114224a458c8261000e0e9c2af80331116191416b89c7030a258465f824b084a06740e983230e1a1d2c16181fd1b0a09540c18023030e033c04c8003164e0bd437786c706821ca438e8054806700141358493090e0a540fe828702521ddc3cd402d800207f4212854f12d20672015c4630505001600b800480430b1431f826308ee0b242ea82830fbe1e3c0118187019e1c9448e84cb0d3a04bc0ad82ad055609043234005804200142a94021805a25fc010888b058e1fac38b897f00560002010c02d12fe2354002803d004200cc494403d85f212b40fe8201022e00f4048851501e62804304839f04f205541a985ab014d00f60fe851300020afc08b8953007a0cba019c2f9095a00040fe8437047a077c0e88561065a09a41398607008d00b6002855312fe0014022888b11aa243c41a84ad00020f440fe801b00662284494800700d60174313828d0b8e09ec143851506fa13bc500832f05de182421280f5018e044c05780b1005901ae1d382c504c200d423b82c90baa0a0c3f5871b0e9a1f0c0118187019e1c5c53b8c6b176e1a943de87430dd61d0402a806b03c20d6c1b9814c80d70d1c1a08411065501164bf8005006624a41d384ad008a228400382f9121e20d40fe881100d60a3414389c30f3501ae25681fd00d601742ea87c280bb12b425382930cca017404d807f070d015601a8a7700aa237416d406b85f220441e383b30c120d9414382d10aee07d202cc3c707660bc40ab8364808b07f410081170356097441f828907660bb201ec5950cfd00ce000843703be07440af83c704d1006e14e8000800b001400bc2990001001648780048003))) (q (q (ReplayFast.packedGroup 6 0x235448788350b6a001c00680451141003614e8008800f000446a800712aa002414e88a11796222c06e800c800f0004004800307a201c40338437055e22845118007026e026423281af034e049a004c0090d1e000a004c003099a002435f400d8006004414a826b10222fdc03d80a30449002600180090596258442f84a501a6000461280230076095c2bb813713ae00b456a4009800200341e8800310be2354450853d08ca0022006c0030566217c069800c80070054348897f003e005400b8003059e1114000807100ce08d415788a1080e0b0414680a3024d007e2a98015802a0a84001801518e60004013829f02ed00564bf8001002e000c020852712c2111414c80011b02001c167890f106a11dc082833511aa06f4023800104c206f416784770baa005438d87ad0f1e2914574814b01de0fb41f781bb0a36179c33087eb0e2e2edc0b086b8802b000423b85d50e361bcc3c78a4515d224740a580ef002a094c1f0864718d60a0a00ac001037a005400f86af03d1011e0008af3094a26743ef404180060b2c22240178112000e00182a100061a4400184b90006005c02080010b6a244c41c829b053e235c451804584c206f40c782570a7a079437886f30dea26844ce870f0f8a077410e89b28083000400b800300820ccc0228001059a18e42da858b0cbe1f7c3f68be710ae03644a6404580a201c421a817702ca01940808061092a054a020c001059a0a7c16584071a1d00be06c8896802f000c14d8003002e011c017888b03ae0154020402f805e014a020c0010006005c02880450666010456f849b15ce1814024839e8083000c00b805100fa04e404d8121024a020c174804100d20d9a022c003002e014430e824f00b2011409c4059939a047409284bb08050156319800280a7211c06c88ca808f000c00b829f1a1d01160578073010e126a00bc05100e210d40228177002e0192022c001004f0b2c1994003804e000c4bf855300020114166840713f5011614e88a1053200f646a802f1116028424884850dba0a343bb820f054e08c2017cbcb0001009e001897f004e0a64017847111aa011c4fd402f800204144aa84fb000e095c2d88c52804f000401a897f121e20d40018105053a009c01788a112aa23540de847104c214f425e802911160b1431f8a1902d6081403682d305aa034406f86f30f1e0ee420680a90f9e32d41148384805f0a64001402780e210dc15782690fc631dc31383550c0e0f2469382a701c1000e683800312a9005e0d5806301b600f2001c003004e25fc612802f002e063c269888b005a011451c8202808b2abc0388044805f3094165802f059a063c0298463092a0a4c36e833f0002309432a8037080e120a029cc25005e063c1658071008a134c445402f80e20014231849505260a3436e807b05ce0d7c04c802f057a060c19f404587ce064c2fc803780022994061817a804f000c151401780e2067c1e3829307cd004e2fe860500f6349a002c3e70bf20f9c3ee86030bfe0f1c500828705ce036c693400392fe000c0eb8a61001a001403d84630466060c1b6400d81260016038822d07ce0f240d6400380c606ac09d8285031217dc2fe86051a4e0a4c116400180061a340028001001a31ca002c0050536000a002c003001a0014348400d8542000a002c003097200040018027001a00dc00288611256014c10588a3064625ea002c00303320b3419b80d9108e212c3fd829f10ae213c0028842801b009c0018001053e082c191801701b22184423884b0ff6210c16e884f08e218e420b83a70176222c00681af012e069417a857700b20cf2006c0030332004c00680db010e0d4c1378121070204f200bc001004e000c14f820b064606640fe88fb1196255c48f8855112e18e42a383a7083a015c58f874b0ea61c6439287ed117a1c5c00b80d5008a06bc0d2816f00ba118c11540458002247c0018b1f0ea61bec02b854711f606640e0800d03061efc0f3897901721cfa013c027006e014c06c8861108e0d5c421403780060004465895704c2123c02f4027800606640fe8045009200dc009802700a60364430884710961fec42186a3000615340cc82b90721014e14f80028027000c0cc81fd002609e413b82ed05de0152009c0030a9a07f402982bd0766004a029c003033207f402986550cae010409882ed00ab090c3bf405380061534408842c806f07f400181990092011400088fb1042232c4ab8053004e00dc2f0857703060692029c0030a9a00040fe87d310221efc13c82bd0766349a001c00300a9012607881af021100ce08c8cf080070a64001400b829e002a017c275054e0262016c27101ad000e01680030aa500b6001868f12fe18e4000895511aa243c41a826100922284016888b058a0b5c247839101ba02ec38c8725017a11ac019402d805e2354450826100022554001848f01ba0a3405084910dba083c0168230805f235445082610c7200044aa890f106a1104017888b058a0b5c247839101ba02ec38c8725017a00ce23c8a1313220304584402f8002255400180dd090a1272016c679054d00560da818703c9003600081fd00e9000e00684cd11aa1844000895504c20054001888b0b820b5c3228055020a01244508a730e1a037438c87250fda284c1558c97028d000e00089550006005446a800d00aa) (ReplayFast.packedGroup 6 0x15ec3d583c08007001c001884f0006036448f4007800a0a6c00080090006001419880070026306c42b88ff104a1074006870f134a003c00b40138002002400180050662001c5ef884f11ea205c49084a501da104c2f7870d0fbe003c4e240098002000c0028331000e00240098c1b01a6215a00bc68d09e9004e069884e8013000400180050662001c5ef802309ea18e40048c1b0026215a00ac0010c721d142c487e70ec23152009c0010046001460d800309ea004c412853b0c7216d45ef803501aa032c13e829f0a1e14fc37886f313421fb44d283c107761d141c240138002107460d882511fe14ec1d380050c7216d40018bdf04c22f942bd8589053e143c1cd89c701fe0b7c008c0e5006a0354083800b0d9a1bc43c683270071002e00085b513421fb40db83bb12b5002600085b5000a000c427892101da2f9c3fc8723148a26b2003c61d078a108c0d483e2800b00142a980090532001400480010b6a002c46a8105006a000c494890f106a1a3c4bf8639059e27ec0de85d507361eb43f882df02e219c4192806d000d002e347897f0016004c4fd400b807a27ea004c0050982002c612800500261afc00085b50c72217c0018929184a015c3cb8035121e20d419880110baa1eb43a687f10ce2127c1fb8961064a1054004896c802700041668406802300040018c2503ae0dfc42f8929011e258420a84ab0c4e18bc1e8890f0136028409c807f0106222c65c80110dba157c0c4813f0306078a008c123023e0d940e5809c8017001426082a30002000c49480050b6a235442f800b12c203b420a8c3109561f7c06984390d7e243c1e8862f03ee222c1628c5b027d002e002885f012a1afa004cb3d0a2e06ec1d1400788da316c20084ae800b001400384cc800b00240038c53000a000c49489fb000225fc1d3890f106a06f42ea871b0de61f0c5228ae910a231740a582e3004210440084005853200044bf8003125214ec46a89fb105e000400189fb03ae0dfc46a897f1252243c41a800b11160b1400882f712aa10440008325058a06f4130853b006a1dd456480ef000a1d2c3a9874d13421bec4d2851b003a0d141c24005800206f4130853b0eea0c9400983a718a218b4679804f05ea00140ea401380020b4c2db8b46800b05a40c3802b0009004600082c5037a0414487883512c201b452e8a18801700a405084950526010c3bb82a70311002600384cd0002217c00189290a76001c4bf8009184a002c2c58257031e2c6a005c0010006217c61280d303ae0dfc241890f106a002c4458263058a00443f48715068a316c065827f18d60e4a008c00110be03644aa863f058a098c49483a703e2015c29d890f106a0cc436a87510f2a0d1c62882f512c232fc00887df0fd61f9c39287170ec2004c13f802518ba061c22a8cdd1245004650c8463038d002642f80d30546000446a897f000624a40f8885f0a76243c41a8007002a005c02689610912002444582c7134e004200bc97f059a217c48788350fd21c541a28c5b019602141c9400980020be4152897f10be03644aa858b059a000c49481f1074e14ec01a890f106a1e540268cbf04b602cc3cd801900f2118c1b68663153a130c543800903161f7c12881450e32012a00ac00103ae2354001892903e2217c29d890f106a001c19881ab002a222c00d804d0cfa005a00dc97f0c7e0b1446a826110be00d448788350e421cac3f4871517860d1462d8c75019609fc35d88950dbe05b40194017800225fc31f82c511aa09840f8885f074e14ec01a890f106a1e5402680170e1a264438c87250fca2f0c3e8834518b631d42bb875704621e140f984b10552058c3454017800225fc42f82c501b207c446a8835121e14ec0268cbf12c21e5436a863f04c200d4065827f01aa11540d0840f037e137c0b689d50e361c9c4d286e1055231d41e14015800e0be400a828d024a08ac149838880170004241800305f209c4016817b0d86204401b8601001603ec03f806f06a60a4200ac811035608dc040808305d20bb404c401382ba32b45d8810c8023000431f82cd11aa00d448788351546032c0cd818b112a099c3c585810fbe1fac3f487190d5a1e545e186890752058c20780ed0961001e00384bd00260a640008003125200441d3853b0b6a235400a89fa801b000429d874d0f1e1f0c3f8800c802b000412b81bd0bba2bec3b2401187a2037400840139a0e001a008c00104d60a540018bf7093201ec0be837f0356006c15a400d800218342da83bb074e315401f85dd11c216342be825912661d645058143188500261d485cc800f255400482990002001c00880090006217c4948c1b12c232fc06980fd092e0052003c955000200240018331000e03e450e40078002000c006837f1a9e00244bf885f1252306c65f80d3000216d431c800312520e9c0038c1b12c2004c2bb828d17ca00b40884013800218ac1988017002a125414981a900260f7c05340178116069c0524015800218ac1e2833100f2071c23780b501d600c407d8ca50026116c064400d852e00264aa8001097a002414e80030662353c49488d51142306c5e5846512c232fc445826b084a06a458c85fb041e336c27282e48013022425e800310be24a44aa812b0045001e2c582cd17c9000e003868d0005001e001868f00120a6400184cd0002)) (q (ReplayFast.packedGroup 2 0x4348800480030004001853b074e16d40038005006a1a34004884b0ff6218442a8639002a105c2388853053e27bc2bd884319d6307c3e080d101be002a004c0050006001c14d80050d1a002406c89568013001400a829f005e000431c841d0a760e9c2da80d911f6208446580ff04c2271c074801109ba) (ReplayFast.packedGroup 0 0x1425c80050542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432843 : (runProg 6 (evenMask 217) (s2432843,get4 s2432843 0) p2432843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h32 h56 h58 h60 h92 h96 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2432843 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3898,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1047 u5 5),Z2218,(R u121 Z2941 121)⟩,⟨⟨Z289,(R Z3977 u60 60),Z289,Z289⟩,Z1341,Z2354,(R u128 Z3245 128)⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,Z1729,Z2583,Z3525⟩,⟨⟨Z859,(R Z4166 u60 60),Z859,Z859⟩,(R u101 Z1936 101),Z2762,Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3921,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1099,Z2251,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z335 7),(R Z3996 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 (R u92 Z1439 92) 96),Z2383,Z3324⟩,⟨⟨Z631,Z4106,Z631,Z631⟩,Z1763,Z2626,Z3578⟩,⟨Z887,Z2011,Z2798,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1143 7),Z2276,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z398 1),Z4036,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u26 Z1505 26),Z2450,Z3388⟩,⟨⟨(R u7 Z710 7),(R Z4126 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1841,(R u56 Z2659 56),Z3641⟩,⟨Z935,(R u57 Z2080 57),Z2847,Z3826⟩⟩,⟨⟨⟨Z183,Z3958,Z183,Z183⟩,(R u57 (R u26 Z1239 26) 57),Z2325,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u10 Z462 10),Z4054,(R u10 Z462 10),(R u10 Z462 10)⟩,(R Z1574 u32 32),(R u57 Z2506 57),Z3467⟩,⟨⟨Z773,(R Z4144 u60 60),Z773,Z773⟩,(R u101 Z1891 101),(R u37 Z2710 37),Z3674⟩,⟨Z977,(R Z2164 u122 122),(R u57 Z2919 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1053,Z2222,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3982,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1359,Z2362,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u10 Z548 10),Z4092,(R u10 Z548 10),(R u10 Z548 10)⟩,Z1737,(R Z2591 u122 122),Z3545⟩,⟨Z868,(R u101 Z1940 101),(R u56 Z2767 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3925,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1109,Z2257,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1469,Z2392,Z3333⟩,⟨⟨Z644,(R Z4111 u60 60),Z644,Z644⟩,Z1788,Z2641,Z3593⟩,⟨Z902,Z2029,(R Z2802 u120 120),Z3783⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u71 Z1167 71),(R u37 Z2287 37),(R u121 Z3136 121)⟩,⟨⟨(R Z436 u74 74),Z4040,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1510,(R Z2460 u64 64),Z3424⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1846,Z2675,Z3651⟩,⟨Z950,(R u121 Z2100 121),(R Z2857 u120 120),Z3830⟩⟩,⟨⟨⟨Z188,Z3963,Z188,Z188⟩,(R u57 Z1248 57),Z2333,(R u128 Z3198 128)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2523 121),Z3488⟩,⟨⟨Z811,Z4148,Z811,Z811⟩,(R u101 Z1901 101),(R u101 Z2729 101),Z3707⟩,⟨(R Z995 u28 28),(R (R Z2169 u74 74) u122 122),(R u57 Z2924 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2228,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z320 71),Z3987,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1365 u28 28),Z2370,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u92 Z582 92),(R Z4098 u60 60),(R u92 Z582 92),(R u92 Z582 92)⟩,Z1753,Z2606,Z3566⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),Z2771,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1124 u88 88) u94 94),Z2261,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u71 Z361 71),Z4009,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1490,Z2408,Z3352⟩,⟨⟨(R u10 Z664 10),Z4115,(R u10 Z664 10),(R u10 Z664 10)⟩,Z1814,Z2645,Z3601⟩,⟨(R Z911 u90 90),(R Z2058 u120 120),(R u56 Z2807 56),Z3789⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,(R u56 Z1186 56),(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨⟨(R u26 (R u10 Z450 10) 26),Z4044,(R u26 (R u10 Z450 10) 26),(R u26 (R u10 Z450 10) 26)⟩,(R Z1524 u32 32),(R u128 Z2475 128),Z3434⟩,⟨⟨Z728,Z4134,Z728,Z728⟩,Z1866,Z2682,Z3658⟩,⟨Z961,Z2117,(R u56 Z2869 56),Z3835⟩⟩,⟨⟨⟨Z192,Z3968,Z192,Z192⟩,(R u121 Z1274 121),Z2341,(R Z3232 u64 64)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R u101 (R u65 Z1703 65) 101),Z2541,Z3508⟩,⟨⟨(R u1 Z827 1),Z4153,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 Z1910 37),(R u101 Z2740 101),Z3716⟩,⟨(R Z1019 u88 88),Z2191,(R u57 Z2928 57),Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z1076,Z2236,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z330 71),Z3991,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 (R u92 Z1426 92) 96),Z2375,Z3319⟩,⟨⟨(R Z621 u5 5),Z4102,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1757,Z2616,Z3572⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),Z2786,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2265,(R u57 Z3106 57)⟩,⟨⟨Z387,(R Z4014 u60 60),Z387,Z387⟩,(R (R Z1496 u94 94) u95 95),Z2430,Z3382⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z4119,(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,Z1822,Z2651,Z3620⟩,⟨Z922,(R u57 Z2067 57),(R u56 Z2815 56),Z3818⟩⟩,⟨⟨⟨Z163,Z3953,Z163,Z163⟩,(R u56 Z1198 56),(R u101 Z2316 101),Z3155⟩,⟨⟨(R u26 (R u10 Z456 10) 26),Z4049,(R u26 (R u10 Z456 10) 26),(R u26 (R u10 Z456 10) 26)⟩,Z1568,(R u57 Z2493 57),Z3443⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4139,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,Z1870,Z2689,Z3665⟩,⟨Z971,(R Z2138 u58 58),(R (R u56 Z2881 56) u64 64),Z3861⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3972,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1280 121),Z2346,(R Z3236 u64 64)⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,Z1724,(R Z2565 u58 58),Z3514⟩,⟨⟨(R u65 Z845 65),(R Z4159 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1931,(R u56 Z2754 56),Z3722⟩,⟨Z1032,Z2198,(R u121 Z2937 121),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1049 u5 5),Z2219,(R u121 Z2942 121)⟩,⟨⟨Z290,Z3978,Z290,Z290⟩,Z1352,Z2356,(R Z3263 u95 95)⟩,⟨⟨Z545,Z4089,Z545,Z545⟩,Z1732,Z2586,Z3530⟩,⟨⟨Z864,Z4167,Z864,Z864⟩,(R u101 Z1937 101),(R u56 Z2764 56),Z3746⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3922,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1101,Z2252,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 (R Z1444 u90 90) 92),Z2385,Z3325⟩,⟨⟨Z632,Z4107,Z632,Z632⟩,Z1765,Z2627,Z3579⟩,⟨Z891,(R u56 Z2023 56),Z2799,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z424 65),Z4037,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u26 Z1506 26),(R Z2456 u64 64),Z3390⟩,⟨⟨(R u7 Z713 7),(R Z4127 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1842,(R u56 Z2660 56),Z3644⟩,⟨Z940,Z2086,Z2850,Z3827⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u57 (R u26 Z1242 26) 57),Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,(R Z1577 u32 32),Z2511,Z3469⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,(R u101 Z1892 101),(R u37 Z2712 37),Z3701⟩,⟨Z980,(R (R Z2166 u74 74) u122 122),(R u57 Z2920 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,Z2223,Z2999⟩,⟨⟨(R u7 Z304 7),Z3983,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1362 u28 28),Z2365,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u10 Z557 10),Z4093,(R u10 Z557 10),(R u10 Z557 10)⟩,Z1749,(R Z2592 u122 122),Z3546⟩,⟨(R u26 Z869 26),(R u101 Z1941 101),(R u56 Z2768 56),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1112,Z2258,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1470,Z2394,Z3335⟩,⟨⟨(R Z651 u69 69),Z4112,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1791,Z2642,Z3595⟩,⟨Z903,(R u56 Z2030 56),(R Z2803 u120 120),Z3784⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,(R u71 Z1171 71),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨(R u26 (R u10 Z443 10) 26),Z4041,(R u26 (R u10 Z443 10) 26),(R u26 (R u10 Z443 10) 26)⟩,(R u26 Z1517 26),(R Z2461 u64 64),Z3427⟩,⟨⟨(R u7 Z722 7),Z4131,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1852,Z2676,Z3652⟩,⟨Z954,(R u121 Z2102 121),(R u56 Z2862 56),Z3831⟩⟩,⟨⟨⟨Z189,Z3964,Z189,Z189⟩,(R u57 Z1250 57),Z2335,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3500⟩,⟨⟨(R u1 Z814 1),(R Z4150 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2732 101),Z3708⟩,⟨(R Z996 u28 28),Z2170,(R u57 Z2925 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1067,Z2230,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1366 u28 28),Z2372,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z4099,(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,Z1754,Z2613,Z3568⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z2772,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1126 u88 88) u94 94),Z2262,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u71 Z364 71),Z4010,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1493,Z2420,Z3353⟩,⟨⟨(R u10 Z671 10),Z4116,(R u10 Z671 10),(R u10 Z671 10)⟩,Z1817,Z2646,Z3604⟩,⟨Z917,(R Z2060 u120 120),(R u56 Z2808 56),Z3791⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,(R u56 Z1189 56),(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z4045,(R u26 (R u10 Z452 10) 26),(R u26 (R u10 Z452 10) 26)⟩,Z1564,(R Z2483 u80 80),Z3436⟩,⟨⟨(R u71 Z742 71),Z4135,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1867,Z2683,Z3660⟩,⟨Z964,(R u10 Z2126 10),(R u56 Z2871 56),Z3837⟩⟩,⟨⟨⟨Z247,Z3969,Z247,Z247⟩,(R u121 Z1276 121),Z2343,(R Z3233 u64 64)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,(R u101 (R u65 Z1704 65) 101),Z2545,Z3509⟩,⟨⟨Z833,(R Z4155 u60 60),Z833,Z833⟩,(R u37 Z1911 37),(R u101 Z2742 101),Z3718⟩,⟨Z1023,Z2193,(R (R u57 Z2929 57) u58 58),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3918,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1078,Z2238,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z332 71),Z3992,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 (R u92 Z1427 92) 96),Z2376,Z3321⟩,⟨⟨Z626,Z4103,Z626,Z626⟩,Z1758,Z2618,Z3574⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z1997 71) 101),Z2788,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2267,(R u57 Z3110 57)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4015,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,(R (R Z1497 u94 94) u95 95),Z2432,Z3384⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4121,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1833,(R u56 Z2653 56),Z3632⟩,⟨Z924,(R u57 Z2070 57),Z2832,Z3820⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,(R u56 Z1201 56),(R u101 Z2317 101),Z3158⟩,⟨⟨(R u26 (R u10 Z457 10) 26),Z4051,(R u26 (R u10 Z457 10) 26),(R u26 (R u10 Z457 10) 26)⟩,Z1569,(R u57 Z2497 57),Z3445⟩,⟨⟨Z762,Z4140,Z762,Z762⟩,(R u37 Z1876 37),(R Z2698 u120 120),Z3666⟩,⟨Z973,Z2145,(R (R u56 Z2883 56) u64 64),Z3866⟩⟩,⟨⟨⟨Z284,Z3973,Z284,Z284⟩,(R Z1282 u90 90),Z2348,Z3237⟩,⟨⟨Z535,Z4085,Z535,Z535⟩,Z1726,(R Z2566 u58 58),Z3515⟩,⟨⟨(R u65 Z849 65),Z4160,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1932 101),(R u56 Z2755 56),Z3724⟩,⟨Z1041,Z2201,(R u121 Z2938 121),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1050,Z2220,(R u121 Z2943 121)⟩,⟨⟨Z291,Z3979,Z291,Z291⟩,Z1353,Z2359,(R u128 Z3291 128)⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,Z1734,(R Z2588 u122 122),Z3531⟩,⟨Z865,(R u101 Z1938 101),(R u56 Z2765 56),Z3752⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3923,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1102,Z2253,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z340 7),Z3998,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1447,Z2388,Z3327⟩,⟨⟨Z635,Z4108,Z635,Z635⟩,Z1773,Z2630,Z3589⟩,⟨Z894,(R u56 Z2025 56),(R Z2800 u120 120),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z427 65),Z4038,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u26 Z1507 26),(R Z2458 u64 64),Z3397⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1843,Z2663,Z3645⟩,⟨Z943,(R u121 Z2093 121),(R Z2855 u120 120),Z3828⟩⟩,⟨⟨⟨Z186,Z3960,Z186,Z186⟩,(R u57 (R u26 Z1244 26) 57),Z2330,(R u128 Z3186 128)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3471⟩,⟨⟨(R Z779 u32 32),Z4146,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u101 Z1898 101),(R u37 Z2716 37),Z3703⟩,⟨(R Z992 u28 28),(R (R Z2167 u74 74) u122 122),(R u57 Z2922 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,Z2224,(R u57 Z3010 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3985,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1363 u28 28),Z2367,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R Z571 u28 28),Z4094,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1750,(R Z2593 u122 122),Z3563⟩,⟨(R u26 Z873 26),Z1957,(R u56 Z2769 56),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1121,Z2259,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R u7 Z344 7),Z4005,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1472,Z2401,Z3339⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,Z1799,Z2643,Z3596⟩,⟨Z906,(R u56 Z2031 56),(R Z2805 u120 120),Z3786⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R u71 Z1174 71),Z2299,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z444 10),Z4042,(R u10 Z444 10),(R u10 Z444 10)⟩,(R u26 Z1518 26),(R u128 Z2464 128),Z3432⟩,⟨⟨(R u7 Z723 7),Z4132,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1858,Z2677,Z3653⟩,⟨Z956,(R u121 Z2106 121),(R u56 Z2863 56),Z3832⟩⟩,⟨⟨⟨Z190,Z3966,Z190,Z190⟩,(R u57 Z1251 57),Z2339,Z3211⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3501⟩,⟨⟨(R u1 Z817 1),Z4151,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1905,(R u101 Z2734 101),Z3710⟩,⟨(R u92 Z1004 92),Z2177,(R u57 Z2926 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),Z2232,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z327 71),Z3989,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1393 u95 95),Z2373,Z3317⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,Z1755,Z2614,Z3569⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1973 7) 37),Z2773,Z3762⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3933 u60 60),(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1127 u94 94),Z2263,(R u92 Z3098 92)⟩,⟨⟨(R u71 Z367 71),Z4011,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1494 u94 94) u95 95),Z2427,Z3372⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,Z1818,Z2647,Z3610⟩,⟨Z919,(R Z2061 u120 120),(R u56 Z2811 56),Z3792⟩⟩,⟨⟨⟨Z160,Z3951,Z160,Z160⟩,Z1194,(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨⟨(R u26 (R u10 Z454 10) 26),(R Z4047 u60 60),(R u26 (R u10 Z454 10) 26),(R u26 (R u10 Z454 10) 26)⟩,Z1565,Z2488,Z3437⟩,⟨⟨(R u71 Z746 71),(R Z4137 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1868,Z2687,Z3661⟩,⟨Z966,(R u10 Z2132 10),(R u56 Z2875 56),Z3840⟩⟩,⟨⟨⟨Z267,Z3970,Z267,Z267⟩,(R u121 Z1277 121),Z2344,(R Z3234 u64 64)⟩,⟨⟨Z523,Z4079,Z523,Z523⟩,Z1712,(R Z2562 u58 58),Z3510⟩,⟨⟨(R u65 Z840 65),Z4156,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1912 37),Z2748,Z3719⟩,⟨Z1025,Z2194,(R u121 Z2935 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3919,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1091,Z2241,(R u121 Z3028 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3993,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 (R u92 Z1437 92) 96),Z2379,Z3322⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,Z1760,Z2619,Z3575⟩,⟨(R u26 Z882 26),(R u101 (R u71 Z1999 71) 101),Z2796,Z3774⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2269,(R u57 Z3111 57)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4016,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,(R Z1498 u94 94),Z2435,Z3385⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4122,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1839,(R u56 Z2654 56),Z3633⟩,⟨Z926,(R u57 Z2074 57),Z2843,Z3821⟩⟩,⟨⟨⟨Z179,Z3955,Z179,Z179⟩,(R Z1203 u32 32),(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u26 (R u10 Z459 10) 26),Z4052,(R u26 (R u10 Z459 10) 26),(R u26 (R u10 Z459 10) 26)⟩,Z1571,(R u57 Z2499 57),Z3446⟩,⟨⟨Z765,Z4141,Z765,Z765⟩,(R u37 (R Z1888 u5 5) 37),(R Z2699 u120 120),Z3668⟩,⟨Z974,Z2148,(R (R u56 Z2884 56) u64 64),Z3868⟩⟩,⟨⟨⟨Z285,Z3974,Z285,Z285⟩,(R u26 (R u10 Z1305 10) 26),Z2349,(R u128 Z3239 128)⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,Z1727,(R Z2567 u58 58),Z3519⟩,⟨⟨(R u65 Z851 65),Z4161,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1933 101),(R u56 Z2757 56),Z3733⟩,⟨(R Z1044 u5 5),Z2214,(R u121 Z2939 121),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2221,(R u121 Z2944 121)⟩,⟨⟨Z293,Z3980,Z293,Z293⟩,Z1358,Z2361,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u10 Z547 10),Z4091,(R u10 Z547 10),(R u10 Z547 10)⟩,Z1735,(R Z2589 u122 122),Z3534⟩,⟨(R u26 Z866 26),(R u101 Z1939 101),(R u56 Z2766 56),Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,Z2255,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1449,Z2389,Z3328⟩,⟨⟨Z637,Z4109,Z637,Z637⟩,Z1787,Z2639,Z3591⟩,⟨Z897,(R u56 Z2028 56),(R Z2801 u120 120),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),(R u37 Z2285 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z430 65),Z4039,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1509,(R Z2459 u64 64),Z3412⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1844,(R u56 Z2666 56),Z3649⟩,⟨Z947,(R u121 Z2096 121),(R Z2856 u120 120),Z3829⟩⟩,⟨⟨⟨Z187,Z3961,Z187,Z187⟩,(R u57 (R u26 Z1245 26) 57),Z2332,Z3192⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3477⟩,⟨⟨(R Z782 u32 32),Z4147,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u101 Z1899 101),Z2722,Z3706⟩,⟨(R Z994 u28 28),(R (R Z2168 u74 74) u122 122),(R u57 Z2923 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2227,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z319 71),Z3986,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1364 u28 28),Z2368,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u92 Z580 92),(R Z4097 u60 60),(R u92 Z580 92),(R u92 Z580 92)⟩,Z1752,Z2594,Z3564⟩,⟨(R u26 Z875 26),Z1958,Z2770,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1123 u88 88) u94 94),Z2260,(R u128 Z3095 128)⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,Z1473,Z2404,Z3351⟩,⟨⟨(R u10 Z653 10),Z4114,(R u10 Z653 10),(R u10 Z653 10)⟩,Z1813,Z2644,Z3598⟩,⟨Z909,Z2048,Z2806,Z3787⟩⟩,⟨⟨⟨Z157,Z3948,Z157,Z157⟩,(R (R Z1177 u88 88) u95 95),(R u101 Z2304 101),(R u121 Z3142 121)⟩,⟨⟨(R u26 (R u10 Z446 10) 26),Z4043,(R u26 (R u10 Z446 10) 26),(R u26 (R u10 Z446 10) 26)⟩,(R u26 Z1519 26),(R u128 Z2473 128),Z3433⟩,⟨⟨(R u7 Z725 7),Z4133,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1865,Z2681,Z3654⟩,⟨Z958,(R u121 Z2109 121),(R u56 Z2865 56),Z3833⟩⟩,⟨⟨⟨Z191,Z3967,Z191,Z191⟩,(R u57 Z1253 57),Z2340,Z3226⟩,⟨⟨Z509,(R Z4062 u60 60),Z509,Z509⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3505⟩,⟨⟨(R u1 Z823 1),Z4152,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1906 37),(R u101 Z2736 101),Z3712⟩,⟨(R u92 Z1011 92),Z2179,(R u57 Z2927 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),Z2234,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 (R u92 Z1425 92) 96),Z2374,Z3318⟩,⟨⟨Z615,Z4101,Z615,Z615⟩,Z1756,Z2615,Z3570⟩,⟨(R u26 Z879 26),(R u37 (R u7 Z1974 7) 37),Z2784,Z3763⟩⟩,⟨⟨⟨Z88,(R Z3934 u60 60),Z88,Z88⟩,(R (R Z1128 u88 88) u94 94),Z2264,Z3105⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4012,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R (R Z1495 u94 94) u95 95),Z2429,Z3375⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4118,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,Z1819,(R u56 Z2648 56),Z3613⟩,⟨Z921,Z2064,(R u56 Z2813 56),Z3801⟩⟩,⟨⟨⟨Z161,Z3952,Z161,Z161⟩,(R u56 Z1195 56),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨(R u10 Z455 10),Z4048,(R u10 Z455 10),(R u10 Z455 10)⟩,Z1566,(R u57 Z2490 57),Z3439⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1869,Z2688,Z3663⟩,⟨Z970,(R u10 Z2135 10),(R (R u56 Z2880 56) u64 64),Z3854⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3971,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u121 Z1279 121),Z2345,(R Z3235 u64 64)⟩,⟨⟨Z526,Z4080,Z526,Z526⟩,Z1723,(R Z2563 u58 58),Z3512⟩,⟨⟨(R u65 Z843 65),Z4157,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1913 37),Z2753,Z3721⟩,⟨Z1028,Z2195,(R u121 Z2936 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,Z2250,(R u121 Z3029 121)⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,(R u96 (R u92 Z1438 92) 96),Z2382,Z3323⟩,⟨⟨Z629,Z4105,Z629,Z629⟩,Z1761,Z2625,Z3577⟩,⟨(R u26 Z884 26),(R u101 (R u71 Z2000 71) 101),Z2797,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2274,(R u57 Z3112 57)⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4034,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,(R Z1499 u95 95),Z2444,Z3386⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z4123,(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,Z1840,Z2657,Z3635⟩,⟨Z932,(R u57 Z2076 57),Z2845,Z3823⟩⟩,⟨⟨⟨Z182,(R Z3957 u60 60),Z182,Z182⟩,Z1235,(R u101 Z2322 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u26 (R u10 Z460 10) 26),Z4053,(R u26 (R u10 Z460 10) 26),(R u26 (R u10 Z460 10) 26)⟩,Z1572,(R u57 Z2503 57),Z3449⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R u101 Z1890 101),Z2700,Z3670⟩,⟨Z976,Z2154,(R (R u56 Z2885 56) u64 64),Z3873⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2351,(R u128 Z3240 128)⟩,⟨⟨Z540,Z4087,Z540,Z540⟩,Z1728,Z2579,Z3524⟩,⟨⟨(R u65 Z854 65),(R Z4165 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 Z1934 101),Z2758,Z3735⟩,⟨(R Z1046 u5 5),Z2217,(R u121 Z2940 121),Z3897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432843 ok2432843)
