import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1333091880732491784) (lf 123709622395033) (lf 3441003)) (node (lf 10805715085) (lf 3959840787) (lf 1062975421309026468) (lf 98967321215016)) (node (lf 10330573015638421454856) (lf 140200551866551) (lf 1728691) (lf 116561655005256)) (node (lf 8265006124671624773784) (lf 12396576851988690042896) (lf 3309861) (lf 8265006124671624773784))) (node (node (lf 11074183301) (lf 130303739125925) (lf 15101304989) (lf 3506553)) (node (lf 15944596496403) (lf 99517749035156) (lf 136904835915977) (lf 126455380754476)) (node (lf 837756402579759250) (lf 811075) (lf 2040024) (lf 16913170516)) (node (lf 29140078370853) (lf 12544200349672429731908) (lf 3473719) (lf 29140078370853))) (node (node (lf 40134926016521) (lf 12819226795) (lf 17114587351) (lf 2064391)) (node (lf 117108257235077) (lf 105015911276699) (lf 59930565189677) (lf 116560447045686)) (node (lf 12819112095) (lf 1630279) (lf 3195139) (lf 136354743648356)) (node (lf 125905692598437) (lf 122610110881943) (lf 3195211) (lf 125905692598437))) (node (node (lf 86321394720901) (lf 62126769446929) (lf 15504023779) (lf 17046896664)) (node (lf 84023517546408279781031942) (lf 35738356244511) (lf 70926084202545) (lf 136351925076026)) (node (lf 10625612834976808796176) (lf 119311039013063) (lf 3162383) (lf 10625612834976808796176)) (node (lf 96218610196643) (lf 66526426767385) (lf 3539287) (lf 96218610196643)))) (node (node (node (lf 1204359) (lf 8560081976655523119240) (lf 9150562459341049888920) (lf 3309935)) (node (lf 11879587985) (lf 12148170899) (lf 13208400242012121219110) (lf 109962437656616)) (node (lf 972865490711134356) (lf 140200551833759) (lf 8121147447) (lf 13422690376)) (node (lf 2617548835) (lf 1728595) (lf 3408169) (lf 2617548835))) (node (node (lf 319495) (lf 1062946280693907620) (lf 139103322218709) (lf 3416479)) (node (lf 46730922074117) (lf 11437512784544503578662) (lf 136904835899561) (lf 17047060524)) (node (lf 720662262378037388) (lf 46734143692805) (lf 2072812) (lf 126458199326806)) (node (lf 55528088969221) (lf 12544200349672429617172) (lf 3277119) (lf 55528088969221))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1013431976714764496) (lf 92369177608216)) (node (lf 117110136348821) (lf 4362559541) (lf 139104127590573) (lf 126456051843126)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 3285391) (lf 16913317990)) (node (lf 99517413499013) (lf 999917878962077846) (lf 3178833) (lf 99517413499013))) (node (node (lf 385041) (lf 106114751766697) (lf 1876069) (lf 105563585773596)) (node (lf 118208171548823) (lf 11732417495893935505438) (lf 13577380161132188794928) (lf 116561118134336)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 3293455) (lf 123705863954585)) (node (lf 127005338443943) (lf 119311441764505) (lf 3211615) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 58827831877675) (lf 1810587) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 12550824099) (lf 131407277777063) (lf 136350717116456)) (node (lf 32437539397651) (lf 12953567408) (lf 2039929) (lf 1835087)) (node (lf 11476983971) (lf 14430150867) (lf 3309867) (lf 11476983971))) (node (node (lf 1368199) (lf 7449485359) (lf 1826911) (lf 11543830572)) (node (lf 86321931657363) (lf 105015642742935) (lf 1049465172316979368) (lf 15033860148)) (node (lf 990879889489035404) (lf 97926681079912863791333380) (lf 140203773386943) (lf 17047404630)) (node (lf 88255274414894044026257412) (lf 972894631594852500) (lf 3547567) (lf 88255274414894044026257412))) (node (node (lf 110512261111941) (lf 62125695688745) (lf 1013431976446263456) (lf 10201096216)) (node (lf 7822230218758660702340) (lf 3959857181) (lf 1957999) (lf 17047142454)) (node (lf 18144022470681) (lf 126458200121478) (lf 3416479) (lf 16913465464)) (node (lf 30239321546787) (lf 66526426882133) (lf 3375445) (lf 30239321546787))) (node (node (lf 1302663) (lf 797232803100295312) (lf 1603340847750594596) (lf 15033663516)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 974899) (lf 12885819456)) (node (lf 123705863938201) (lf 7315529805) (lf 3375385) (lf 123705863938201)) (node (lf 6715398561535624495238) (lf 136903762043081) (lf 3391845) (lf 6715398561535624495238)))) (node (node (node (lf 10000343173) (lf 95669055742114) (lf 1810525) (lf 3408249)) (node (lf 14161191059) (lf 99517816152213) (lf 1071983720075411622) (lf 109962706092076)) (node (lf 102814874558611) (lf 12953452704) (lf 206716307161176) (lf 125358553464916)) (node (lf 24741763391523) (lf 14430134419) (lf 3506485) (lf 24741763391523))) (node (node (lf 40133852209157) (lf 11879702695) (lf 15101321375) (lf 1835015)) (node (lf 117110136283283) (lf 100617260679318) (lf 109412288176133265261609002) (lf 17047126068)) (node (lf 6375612447) (lf 125908377182341) (lf 140203706269886) (lf 16644833400)) (node (lf 99517413499043) (lf 103367511432038939215151174) (lf 3342663) (lf 99517413499043))) (node (node (lf 110512261243017) (lf 62126769446957) (lf 7181475939) (lf 126454038577176)) (node (lf 30238650343447) (lf 4362444829) (lf 140203773452463) (lf 117660227125306)) (node (lf 35736342732825) (lf 12101460469257547055112) (lf 3383707) (lf 35736342732825)) (node (lf 56628540137507) (lf 66526426882073) (lf 3539285) (lf 56628540137507))) (node (node (lf 2214731785) (lf 3959873587) (lf 130307766132901) (lf 136349911810076)) (node (lf 13745439023113) (lf 140200686117039) (lf 679987) (lf 14227767363)) (node (lf 106113677861009) (lf 778319) (lf 3522841) (lf 106113677861009)) (node (lf 22542605918217) (lf 136904298930389) (lf 3539301) (lf 22542605918217))))) (node (node (node (node (lf 1106053) (lf 92919941079177) (lf 136904298930329) (lf 3457387)) (node (lf 11879456909) (lf 12282405043) (lf 1892455) (lf 100066832859176)) (node (lf 10330573015638421438472) (lf 140200551866543) (lf 15168323762) (lf 117661166649416)) (node (lf 8265006124671624773776) (lf 123709085524113) (lf 3309863) (lf 8265006124671624773776))) (node (node (lf 13221666949) (lf 130303739125901) (lf 16980353237) (lf 3539321)) (node (lf 46730922074131) (lf 12148048020) (lf 136904835915945) (lf 11543642156)) (node (lf 1286173) (lf 1613893) (lf 16712007896) (lf 17047388244)) (node (lf 24741763391493) (lf 12544200349672429731860) (lf 3506487) (lf 24741763391493))) (node (node (lf 40134926082057) (lf 16040452267) (lf 17114587295) (lf 2064519)) (node (lf 117110136316053) (lf 104466155454634) (lf 62129722662989) (lf 117659958689846)) (node (lf 14966595743) (lf 56630687899719) (lf 3219847) (lf 16913301604)) (node (lf 99517145063557) (lf 999917878962176198) (lf 3244363) (lf 99517145063557))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 15369789603) (lf 92369446043676)) (node (lf 100615582834835) (lf 35738356211743) (lf 13577380161132323242032) (lf 16912957498)) (node (lf 106113677910173) (lf 114912455614601) (lf 3211535) (lf 106113677910173)) (node (lf 100616656707747) (lf 123709622509781) (lf 3244381) (lf 100616656707747)))) (node (node (node (lf 1335431) (lf 1044928033423917192) (lf 9150593986187708924056) (lf 3342703)) (node (lf 14027202705) (lf 12550856883) (lf 13208400238163494748198) (lf 116559507521576)) (node (lf 972861642219094152) (lf 1581121) (lf 7986798679) (lf 136352864600136)) (node (lf 11208532131) (lf 5839167571) (lf 3457321) (lf 11208532131))) (node (node (lf 581639) (lf 1062946280693858444) (lf 123709890928797) (lf 3383707)) (node (lf 46732801155093) (lf 11437512784544503578646) (lf 128108474212521) (lf 100067638165556)) (node (lf 990879889489084564) (lf 55531042086981) (lf 2072796) (lf 14362214486)) (node (lf 55528894341157) (lf 119311307530389) (lf 3350935) (lf 55528894341157))) (node (node (lf 92918464454789) (lf 1450033) (lf 8302034753247350751392) (lf 100065759117336)) (node (lf 117110136283269) (lf 4362559533) (lf 16913375460) (lf 12214730806)) (node (lf 14966579351) (lf 127008023060679) (lf 3293443) (lf 17047535718)) (node (lf 125906229502117) (lf 999917328870719638) (lf 3211601) (lf 125906229502117))) (node (node (lf 9961593105864873607174) (lf 97318390276241) (lf 55531981545509) (lf 109961632350236)) (node (lf 118209782161559) (lf 106115691405495) (lf 1007735) (lf 117660629778496)) (node (lf 123708011454623) (lf 1486246156383649858) (lf 3326223) (lf 123708011454623)) (node (lf 127005875314855) (lf 123709622509769) (lf 3277151) (lf 127005875314855)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 1826971) (lf 3359091)) (node (lf 10134659219) (lf 12550824083) (lf 1071984270166999238) (lf 16912810024)) (node (lf 1270031589472165906) (lf 12953567392) (lf 1693423836756623448) (lf 2064463)) (node (lf 15235080355) (lf 1745107) (lf 3375413) (lf 15235080355))) (node (node (lf 1630343) (lf 4228243499) (lf 192420910841886) (lf 12080701492)) (node (lf 99516071190675) (lf 855784546461073558) (lf 1117020816129196200) (lf 12080513076)) (node (lf 1302559) (lf 125908377215173) (lf 17114710238) (lf 15302656100)) (node (lf 95119098552483) (lf 990909030104334484) (lf 3195205) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 62126769446959) (lf 1013430876934635680) (lf 109961363914776)) (node (lf 1237015) (lf 3959791645) (lf 62129856929895) (lf 105565599039546)) (node (lf 35736342749213) (lf 1646665) (lf 3482023) (lf 17047683192)) (node (lf 56627600613411) (lf 48934106603545) (lf 3391829) (lf 56627600613411))) (node (node (lf 1433759) (lf 1466419) (lf 1603336999258325028) (lf 125354795368476)) (node (lf 7896026205551422750854) (lf 106115691372719) (lf 1007699) (lf 136352327729216)) (node (lf 106113677893777) (lf 6241755205) (lf 3408153) (lf 106113677893777)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 3424613) (lf 8486285992611741450374)))) (node (node (node (lf 11074084997) (lf 102266259726498) (lf 191321264979996) (lf 3424633)) (node (lf 10403111059) (lf 12148162724) (lf 136904835916005) (lf 116559775957036)) (node (lf 10537361555) (lf 565315) (lf 206716776947800) (lf 126458065109076)) (node (lf 55528088969251) (lf 1728659) (lf 3522869) (lf 55528088969251))) (node (node (lf 40134925950981) (lf 12819243183) (lf 140202833862871) (lf 1835143)) (node (lf 86321931657349) (lf 104465886920854) (lf 1941613) (lf 102266795671606)) (node (lf 4228112407) (lf 116561655931012) (lf 140203706269886) (lf 2064608)) (node (lf 125906229436579) (lf 103367511432038939215151126) (lf 3457353) (lf 125906229436579))) (node (node (lf 7379382255801213173892) (lf 35737416572945) (lf 6778806307) (lf 10201464856)) (node (lf 47830836387863) (lf 3557138461) (lf 16040902830) (lf 15033909306)) (node (lf 35736342732817) (lf 12101460473106039095304) (lf 3178761) (lf 35736342732817)) (node (lf 56628540203047) (lf 66526426865737) (lf 3359063) (lf 56628540203047))) (node (node (lf 3288473609) (lf 3691405347) (lf 130307497435301) (lf 16912711708)) (node (lf 18143619768329) (lf 140200686117023) (lf 13651140118577370775602) (lf 1835075)) (node (lf 123705863905425) (lf 909391) (lf 3277083) (lf 123705863905425)) (node (lf 1333091880732508196) (lf 123709622493337) (lf 3359079) (lf 1333091880732508196))))) (node (node (node (node (lf 1204357) (lf 792726454291169416) (lf 136903761928345) (lf 3211631)) (node (lf 10805715081) (lf 12550840499) (lf 61029808365607) (lf 102265856147496)) (node (lf 720660063086346376) (lf 140200551866527) (lf 8121147495) (lf 15034024008)) (node (lf 8265006124671490523280) (lf 15034097864) (lf 3326247) (lf 8265006124671490523280))) (node (node (lf 73735) (lf 130303739076749) (lf 14832803997) (lf 3187075)) (node (lf 15944596496389) (lf 34638307581975) (lf 128108608430249) (lf 136350985551916)) (node (lf 2214830101) (lf 46734412161093) (lf 8255266875) (lf 15034138710)) (node (lf 55528357437477) (lf 12544182333624451366932) (lf 3522871) (lf 55528357437477))) (node (node (lf 79791760533807327459983364) (lf 12819226791) (lf 140202699579551) (lf 2080903)) (node (lf 99516339626117) (lf 104466155454618) (lf 62129722662957) (lf 15033876534)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 3227907) (lf 17047519332)) (node (lf 125906229469349) (lf 999917878962176150) (lf 3260747) (lf 125906229469349))) (node (node (lf 95118293049477) (lf 106114751783085) (lf 15504007331) (lf 100066027552796)) (node (lf 118207768879251) (lf 34638576148527) (lf 13577312605488510795824) (lf 17047175226)) (node (lf 123705863954589) (lf 128107668906183) (lf 3244303) (lf 123705863954589)) (node (lf 127004935774371) (lf 119311441764553) (lf 3277149) (lf 127004935774371)))) (node (node (node (lf 1335443) (lf 1044931881915957384) (lf 1827037) (lf 3441009)) (node (lf 7674638256168252833928) (lf 12282388643) (lf 131407277777123) (lf 117659019165736)) (node (lf 972865490711134344) (lf 4362477601) (lf 7986798647) (lf 16913072200)) (node (lf 11476967587) (lf 5704933395) (lf 3506473) (lf 11476967587))) (node (node (lf 1122439) (lf 1433647) (lf 139103322218653) (lf 10470088732)) (node (lf 46732801187861) (lf 11437512780695877238806) (lf 136904835670185) (lf 109963242962996)) (node (lf 990879889489084556) (lf 55531042021381) (lf 16980476124) (lf 136353804124246)) (node (lf 55528894275589) (lf 990910679573217476) (lf 3440961) (lf 55528894275589))) (node (node (lf 92919001325701) (lf 26941189365801) (lf 1013431976714764448) (lf 102264782405656)) (node (lf 6641530511650192507012) (lf 4362559517) (lf 15906668716) (lf 136351656640566)) (node (lf 14966841503) (lf 117661167575174) (lf 3326211) (lf 2064496)) (node (lf 125906229436549) (lf 1777753) (lf 3244369) (lf 125906229436549))) (node (node (lf 1302673) (lf 106114751766673) (lf 59930162274341) (lf 116558702215196)) (node (lf 118209782145171) (lf 106115691405487) (lf 974947) (lf 15033958464)) (node (lf 88521223381137) (lf 5436448837) (lf 3358995) (lf 88521223381137)) (node (lf 127005875298467) (lf 136904298930391) (lf 3318163) (lf 127005875298467)))) (node (node (node (lf 4630585349) (lf 102816082665643) (lf 1728667) (lf 3252619)) (node (lf 10403094675) (lf 1482805) (lf 1071984270166999206) (lf 17047027752)) (node (lf 102815008792731) (lf 106115624206496) (lf 206716776947830) (lf 117661971955796)) (node (lf 15235113123) (lf 14295916691) (lf 3391797) (lf 15235113123))) (node (node (lf 1122313) (lf 4228243495) (lf 15101321431) (lf 12214919222)) (node (lf 99516339626131) (lf 104465887019174) (lf 1117020815994978472) (lf 136351522422836)) (node (lf 2214846487) (lf 117111478853765) (lf 17114710206) (lf 15436873830)) (node (lf 99517145063587) (lf 990910679573102740) (lf 3227973) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 35737416605737) (lf 1859683) (lf 117657945423896)) (node (lf 30238247673875) (lf 4362510381) (lf 62129856929839) (lf 109963645616186)) (node (lf 35736342749209) (lf 44535120437257) (lf 3514795) (lf 2081020)) (node (lf 30239724216359) (lf 66526426882121) (lf 3473749) (lf 30239724216359))) (node (node (lf 95668115996806) (lf 3691421747) (lf 1603340847750348836) (lf 126454307012636)) (node (lf 1253401) (lf 106115691372703) (lf 811091) (lf 16913006656)) (node (lf 123705863938193) (lf 663631) (lf 3473689) (lf 123705863938193)) (node (lf 8486322024707295297670) (lf 136903762043033) (lf 3457381) (lf 8486322024707295297670)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 15101305045) (lf 3449251)) (node (lf 12013756563) (lf 12148162708) (lf 128108608659657) (lf 117659287601196)) (node (lf 12550643867) (lf 581699) (lf 16712007896) (lf 14227996756)) (node (lf 55528357404707) (lf 1744981) (lf 3359031) (lf 55528357404707))) (node (node (lf 22541666230281) (lf 16040468655) (lf 123710025162911) (lf 1106032)) (node (lf 99516339658901) (lf 855784546461073558) (lf 62129722712165) (lf 105565330604086)) (node (lf 10805829787) (lf 125357748953220) (lf 70926621089857) (lf 2080992)) (node (lf 99517413531813) (lf 103367511405016791359471638) (lf 3490121) (lf 99517413531813))) (node (node (lf 7379454313395251101828) (lf 62126769446953) (lf 7181492323) (lf 136349643374616)) (node (lf 47832447000599) (lf 1564735) (lf 17047609518) (lf 125356808634426)) (node (lf 35736342700049) (lf 12101460473106039078920) (lf 3211529) (lf 35736342700049)) (node (lf 88859811084653856798556166) (lf 48933972287513) (lf 3473751) (lf 88859811084653856798556166))) (node (node (lf 5435957257) (lf 3691405331) (lf 1062977070778040484) (lf 17046929436)) (node (lf 10330573015638421454868) (lf 105015911309487) (lf 1859795) (lf 2064451)) (node (lf 123708011454617) (lf 1712209) (lf 3178785) (lf 123708011454617)) (node (lf 1333088032240467976) (lf 136903762026649) (lf 3457383) (lf 1333088032240467976))))) (node (node (node (node (lf 1335429) (lf 1044931881915957412) (lf 8265118743802991411352) (lf 3285391)) (node (lf 11879456905) (lf 12148170915) (lf 13208400242012121219142) (lf 105564391079976)) (node (lf 7969714099905612644488) (lf 140200551833775) (lf 8121147479) (lf 125357748158536)) (node (lf 1335331) (lf 14027391120) (lf 3375401) (lf 1335331))) (node (node (lf 188423) (lf 792728653582860428) (lf 16980353181) (lf 3219847)) (node (lf 46731190542357) (lf 11437260579116744491030) (lf 136904835899593) (lf 16912842796)) (node (lf 6241394717) (lf 55531042054213) (lf 16980476124) (lf 125358687682646)) (node (lf 55528894308389) (lf 12544200348022960848916) (lf 3359035) (lf 55528894308389))) (node (node (lf 79791760605864921497911300) (lf 16040452263) (lf 123710025179297) (lf 85772107743256)) (node (lf 117108525670533) (lf 102816283967642) (lf 62129722466349) (lf 125356540198966)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 3252619) (lf 136354877866086)) (node (lf 125905424130181) (lf 972895731106496662) (lf 3342667) (lf 125905424130181))) (node (node (lf 94568470126724) (lf 106114751783081) (lf 126459139874978) (lf 102265050841116)) (node (lf 100615985504407) (lf 34638576148511) (lf 13577380161132323012656) (lf 109964048269376)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 3260687) (lf 106113677910169)) (node (lf 100617059377319) (lf 136903762043093) (lf 3162463) (lf 100617059377319)))) (node (node (node (lf 89070240841860) (lf 1044931881915941000) (lf 1810643) (lf 3457393)) (node (lf 1204243) (lf 12282388627) (lf 131407277777095) (lf 15033761832)) (node (lf 972865490711117960) (lf 11806492703664705503264) (lf 7986667575) (lf 17047289928)) (node (lf 15235063971) (lf 5839151123) (lf 3522857) (lf 15235063971))) (node (node (lf 1237127) (lf 3288719399) (lf 139103053717661) (lf 11275395112)) (node (lf 46732801122309) (lf 11437512784544503480342) (lf 1117020816129425608) (lf 117659824472116)) (node (lf 990878240020267148) (lf 97926090784102505085681668) (lf 16980476124) (lf 16913186902)) (node (lf 88253503491431971867082756) (lf 990910679573217428) (lf 3522881) (lf 88253503491431971867082756))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 1013431976714698912) (lf 105563317338136)) (node (lf 7822122132367603810436) (lf 3959857197) (lf 16913375404) (lf 16912924726)) (node (lf 1318945) (lf 126457260597382) (lf 3350935) (lf 2080880)) (node (lf 1368103) (lf 48934106603593) (lf 3342673) (lf 1368103))) (node (node (lf 1433745) (lf 106114751733905) (lf 1603340847750594628) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 974931) (lf 126456722931776)) (node (lf 106113677893785) (lf 6241787981) (lf 3211543) (lf 106113677893785)) (node (lf 127005875364007) (lf 123709622509721) (lf 3514795) (lf 127005875364007)))) (node (node (node (lf 4630814725) (lf 102815948431523) (lf 122060556353690) (lf 3375481)) (node (lf 12013707411) (lf 1387137825643986964) (lf 1044962122311188646) (lf 100067101294636)) (node (lf 10671595675) (lf 106115624206496) (lf 1693423836756623448) (lf 15034122324)) (node (lf 1351717) (lf 1761491) (lf 3473717) (lf 1351717))) (node (node (lf 22541666164741) (lf 7449468967) (lf 17114603743) (lf 14362402902)) (node (lf 117108525670547) (lf 104465887019158) (lf 7449976939) (lf 16912908340)) (node (lf 4228128799) (lf 125907571875973) (lf 17114579134) (lf 1835120)) (node (lf 125905424130211) (lf 1761367) (lf 3227975) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 62125695672361) (lf 6913040483) (lf 15033630744)) (node (lf 47830433718291) (lf 4362510365) (lf 13503516619794991923246) (lf 116560715481146)) (node (lf 18143888220177) (lf 12101460473106039095364) (lf 3547567) (lf 18143888220177)) (node (lf 56628540153895) (lf 48934106505241) (lf 3490133) (lf 56628540153895))) (node (node (lf 1187857) (lf 3959857203) (lf 130307766132963) (lf 10469900316)) (node (lf 18143619768341) (lf 140200686117047) (lf 811059) (lf 17047224384)) (node (lf 123708011454621) (lf 647239) (lf 3490073) (lf 123708011454621)) (node (lf 1384489) (lf 123709622493385) (lf 3506533) (lf 1384489)))) (node (node (node (lf 10000375941) (lf 130304007577771) (lf 16980386013) (lf 3473785)) (node (lf 1220629) (lf 99517749035156) (lf 128108608659625) (lf 15033794604)) (node (lf 102815008776339) (lf 680003) (lf 2040040) (lf 136353669906516)) (node (lf 55528894275619) (lf 46734814781461) (lf 3408183) (lf 55528894275619))) (node (node (lf 40133852274697) (lf 11745452199) (lf 140202833862815) (lf 16644104312)) (node (lf 99516071190661) (lf 94905178124557991190806554) (lf 62129722712109) (lf 109963377180726)) (node (lf 10805829783) (lf 1026937276696404100) (lf 3162371) (lf 15301738596)) (node (lf 95119098552453) (lf 103367511432038939215052822) (lf 3539273) (lf 95119098552453))) (node (node (lf 7379454317793297612932) (lf 62125695639569) (lf 6913024035) (lf 16912678936)) (node (lf 47832446984211) (lf 35738356244535) (lf 62129856946257) (lf 12483166266)) (node (lf 10625473221738958618640) (lf 114912455614661) (lf 3326217) (lf 10625473221738958618640)) (node (lf 88859811120685952352403462) (lf 66526426865689) (lf 3490135) (lf 88859811120685952352403462))) (node (node (lf 5436088337) (lf 3959840803) (lf 1044961022799544484) (lf 94569274638376)) (node (lf 10330573011789929414664) (lf 105015911309471) (lf 1859763) (lf 2080835)) (node (lf 123708011454609) (lf 62127843385361) (lf 3178789) (lf 123708011454609)) (node (lf 1333091880732508168) (lf 136904298930377) (lf 3539303) (lf 1333091880732508168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c123abc3330759 0xaaa3acc72507aa 0x3a3adc3bb09f2 0x70c007475d8166) (w 0x59403a475f836a 0x18a42ca476182ea 0x18623b1c6190b2b 0x10a429347658c52)) (q (w 0x151430a85c28ecf 0x174a3b4c00106d6 0x155c2d7476b8c52 0x1db61cb83ca8b5f) (w 0x165c3b7c6110be9 0x42a385448ee3 0x150431385628a8b 0x16b22a3c00100d6))) (q (q (w 0x16723b9c61b0c3a 0x18ac2fd47758c56 0x1dde1cd85028bf7 0x14823bcc7750c2d) (w 0x15542eb43fd87fa 0x14642ab86228aab 0x5fc03a45d78b36 0x5e403a477b82d6)) (q (w 0x153c2b5416782ce 0x15ae2dc854f80d6 0x11c2b086250ab5 0x184c27d455b80d6) (w 0x15662ac838909f7 0x11fa309c17b00e9 0x15542cc477d8676 0x1e0631485728eff)))) (q (q (q (w 0x166a3c1c3910785 0xf64381459b8aae 0x1e1625d85288e07 0x13723c3c3930a05) (w 0xa3c00744dd8492 0x2e4065800e8f13 0x6ec0e6800e8f17 0x1e3e2fd86168f1b)) (q (w 0x1e46230849f0929 0xada30dc61d0c35 0x8400747938506 0x16962ab85a48f2b) (w 0x3a3cbc0e3056d 0x2e414e47998172 0x126c28f479b8512 0x1e7e21483ae8f3b))) (q (q (w 0x14aa3d0c42f0a55 0x189c2e047a38846 0x1e96035836b0ac6 0x16762ce862b0ae1) (w 0xf9c29047a781fa 0x1ea63ba858687cf 0x14723aec0bf0eb9 0x71410547ab8936)) (q (w 0x18742f947ad8956 0x18761e885168be7 0x132429747af8a7a 0x1ece3b586188f63) (w 0x132429447b5874a 0x9a40de82048f6f 0xa24059829c8f73 0x1ef620c852c8f77))))) (q (q (q (q (w 0xe923b9c773061d 0xe4c1d747bf8716 0x1f0e143829a8f83 0x17c23e2c1b50535) (w 0x99c03a46298c52 0x1d963b285f08f8f 0x1d23e4c5530b2d 0x8ee11d87cb8282)) (q (w 0x1f362fa86110ba9 0x11ca177c2ef00e9 0x14d23b8c2970ee2 0x115c23947cf85ee) (w 0x1f4e13a82968fa3 0x11fa3eac59b052d 0xb7c36d47d78666 0x1f6e1a583c68fb3))) (q (q (w 0x14543eec5530c3d 0x50c29b45f58bea 0x1f8618482b68fbf 0xa6a3f1c4bb0f79) (w 0x6e415047e58372 0x1fa63b187d28fcf 0x3a3f5c24100e9 0xb123f6c2930522)) (q (w 0xb5435347ef85ba 0x1fce3bf83a48fe3 0xada3fac1e700e9 0xbec03a47f785d6) (w 0x1fee18987f985f2 0x19ea3fec53d0e6d 0x5c437647ff8f46 0x200e29e86769003)))) (q (q (q (w 0x14aa402c5070e49 0xc0415b4807885a 0xb1c0a087ea9013 0x4f609e87eb858a) (w 0xb1a176c2ed05dd 0x10ec22642ef842e 0x2036213852e9017 0x14da3c4c28d0f11)) (q (w 0xc1403a480f8876 0x14dc39e48118606 0x50e0b481430282 0x2002409c2cb0dc5) (w 0xbf4161480182de 0x17062e0836a85fb 0x147a40ac21500e9 0xd2c1e54817895a))) (q (q (w 0xbf610a82fc9033 0x1d408a82ff0589 0x85c16142ff85fa 0x60403681849037) (w 0xd44252834c8303 0x20763138540830b 0x1f6a40fc45708e1 0x8f403a482181d6)) (q (w 0xd2c3c148238112 0xf841ef866b0cda 0xf6c3354825879a 0xe441a588278cda) (w 0x191c07583c50792 0x14da412c3cd104a 0x14f4334882985ee 0x199421d88250a36)))))) (q (q (q (q (q (w 0x141c28486750cde 0x209a412c67d0a0a 0x114422683830852 0x92417d807502fe) (w 0x19a433d85330a6e 0x18b421d86770a7a 0x19c2316c671079a 0x200c3344827886e)) (q (w 0x19ea401c44d02fa 0x19b441388030852 0xf641e886710c8e 0xf3428a862d0cde) (w 0x19da316c67d0a32 0x18b6338862d104a 0x1d2060c0c10761 0xe5c1e1480381ce))) (q (q (w 0x14aa413c435104b 0xce423f482b883e 0xe44281482d838e 0xccc24e847e905f) (w 0x71c105483188c2 0x159c30385a89067 0x20d6142829a8b53 0x20de0bc826f062d)) (q (w 0x7ea2edc62b0bb5 0x75c154483983ae 0x127424b483b8a1a 0x146a41ec4610696) (w 0x3ac15c483f87c2 0x5a60b486129083 0x82c23f801d0675 0x126200ec82d038e)))) (q (q (q (w 0x139c1ab84d10682 0x184e19b847e8677 0x18842bbc5ef0aed 0x211628d80fd1087) (w 0xf8441f884301fd 0x64410d48438086 0xb94154423f847e 0x158c035884783aa)) (q (w 0x142400085410a86 0x150e13c80d501b2 0x15261b585490b89 0x1b420d1c1a30401) (w 0x1414284874b1042 0x21261ed85188b8b 0x2ac1d2484b8a0a 0x213e282874a909b))) (q (q (w 0x40a428c4030a41 0x21561ee88538086 0x148242bc4a70a39 0x3ac15b485987ea) (w 0x217619387be90b7 0x11cc42fc4f50749 0x115c262847090c3 0x2196193847490c7)) (q (w 0x11ba433c0eb078d 0x18a42c4486988ae 0x1e063c085d290d7 0x21b62c586110ae9) (w 0x97402182010206 0x174c2f8886090df 0x17c629e851a8ba7 0x1b422e1c5c306d5))))) (q (q (q (q (w 0x3b415c46d18a12 0x11cc3e683a490e3 0x186428c84ed09de 0xa822a8c5d30aa2) (w 0x71414d45d38396 0x14643d983a290e7 0xad23d9c5070716 0x18942b0487583d6)) (q (w 0x162a43bc06b0b92 0x1f742c545538aa6 0x21e6250851c8fbb 0x1aa43dc0c90539) (w 0x155c2bc45638ac6 0xa5c3b1851a8aaf 0x9b413280748af3 0x21f61a1848a8ec7))) (q (q (w 0x21fe06e850f0555 0x1482440c1a70e89 0x1f242c5488387da 0xa5c27c83a28b17) (w 0x21a619388688f93 0x1f4a442c1cf0571 0x3542a34887834e 0x13cc1d1488981b2)) (q (w 0x209e1a588269117 0x1da2291c3ff0a45 0xd9a22fc45d08be 0x1f34237488d80b2) (w 0xe2c1e78327074a 0x22460558102911f 0x224e14f85010761 0x1f2a44ac5010541)))) (q (q (q (w 0x1f2e15c82b7048a 0x225e1c883e5075d 0x11c244cc2750559 0x21ae22b883910d6) (w 0xa8244dc1a70401 0x171c1b5489d850a 0x19f416b86f686d7 0x227e13483108b8f)) (q (w 0x14aa450c397078d 0x35407f48a3881e 0x229e06e80fe914b 0x22dac6150b69) (w 0x4c229fc6250a7e 0x832454c06302da 0x144419420d80ae 0x20ce206853680a3))) (q (q (w 0x232455c38b0779 0xc2403a48ad80a6 0x140415c4309860e 0x9bc3e348af878a) (w 0xbd417980748f8f 0x103c20683c29163 0x22d61a684969167 0xadc15a80e70fe9)) (q (w 0x22e61c583a2916f 0x11ca45dc0e50789 0x7ea1cfc4f5073e 0xc522c5c2970b16) (w 0x22f63fc807504ca 0xc5245fc4210ccd 0x18c09448c185e2 0x141c28486c29187))))))) (q (q (q (q (q (q (w 0x231e20882c4918b 0x195a464c3d10e49 0x181c2b348cb87be 0xba42d4806a8acf) (w 0x16a61a583c885d3 0x181e1be84d109cd 0x23362b086250af9 0x1aa467c3db0e09)) (q (w 0xc0446348cd919a 0xa2c17f48c78516 0x234602c810e85ff 0x234e17b86451161) (w 0xace01780310565 0x14ea46ac0eb0791 0x47409648d78876 0x13ee31584fa91b3))) (q (q (w 0xada46dc1190589 0x47416248dd81da 0x8ee044823a91bf 0x11d22d3c62b0b4d) (w 0x812470c61f0ede 0x86c113404b8096 0x15062a0800091c7 0x15be000881d0add)) (q (w 0x22322b3c56700d5 0x3741dd481d8696 0xbdc18b488d8716 0x239e22b848891cb) (w 0x113a474c38300e9 0x10fc303c5390c0e 0xb402f48eb8ff2 0x2326464871680bf)))) (q (q (q (w 0x7c20fac03103e9 0xc40f941f18062 0x3be01780ee83e7 0x3c2079c02f01e5) (w 0xb402d40f1805e 0x176016805c80b7 0x3823f2c2870fc9 0xdd41c040e1804e)) (q (w 0xd1601583448703 0xd221a3c02b068d 0x9402243498056 0x11e0128046808b) (w 0x10ca197c31b065d 0xdec26b437986f2 0xcc618d83308867 0x77a0eec02903b9))) (q (q (w 0x1643d641df8052 0x1eb614387e689af 0x1eba17ec28b05f9 0xf7c44847af8a0e) (w 0x22361e9888c8fcf 0x1eca2adc0250ab5 0xc8422f47b387a2 0x2226013888888bf)) (q (w 0x22a6c54d0001 0x159403540018a96 0x15862b0806a8a97 0x242035c56900d5) (w 0x180c25c40918ada 0x12e630084b88acb 0x16ea048c62b0121 0x18442fe45698c22))))) (q (q (q (q (w 0x16ee308860e8adb 0x16f22b2c6110ac9 0x17bc2ef45bd8bde 0x163e2d8858e8bbf) (w 0x15822d8c6250bcd 0x189c2d945618c4a 0x150631385408b67 0x16da2e0c6270b81)) (q (w 0x17b400045b78c2a 0x1ae2f6806a8003 0x16122afc5ab0abd 0x16ac2a645858b56) (w 0xd1618e83448a9b 0xd221a3c31d068d 0xddc1a2431d863a 0xd1e1bb8346868b))) (q (q (w 0x3a18ec3770639 0x18c400743498066 0x179e317800e8b57 0x3a2f6c645001d) (w 0x18cc00745ef8c6e 0x180631f800e8bfb 0x3a301c643001d 0x18f4007460f8c76)) (q (w 0x1856287888c8c23 0x1712038c0710279 0x9c2a1413d87e6 0x171613a82a88a87) (w 0x19ca312c2750555 0xeca313c663034e 0x7b42f6462b8a02 0xf84382462f909e)))) (q (q (q (w 0xf8432a46318cae 0x1c0c32943d587aa 0xf8438743d587aa 0x16542cf46378cc2) (w 0x1c941ec86568c77 0x1c4431c85468c7b 0x26c07946538df6 0x6941004663828a)) (q (w 0x126c230877c8ce7 0x223625d84708e07 0xc72431c1a510c5 0x7f218ec3770ad6) (w 0x7fa2b5c1d10332 0x93644481d5049a 0x2222448c52b0dc5 0x22c13848ed83a2))) (q (q (w 0xc5c3a4844f09b2 0xb740eb84310a72 0x176c43f82ad0c2a 0x3fc3aa85710eea) (w 0xfb4397850f01ba 0x1c3437a80430e76 0x9e405383cd0a56 0x14e61ff873a8117)) (q (w 0x14ac448867b0116 0x23b60ea88ec8117 0x2244166852b0cf5 0xa2405a829c9123) (w 0x23c6143860291df 0x10c421d86150e5d 0x177c3aa873b089a 0x1d52479c65f0b46)))))) (q (q (q (q (q (w 0x1cec22688f58876 0x197c479887f0e5e 0xe1a479c2df04f2 0x27c227813100c6) (w 0x185402180ff0862 0xffc397870d01ba 0x15dc2ef873b07da 0xf3432f87210b46)) (q (w 0x1cbc1f6873a91ef 0x23cc47b887f11f3 0x1c8416f82790cbe 0x23de1f8851c91e7) (w 0xb3433d48fb8942 0x131443248f391e6 0x23fe16586a691fb 0x23ce29586e311e6))) (q (q (w 0x240606280b50c01 0xa8c09882250a5d 0x1ad444887e51202 0x1a92112c8f30ea2) (w 0x23cc37082250596 0x89647986e10592 0x202a35ac38d0745 0x35404846e187da)) (q (w 0x10c1004091871a 0x84c08982be9017 0x1ac2b385910af6 0x84e31d82968227) (w 0xafe18c826d0ff5 0x105414d818f0a05 0x31405a8603050e 0x20c0458131025a)))) (q (q (q (w 0xc6418987f904da 0x1adc3aa85210c86 0xc9c430408b8dea 0x16461f888568af7) (w 0x14340eb84570915 0x152c2db83468c77 0x75c021803d0ff7 0xef407f82e705ca)) (q (w 0x176c2bb887f055a 0x9e42c985990eea 0x15f2172c0dd0a1e 0x4e40b083790b62) (w 0x3fc07e8615007a 0xf4c2d185770bbe 0xffc45a413981ba 0x1d243d584610936))) (q (q (w 0x4e415681cf03ae 0xa5c16881a70e86 0xf4c1c580dd05ca 0x1cec370872f0a1e) (w 0x9e404580ab0eaa 0x197c37186430ea2 0x14ac39086410e26 0xfb432b408b844a)) (q (w 0x27c14e41398a42 0xdf42274225874a 0xc9c23942e58862 0x14d411e84da8afb) (w 0xa6a2d8c2f711ca 0x56433846e18506 0x22d604980f09123 0x239615a82b90292))))) (q (q (q (q (w 0xae404f80d301fd 0x7fc0cb81cf053e 0x11c2479c2830402 0x10dc29b4901834a) (w 0x163c2ab88f29207 0xee4172835a920b 0x24263b78470920f 0x226a485c56d0b2d)) (q (w 0xb2436f490d8086 0x24461ee857a921f 0xc6418982f50ec5 0xa5c27c884c9227) (w 0x17e42fb859b0aaa 0x1164238491588e6 0x2540684917897a 0xb3c48986a681a3))) (q (q (w 0xffc42b49198c86 0x246e407872e90af 0x246448ec2c90de9 0x247e36786e30d6e) (w 0x7240dc80b50c05 0x1b8414e86a70cf6 0x248614182cb059a 0xc62491c3ff10f1)) (q (w 0xbdc18949258496 0x892494c755124f 0x1cec1f6872f0716 0x8961e68283064e) (w 0xe2c1a1850b120d 0x1d2439d83ed0e5e 0x178411287430f3a 0x10c48285bf0bb2)))) (q (q (q (w 0x1bd412e85390e1a 0x247c29083cd1252 0x1d34367865f0e42 0x22e045852b0ea2) (w 0x1a4a112c1c90545 0x1702045c08b0a56 0x245c23a85398656 0x13ec23583a4920b)) (q (w 0x66c0d48541071a 0x245c29c886088d7 0xcb42a0446b88d6 0x13e413f8281074a) (w 0xe7c27d446b88d6 0x9fe13f819b08b6 0x3820b0c8cd02c1 0x3861c5838d0ade))) (q (q (w 0x96e12d815d061d 0x14e635487b10e89 0x106a093c1270745 0xe922b7c5490bca) (w 0x802483c3a306e6 0x139a00bc037002e 0x1dcc28d491f846e 0x1522495c25d1253)) (q (w 0x106c2f2856709aa 0xdbc1b683a88a93 0x24aa2f2c4e906df 0x139a170c2e102aa) (w 0xa72496c37506f6 0x94080492f8506 0x72c3994931804e 0x13542e149338d3e)))))))) (q (q (q (q (q (q (q (w 0x13562a085450ac6 0x40a2b7c9070add 0x11c249ac03d02ba 0x3e40ff49378336) (w 0x3e60e8827b055a 0xc5249cc5090d55 0x55c081493b8496 0x34c442493d807a)) (q (w 0x18c3fc488583fa 0x152435a84d4927f 0x152627184e906de 0x138c48282370ac5) (w 0x158c1c0891e8d6b 0x1ad426185c10b96 0x8dc43b83808d6b 0x151243bc4e309d2))) (q (q (w 0x12140e984fb0502 0x152c30484330a0a 0xe92140c23700d6 0xdac2a6838d0146) (w 0xe3626184bd08da 0x5c24084bb0a91 0x140c1c483a50646 0x180c0c3828708c6)) (q (w 0xa0c17b82b688db 0x241426185c0897b 0x12f436744fb922e 0xaaa25ec0d301b2) (w 0x9fc2a242e785ce 0x158c23580a30152 0x131c2f2446b8a96 0xf41958876898f)))) (q (q (q (w 0x202c0fd820108ea 0x179612b84c5034a 0x152c2a181d50559 0xdaa2a1c2790a12) (w 0x9fc23985250656 0x152c2a2845b0336 0x6240ff427f8a9e 0xa040ff46098402)) (q (w 0x13a438684b70086 0x11341be83eb09ce 0x5c39d843b089e 0x13bc28383a50e5e) (w 0x1c4c37e864109d6 0x18643b5858f0c2e 0x974170861f0b76 0x146c3118557126a))) (q (q (w 0xdaa140c75507be 0x11ac2798525120e 0x18a43b586170a9e 0x155c49a82e10c32) (w 0xdae1ef851b0c46 0x9740cd838d0a91 0x245c35a81fa88d7 0x18a43b5858f08d6)) (q (w 0xb8430f85bb0c32 0x155c49a825d059a 0x11ae1ef851b0c46 0x66c1d281d501c1) (w 0x210c405832703fe 0x188c2c7846b0086 0xb8428d86190ed6 0x802070c25d07be))))) (q (q (q (q (w 0x384235c0370352 0x146c311858f06d6 0x11b2070c25d07be 0x72c15180c5016a) (w 0x3843a182cb0d4e 0x1c4c37e86410502 0x16ec30c876b0b1e 0xb8416486b70c3e)) (q (w 0x1d3412e82cd0cf6 0x188c2ab89350dc6 0x38632f83df0a36 0x113c22683eb070d) (w 0x1a9c031873b0876 0x163c38986410bca 0x187c2dd86190c52 0x1d34166867b05c2))) (q (q (w 0x188c283872f0eaa 0x23fa140c3df0a36 0xdae04f82a30396 0x51e21f81470c0d) (w 0xf410081970545 0x51c03a822d04fe 0x190c38986fd0c82 0x2a4051809f04ba)) (q (w 0x18c39d87550cbe 0x1d0c2f282810d4e 0x27c095813106d6 0x185c389864101c2) (w 0x16ec30c86290b1e 0x188c16486b70c3e 0xb3433d82e10a36 0x197c37183df0e9a)))) (q (q (q (w 0x51e231848081c3 0x1c8213fc15d0a95 0x386045852b01c2 0x16ec39d843b0c0d) (w 0x1cbc1ef851b0c3e 0x142436782f70a0e 0x1b3c17b83150496 0x23ac45e42818a12)) (q (w 0xaa423588ec85c3 0xbdc36782790556 0x1dc136831505ba 0x19042f286a705c2) (w 0x1dd432187130dfa 0x5c1ac870c86d7 0x23b441e831d006e 0x1cbc3a481cf03aa))) (q (q (w 0x21fc41d82ab0552 0xb7417b86cf04f2 0xb8403b826d062a 0x190c38986fd0c82) (w 0xd4c21d840888d7 0xdf41c0844f08a6 0x17242e084bf09d2 0x11b626385630ac2)) (q (w 0x1cba25bc2dd0625 0xc5406e823d11ae 0x23ac3fc80ff00ea 0x131e3218077007a) (w 0x11b425b81d50551 0x249c3678279098e 0x1904390846b0d4e 0x1dd432f87130dfa)))))) (q (q (q (q (q (w 0xdac3a1873b0dea 0x1d3437a865f0e42 0x163c30b85110e76 0x18a43b586230aae) (w 0x16ec31085bd0c32 0xa041ef851b0c3e 0x197c37a874d0eaa 0xdae37a89250e42)) (q (w 0x1b3c09b82790555 0x1dd425e8927108a 0xc62235c51b0c2e 0x1adc16786a70ec6) (w 0x190c1b5813308d6 0x1d343aa828107be 0xdae390865f0dea 0xb84138823d0a69))) (q (q (w 0x1dc3fc873b062a 0x190407c85450a86 0x1dd432187130dfa 0x16ec311858f0c2e) (w 0xa041ef851b0c3e 0x1b3c05480a30e9a 0x24fc35340f9924e 0x190c1258257062a)) (q (w 0x3e425e82e6847b 0x249c3678279047a 0x29c35b867b0262 0xa041b5809f0156) (w 0x146c30b87750eaa 0x1bd432f872107be 0x15fc0d840f98e9a 0xaa447682aa8363)))) (q (q (q (w 0x6640e881fa847b 0x68e01b81a28333 0x14ac37180e101f1 0xe5c281408b8116) (w 0x3e617b880e81c3 0xa06230849d08f9 0xcc2170c45b126d 0xe24281436b802e)) (q (w 0x2d4062860e88d7 0xf84380446d8ce2 0xcb40d48860896f 0xa6a25ec6290ed6) (w 0x116c2a244c78396 0x14fc0d8445b8b86 0x36417341b18402 0x9e442342e784f2))) (q (q (w 0x8dc11881fa89d7 0x14fe22c8900846f 0x150e382834b0e49 0x140a2a4c3eb104d) (w 0x22e22bfc39b0512 0xa1c30045c387a6 0xa0c14f45e58512 0x1ad605a82a08c0f)) (q (w 0x1f6a3dfc3d30f7d 0x1a7a413c0ed0732 0x177c2d148459106 0x3bc0a48312908f) (w 0x56442a48b98796 0x1e0407f48d7814e 0xfb428e4781874a 0x7c612381f091d7))))) (q (q (q (q (w 0x135247fc4970926 0xdfc06b80db03a6 0x122c2438329064a 0x17fc1ac835b1156) (w 0xf7402185bf0bc2 0x10ec3c140db8686 0xc96061889c83a7 0x9ee13d827d0a81)) (q (w 0x69412b84c510d5 0x21ae14182b88b7f 0x200a260c4c10a7d 0x14fe15a82b703de) (w 0x200e01b80a50205 0x1134229843f11d1 0xebc011833c91d3 0x24162b685a0867b))) (q (q (w 0x22e645c813f01dd 0x245248fc2f70ea9 0x66c1c64915834e 0x220c397493588de) (w 0x24fe16b86f4926f 0x12c44a0c3ff0a41 0x11a40fb873b0906 0x13d43f982969287)) (q (w 0x1fce0d3891509ee 0x29c2aa87bf126d 0x13d40d48934922b 0xf7405383a51222) (w 0x23cc3674911864e 0x3fc0a7892501ba 0x23ce02183dd10aa 0x235c37a88830e5e)))) (q (q (q (w 0x17dc48885d90aae 0x1fcc35b89150b1a 0x128438683dd064e 0x1bf432089430e92) (w 0x1d3439d80a70e26 0x235e48f87928bef 0x129c38680a711e5 0x1cbc2c685f70e86)) (q (w 0x37446b86ce91e7 0x15c42ed88ab01a6 0x1cbc285834311e6 0x126c3a4873b1106) (w 0x1d0c253870d07ba 0x1b3a46bc6b70bee 0x7fc0cb81d70dc2 0x1bd40ac825d10de))) (q (q (w 0x1d3405386b711ae 0x10c1ee849b0e92 0x17dc3a184a70e1a 0x117c06d458d8b1a) (w 0x241c455832901ae 0x142c1c583430f7e 0x176c2ab83dd014e 0x24dc2b9876b0ae2)) (q (w 0x36e38986fd0c82 0x117e1f688f50791 0xa2c3fb457181a6 0x1b3c48c86e30fef) (w 0x34c2b8872f01ba 0x36c42a80ff029e 0x29c2c682d70dea 0xd3c3a4874d0e76))))))) (q (q (q (q (q (q (w 0x10c1ee849b0c86 0x17dc3a184a70e1a 0xee420c82e481b7 0xe2c1a185c306b6) (w 0x1cba172c3dd0a16 0x53c06982e508be 0xf74053885501fe 0x16f42aa85df0086)) (q (w 0x1c341a780db0aee 0x1d0c24d84a70e92 0x36e39d86430bee 0x20d2172c021019d) (w 0x137c1ab445f837a 0x17542fd8569090e 0xd0c44787bf0ba2 0xc9c22b83dd0a16))) (q (q (w 0x1d243a1893706af 0x12b425184a90e1a 0x1cec3a680db0d26 0x211c30a40db814e) (w 0xa4c46d44df90fe 0x1636148881a8ae3 0xa5a2efc5710c06 0x91c29a41ad835a)) (q (w 0xb2435b4247848a 0x11ec29745f79242 0x10a4295447b8766 0x1efe28083ae8c2b) (w 0x40240dc461092d 0x211e021820110da 0x1b6a436c4a90a3d 0xfe4290486f9056)))) (q (q (q (w 0x149e2118526911f 0x202a3f9c0ab0fe5 0xe8246bc5f90b1e 0x92426d48db8f9a) (w 0x23d629b88f38a66 0xfe428e4911886e 0x246612b880a922b 0x247e156859d01fd)) (q (w 0xc62490c4270a55 0x24d60b9892584de 0x136a49bc4d10a65 0x1314271494385f2) (w 0x251e251851e928b 0x252627c84ef0479 0xeb24a5c0bd0539 0xe2c1dc494d8722))) (q (q (w 0xd441f8834e929f 0x25460de829a86a3 0xaf23d3c7a70c49 0x238a4a9c28d03da) (w 0x82a4aac1bf00ca 0xeca4abc0190042 0x69c0fd43b38646 0xc9c3f9495984ba)) (q (w 0x118423181f48fe7 0x28c054854092b7 0x7fc3d482ae92bb 0x3741a188aa8f53) (w 0x52429b495f8a1a 0xf0c1e4839901de 0x13dc24549618876 0x17742d2856d055a))))) (q (q (q (q (w 0x122a2d2c50d0bc2 0x13e427a82ad120a 0xf5c1a185a5077a 0x3ba2d2c50d01ba) (w 0x7e407f40ef8296 0x7540e885468bbb 0x17a62f483788bc3 0x1462437c86f0dc5)) (q (w 0x259640f89638eca 0x14ca4b3c5050a29 0x250e20688331286 0xc4c18887df1045) (w 0x5bc18c47df85ee 0x1ec03e84e89047 0x25a620c852a80f7 0x58c03a496b8b86))) (q (q (w 0x69c23a416382e6 0x8c4117848882e7 0x74e1a581d28463 0x122626c82f90a69) (w 0x14624b6c76508e1 0xaea4b7c1fb0fba 0x99c458807501ce 0x116422d497184de)) (q (w 0x13dc4b6851888b3 0x13d423744f789e2 0xab24b9c3a512db 0x25420b45dd8bba) (w 0xbc3b640958736 0xe6e00785ef0692 0x125a3b6c1bb0f85 0x11840e381b70692)))) (q (q (q (w 0x21c614788708f87 0x21e10380870415 0xd223f9c3dd0fe5 0x640864349851a) (w 0x17408649758212 0xa340f682b892ef 0x1e7e1f1879e92f3 0x1c920a2c14501e1)) (q (w 0x195c38b897b87a6 0x1e663cc83ae92fb 0x25fe06281c30545 0x148a3e2c2870f89) (w 0x26c0a24981895a 0x1ad614486b4828b 0x260e01780310571 0x1d7e1ca875f1129))) (q (q (w 0x14ca030c0610251 0xa3c0784895891e 0xc601882ba81e3 0x110447a4985805e) (w 0x134c10884b8930f 0xae40a482b48423 0x262608c812e8973 0x11fc11c846103e9)) (q (w 0x644ab8023041e 0x99c0b1498b800e 0x82a0b1c3110626 0xd3202dc08700b6) (w 0x67c1c640878066 0xd3624f881a833f 0x58e0b189351161 0xf12028c4ab00a1)))))) (q (q (q (q (q (w 0x12a40dc3cb06ca 0xa2c15a404b837e 0x7ac1a648b185d6 0x16960eb85a4926b) (w 0x263605f81c3053d 0x171e0be81710b8d 0xab24c7c4190741 0x84e13a80ab0426)) (q (w 0x1d524c8c25d03f5 0xd3a29cc2d50a72 0xcc0c2434f8066 0xd460198350830b) (w 0x1b42038c06d00e1 0xac18e462f8c5e 0x12e135804a863b 0x257a048c27d0121))) (q (q (w 0x142428a427d879e 0x1f0e24f87c292bf 0x72410c3f31041 0x260c3e5401d80a2) (w 0x22e0fb808a80a3 0x25223e5c00712a9 0xa42f04949863e 0x1d6e287875a8bc3)) (q (w 0x21da1bdc37b09a9 0xe443cf44d5925a 0x24605180908f3f 0x136a43bc53d1255) (w 0xa426a406f80de 0x24ae08e841689ab 0x122a496c11d025d 0x14340eb88871216)))) (q (q (q (w 0x123c1e1490b88ae 0x180a4aac5010a66 0x180a4c9c1b90392 0x25fe47787c512fe) (w 0x114a2cec59d0555 0x57a229c42b07ee 0xfbc226415f919a 0x258c48048cd8876)) (q (w 0xe6445d496388ae 0x1f263b587c89177 0xa824cac03d0201 0x1f5431149978376) (w 0xc9c1ed89728fab 0x266e12082269333 0x18aa02fc01900bd 0xbc4161462b8672))) (q (q (w 0x20fc3ee880a933b 0x12f605484bc9017 0xa5a41fc0ab0745 0x67e05581ad033e) (w 0xbba27bc4f7052d 0xa72177c11d0fda 0x1c177499f850a 0x9d443f42ef8016)) (q (w 0x1a3c12e87369343 0x1f463b287d09347 0xef61c580dd0779 0xa9e15784f1054d) (w 0x3f2157c0bd0545 0x1334294413b8276 0x17d62fa881e934b 0x146240fc1a703f9))))) (q (q (q (q (w 0x23861ed832711c2 0xb9637082e5125d 0x8ae0df801f0455 0x22724d3c19712dd) (w 0x86416149a98396 0x38e07182b89357 0x21ea4d6c0bf0545 0x494093487b850a)) (q (w 0x49e0d384f6824b 0x4ba27bc5e10559 0x16040d749af80ca 0x70c4d640018002) (w 0x15362a685b8835f 0x19ea2c0c28b0571 0x19d24d6c721084a 0x23e43a849b185ae))) (q (q (w 0x26ce16b866e91f3 0x24024dac3ed085a 0xa5a480c4ed098a 0x1fcc382477f8efe) (w 0x154c44280fe936f 0xa5c2cc85970aee 0xe5c495488589e2 0xf943ab49b98842)) (q (w 0x27c19187709377 0x13b427883ad075e 0x13bc1ee883e8ee3 0x1dfe27880ab0efe) (w 0x11843e1801d00b5 0xeb401183ae80b7 0x16e24f805a875b 0x19c23e1c2d110dd)))) (q (q (q (w 0x19ea4dec41f084e 0xc0446f49bf927e 0x247443749c18516 0x270e3f886f4923b) (w 0x2716367850f0e5d 0x271e332850f0cdd 0x4c24e4c4410a6d 0x1baa094c1290822)) (q (w 0x271c16b86bd0a1e 0x10ac1c889ba938f 0x3be07783c29377 0x1b124e5c50b0e91) (w 0x1b0a4e6c7250a1e 0x142c35046c38a16 0x272c39746a18d3a 0x1b2428787289397))) (q (q (w 0x1b0e28686c2939f 0x274639a850b0e49 0x69c31387a10e85 0x1bac28586ee93a7) (w 0x1b0e36189ce93ab 0xf0e1c884410785 0x1a6e39087b70d35 0x203c299806f0611)) (q (w 0x27424e7c0330876 0x1b124ebc3f107fe 0x1cc24ecc7350a1a 0x70423f49db8a16) (w 0x276c3a549dd88c2 0xad4248853493bf 0xb24437828b0602 0x165c25d890893c3))))))))) (q (q (q (q (q (q (q (q (w 0x69c05588870a52 0x1c0435f870d0e0e 0x1a62344c4ed0d12 0x1cea34cc70d0f6e) (w 0x1c1e44787ff0f42 0x242639e842d0cf9 0x1e7425089e10d11 0x1a2616b87070a3e)) (q (w 0x1a244eb86990961 0xb5c29589090a42 0x19aa344c51f05aa 0x1a242568705085a) (w 0x19ae29582d70a3e 0x1a2638b842d0cd9 0x1a8234cc4270c4d 0x1a863ce87b7108a))) (q (q (w 0x211639988690e69 0x26d4216850b1361 0x1a8434c8947108a 0x20fc3bf85d50ede) (w 0x12ec20c866b0d12 0xf3427785290a56 0xb5416b87070a42 0x272c4f089c4885b)) (q (w 0x10b43aa88f9076e 0x10b6290851f0a22 0x1cf43a583ed13b5 0x1a663ef87ce8cd7) (w 0x1a543a287f30e45 0x1f7c1e080308d43 0xc617b87cf0a6e 0x1cf4387888f0d41)))) (q (q (q (w 0x1e8c20f84068783 0x147c25085210a56 0x223c39d46a181ea 0x249c22385368e0f) (w 0x1fcc390444785ee 0x111c4e2477f8e86 0x1a8438384070dea 0xf04216852101ea)) (q (w 0x147c251879d0942 0x1c143f987168783 0x220c1f3868f0e66 0x128c3ce84a10782) (w 0x111c36143c18a3e 0x19ac4e8842d13aa 0x1b121f3c5210782 0x1bb439a850d0062))) (q (q (w 0xf0433583e71106 0x240a018c521085a 0x1d8447443c18602 0x1be037807487cf) (w 0x10b639989b70d1d 0x15e627881a70af1 0x141c3988549109d 0x14e22a4c0310ea6)) (q (w 0xb5c2bc85399212 0x1d4c1ef80ab0a7a 0x2202335c74f0062 0x1e24281888508c2) (w 0x10a43cf83ad013e 0xe4442786d10c8a 0x1d4c283873107c6 0x3d431b87550062))))) (q (q (q (q (w 0x1c3c02180310ea6 0x1d522a4c73d0a92 0x1a542a487230cd6 0xc439c45498dee) (w 0xf0a335c8050c6f 0x152433583e50696 0x19ae31b85050e6a 0x140c14582c90db5)) (q (w 0x1bb436287250722 0x18dc284850708c2 0xc0416486d48d43 0x268c40546d58d7e) (w 0x1bb438281a70ffa 0x19ac31b86a10e66 0x18dc28287348cd7 0xb24342466b8cd6))) (q (q (w 0x19ae335868e8d0b 0x1b3c371828b0a05 0xcd41da46a18592 0x15c404f8603135a) (w 0x15e41f282ef0602 0x1b3c3a1872f0dc6 0x24fc4df82c90fe2 0xed62848507073a)) (q (w 0x163c38e81cf12b1 0xa2c1808623056a 0x1c6436086d70a36 0x1b6c46387b087cb) (w 0x1b5e16a82c90d3e 0x1c6628487078d8a 0x1c6439987fd0af1 0x1c5c1ef80ab0d1e)))) (q (q (q (w 0x19ac31b86ed0e76 0x201c33c466b8a92 0x19ac018871985ae 0xc43a880310de6) (w 0x1cbc4dd867a8f13 0x1e84337479f8e42 0xac44b047df8e2a 0x203c1a585a9107a)) (q (w 0x22063ef843b07d6 0x1c6c39489bb0ce9 0x1c823cfc79f1102 0x22321dac53d076a) (w 0x1c54393876713a6 0x1a241f3471589da 0x258401783070cda 0x10ec1a585a90f06))) (q (q (w 0x114a183c80f07d6 0x53c38d867506fa 0x134443b830709ce 0x10ec407853305ba) (w 0x3d43cf83b50e2a 0x141c282866b0a92 0x186431482d704ba 0x14f428d861f0b76)) (q (w 0x118435043b58f12 0x1c843a4872f0722 0xf9e28485070a0a 0x1a6c229c7a10ffd) (w 0xf9e16b83e705aa 0x19b63a1890d0e19 0xb2431387a107c9 0x1c5440786d51016)))))) (q (q (q (q (q (w 0x15241da83e70cda 0x97428485070cd6 0x18a4311858f05ae 0x1e2429e851b0c32) (w 0xf96283872a876b 0x19ac3a686150e39 0x178c20d43b5876a 0x1a5a1b5c36b0b6a)) (q (w 0x160436786c70f62 0x53c06981cf0116 0x10c42a884303fe 0x2134483841906d6) (w 0x155c2c7876b107e 0x146c311861905aa 0x97429e82d70af2 0xe7428480f509de))) (q (q (w 0xc04487436b8156 0x1cac28486cb101e 0xed41b585490a0e 0x19a21b5c66b0f12) (w 0xc0436982d1100e 0x10ec28486bd0a6e 0x20221dac5070dd6 0xed437a43e78516)) (q (w 0x1e24335854906d6 0x1d240e9872e86d7 0x185438d43b58e42 0xb5c1da87df060e) (w 0xf34283850501ea 0x1854386430787be 0xf841ef83070e02 0x1524335878906d6)))) (q (q (q (w 0x1ba40e986e6860f 0xf8418386ef0dd6 0x15241b583cd07be 0x1e2428385050cd6) (w 0x203c180868483a7 0x1a3428486830d0e 0x74c33585490a0e 0xbbc30041d38f12)) (q (w 0x109c16d8678860f 0xdae29587b70d4a 0x1c9436282f71391 0x18dc284850703a6) (w 0xbdc36643b58e7a 0x106e3a3880f0a1a 0xdae018836b0ea1 0x19f416d87b70d51))) (q (q (w 0x240a2a4c755100e 0x178e462858185ee 0x19ae36780f90e5d 0x38420b809d0241) (w 0x1b24230841f072e 0x203c17b82fb05e2 0x141440385e30876 0x1424283866b0a12)) (q (w 0x1dc204ec36b0a92 0xdae214839107c6 0x1dbc41f87e308e1 0xa5c2cc85970aaa) (w 0xdac39180ab07be 0x1d1428381a70e62 0x13b427887530eaa 0xed404e803109de))))) (q (q (q (q (w 0x1604366454983a6 0x25822aac0310a1e 0x14341f587470696 0xbdc3f986cd0e16) (w 0x1cb430a880f0e3e 0x3d43a887410aaa 0x11422aac09d0062 0x1d435f838307d6)) (q (w 0x1b0431a87f30ef6 0xbdc17d82f90d8e 0x178c21d8615101e 0x141c284866b0a12) (w 0x74c04e85490aaa 0x240c1da409d876a 0x1a54284868305ee 0xc40e9809d0d22))) (q (q (w 0x74e1478348813b 0xa2c16281450579 0x51616486d90602 0xd260f581d30699) (w 0xd36180828b0579 0x5121dac9c10db5 0x1414462872903d6 0x142c3a341458a0e)) (q (w 0x141c39445498e5a 0x21ba2a4c5490a0a 0xb5c16486791382 0x141c0a286ea8aab) (w 0x1b4c1688668828b 0xb241da86708b03 0xed636286ed05ae 0x166631b85090e7a)))) (q (q (q (w 0xbe15d802f0d31 0x27436281eb05ee 0x166431b85090e7a 0x166631b85050e6a) (w 0xbfc0ba806311b1 0x19f448486a90dca 0x1bdc16b82d50592 0x155437945e38c8a)) (q (w 0xb5c16486668aab 0xc0440385810c2b 0x178c2aa8145101e 0x166404e803101ea) (w 0x178e180880e8b03 0x1d542aa8145123a 0x27401880f50b02 0x1c6437941458b32))) (q (q (w 0x201c33245558062 0x155428486bd05ae 0x1d422aac1450b32 0x5142aa86cf0a12) (w 0x213c3a941458062 0x12640c284948aab 0x12561ef84b6830b 0xaec15a843f01e1)) (q (w 0x3c60f582f71052 0x12de396850f0d9a 0x21bc40382d10cf1 0x1d443a9880f05e2) (w 0x1d4c04e80f5096e 0x12de0a285990062 0x1d4c25b841b0a91 0x106e0a285990062))))))) (q (q (q (q (q (q (w 0x191416881630cf9 0x213c0f588b10dca 0x106c0a2809d0da2 0x3c607888c482c7) (w 0x1aec40382d10cc9 0x10ec414880f05e2 0x3c421d88290d9e 0x106c284809d01ea)) (q (w 0x2760a2859902c6 0x2742a480f90d91 0x106c282850902c6 0xc60188599028a) (w 0x191a04ec8a905fd 0x195a078c2d71242 0x13b42be40f98062 0x8ec0108204828b))) (q (q (w 0x58e02689750216 0x19f200ec49f0039 0x1cf43aa82d7100e 0xc432f423b8dee) (w 0x12de0b6810e8837 0x14fa02ac05500e9 0x1c2229fc9830612 0x15f638e873f028a)) (q (w 0x160628f89e10475 0x14fc05d8049096d 0x270c180828b0bbe 0x1bb225bc91d137e) (w 0x216407c453f8b02 0x195428586588b03 0x14fc2c089d08a17 0x214401880f08a7f)))) (q (q (q (w 0x12da2ccc41b0b03 0x14fc2c085990806 0x214432744b78476 0x12de29f8031096e) (w 0xc425b88510a15 0x12de29f88830a7e 0xc264c18309116d 0xb24352809d10dd)) (q (w 0xc1a04ec63f05aa 0x1a9443780bb0162 0x109c16a82c9013a 0xc432e82d70cf2) (w 0x27625b86f30ea2 0xfbc183c3970789 0x273c1e444b78876 0xf2607583ef0876))) (q (q (w 0x1d427f84d90309 0xe9a0c2c1eb0612 0x13bc276846f0f9a 0x143c09c865488df) (w 0x271a277c0310c96 0x38229fc9c51242 0x11044aa8533091a 0x13bc29f83f50a3a)) (q (w 0x203a277c23b013a 0x27642c0c43b11e6 0x27411d853f09de 0x192c287865489df) (w 0x192c28686588a7f 0x18de22085328b33 0x13640b4841f1199 0x191e21d863f0a66))))) (q (q (q (q (w 0x143c39687390ea2 0x274366850d0e8e 0x13bc11d80310cba 0x1484201873c813b) (w 0x195a11dc0310cc2 0x101a277c031111e 0x147c25084ef088e 0xc411d853f0a42)) (q (w 0xba09cc0310272 0x273417b87cf0922 0x4e428f85210806 0xbe09c88590476) (w 0x4e6330885913bd 0x142c17b880f01f1 0xc401781390b32 0x5160d381448477))) (q (q (w 0xbc29083f513a1 0x16c21fac09d0476 0x220c361444782fa 0x4e411d83f5088e) (w 0xbe04e8031005e 0x191c39c41398ea6 0x8ee366850f0e5a 0x27431f86990271)) (q (w 0x197409c823b005e 0xf1209cc02f0062 0x7ac4b8423b8882 0x111e07387e087eb) (w 0x4e601781390ea1 0x7cc222883700e9 0xaec1468537048e 0x1b3417b80eb056e)))) (q (q (q (w 0x15243a3850d0ea6 0xbc31f865d0272 0x14e2017c031013a 0x30204ec46905ae) (w 0x2743aa40c18672 0xd444d409d8dee 0x188c04f858f020e 0x1b44075851b0af2)) (q (w 0xc433085070e62 0x27c2c54139805e 0xaf402781cf020e 0x4f44138501001e) (w 0xdac39183db0e1e 0x69c3aa81390e7a 0x13c412e809d0e8a 0x254c37b853d0c8a))) (q (q (w 0x1984283873101d6 0xaf601786d10062 0x1cf2222c1eb0575 0x1a5415e849187de) (w 0x1cc436880eb088a 0xbc01886610a0e 0x22840e982b8857b 0xae634a81eb12ea)) (q (w 0x137424c89750c5d 0x4f41a5882709fa 0xdac39183db0e1e 0x9740d381390eaa) (w 0x141c39886d101d6 0x1cf429e80310cc2 0x27415c802f0e8a 0x141c39886d101d6)))))) (q (q (q (q (q (w 0xbc37b80310cc2 0xc43308491057a 0x1d3c01785070e62 0xb3c48986a8813b) (w 0x3ac3fb86e50c8a 0x198436885070e62 0x27604e802f0062 0xc433085c70e79)) (q (w 0x3c420d409d813a 0xba078c0310c9e 0x1b5c04e4139900a 0x1240b68106827b) (w 0x177c024c2ff0176 0x26fc4e186430602 0x27409e82b9923a 0x1b14078813901d6))) (q (q (w 0x4f6376802f0a12 0x73c2c789910ced 0x18b4313834d0c46 0xaf616b81f70c2a) (w 0xacc2b880490c1d 0x1b6c180828b05de 0xb5416482bd0d3e 0x1b14075809d005e)) (q (w 0x4f4078802f0a12 0x1b62024c6ed0272 0x4f628388c50782 0xb5c18088bf0a55) (w 0x1132159c80f0592 0x18d4332842702d2 0x10ec29984d90566 0x142416b82c9027a)))) (q (q (q (w 0x1240b4c09d005e 0x141c39742b381e2 0xae217fc02f057b 0x1d3215cc6cf01d6) (w 0xae417f436b8a7a 0xbc04e85090566 0x3ac18342b381e2 0xacc37586bd0876)) (q (w 0x142428380f10092 0x4f2024c02f013a 0x1bac09c802f0592 0x3c6017809d0a0e) (w 0xbc28487070139 0x73c1a686da8273 0xb2404e825d03f6 0xf3428d86230b1e))) (q (q (w 0x3c4075802f0092 0x18a41f4857d01f2 0x4e41e6851b0c32 0x3c402480f907e6) (w 0xf9c36e413d805e 0x274075813d034e 0x3c407c81390592 0x1b040a286be827b)) (q (w 0x1864314813d0d8e 0xfa41e685090a36 0x3e41f9802f0272 0xbc3fe80f10092) (w 0x26fc4e086ce8273 0xbc2848139123a 0x193209cc6ed013a 0x4f640783010592))))) (q (q (q (q (w 0x4e41f7864f0c96 0x1424018804901e2 0x1a62024c02f013a 0x1b1409cc2f7130a) (w 0x1240178509028b 0x8c23f42b3813a 0x12409c809c8047 0x5f420f844c8573)) (q (w 0x2314325843b07de 0xbc28480310572 0x126024809d0566 0x12401785090d9d) (w 0x741a440498572 0xed200ec4ff03d6 0xace04e802f0a12 0x59c18b83f50d1d))) (q (q (w 0xacc17b8489130a 0x3e604e804901f2 0xfcc1a584411049 0x142407c86c482cf) (w 0x3ac25b40f9805e 0x141c01886490d1a 0x3e4024809d005e 0x261407381848567)) (q (w 0x3c417b8445106e 0xbc28380310caa 0x272078c2b3013a 0xc407c80f1027a) (w 0x10ec41480310c9e 0x4f604e80f901e2 0x4f407583ef115d 0xacc0f580f10876)))) (q (q (q (w 0x1b3a078c0f9013a 0x192c07c83ef02d2 0x3c435e88c50062 0xe1a09ec02f0a12) (w 0x4f40be8451124a 0x1a0c21d83ef02ce 0x3e407888c50c96 0x1424018809d0092)) (q (w 0xf2439a4049805e 0x152442786590d92 0x144428285090092 0x4aa017c031005e) (w 0x2ec3014031884e 0x2fc30040498162 0x6c02e409d8166 0x3c60368141020a))) (q (q (w 0x1ada07cc98f0a5d 0x1fc435b413d923a 0x5a612a896e82cf 0x1fea0c2c19b0a89) (w 0x56c2a542b386ee 0x3c414f415b82a6 0xae60e4860e81e3 0x2408c88c300e9)) (q (w 0xb6016805485ff 0x156013802b077d 0xaea183c07902bd 0x183a1a4c9850fea) (w 0x183a1a6c0bb0162 0x1aba1bbc1b50386 0x9ac03a43879366 0xed60d9820504c6)))))))) (q (q (q (q (q (q (q (w 0x74e28081d310cd 0x42c084808500a1 0x12ac1b3410b81d6 0x15a430f43678666) (w 0x5a60eb81688783 0xf2642583270fa1 0x1c0a1fac32d08e5 0x23fc24b80070316)) (q (w 0xa14281441b88c2 0x1fe03f815e888b 0x125c249818b03e1 0x7c625d880c82bf) (w 0x5ca018c11d0061 0x14ac25d841911b6 0x15341a341738a52 0x106e24d841a88ff))) (q (q (w 0x9e0138029054d 0xa6142875d0539 0xa82153c0bb135d 0x6a41fa44898392) (w 0x12460eb88e687eb 0x252a249c0870835 0xa4c3bb44b7850a 0x89605f822489bb)) (q (w 0xa8a277c4bb10c9 0x11b447782b98572 0x2bc0d644f18ce2 0x6b60c481dc815f) (w 0xa9e08e8427054d 0xa8a157c1bd055d 0xcf44a6450b813e 0x14be3dd860e867b)))) (q (q (q (w 0xa7a29cc7c5035e 0x82229fc2890166 0x17820d9c1b303ca 0x75c4c840418082) (w 0x2cc05f85ec8a93 0x15a60e682a28a9b 0xc6c37c884d0ca1 0x16cc198431b863e)) (q (w 0xcc62ca87c8863f 0x25422afc55f0b9d 0x9ec11e45798506 0x13c63f284f08afb) (w 0x15f22b7c56f1115 0x161c2c48775097a 0x19ec06286028afb 0x19ec35a82a30f8a))) (q (q (w 0x16260ae85628b0f 0x3a2ccc2830f2d 0x2fc15a82c30322 0x16644c282830546) (w 0x7240dc85e68323 0x70c2d541b98cfe 0x6e60dc81bd036a 0x20d44cf80990f29)) (q (w 0x65c28545b1888a 0x144e1ed85128a17 0x1f9404ec09d0539 0x171e0da86028b67) (w 0xb1a2e7c76f11f9 0x9644a245df882a 0xe9e4b683a68bcf 0x3a1abc3570e85))))) (q (q (q (q (w 0x18c3f54601818a 0x4aa313c12b0c2b 0x4b231ac1190842 0x55413f463f8ec2) (w 0x177e2ef850284ff 0x17842b1857d03f9 0x7f40c2827e83fb 0x5742f087a9049e)) (q (w 0x16943a4418582aa 0x124c1f687aa83fb 0x1142af8380849f 0x124e1e7885c84ff) (w 0x67a0aac1550b11 0x1dda0cfc5950ed6 0x157e31985fd0fda 0x145a012c025060d))) (q (q (w 0x13cc2b7430787be 0x6442cc81b889e7 0x574130830e8323 0x2fc05986028373) (w 0x56e2db815a84c3 0x15be0ac80a701f9 0xe022bec27b0555 0xdc627184e706e2)) (q (w 0x171209ec30b0279 0xbc3124589805e 0x171624f89dc8b33 0x84a015c02b0565) (w 0x14142fa4213805e 0x17d61f9881c8567 0x1e9a1dac00b0769 0x71c4c545fd805e)))) (q (q (q (w 0x84629282108c4b 0x11620b1c00302c5 0xdd403f43218642 0x3c60a480f080ff) (w 0x17d20a4c53d12bd 0x14342484375894a 0x84625f821088b3 0x16aa248c50512c5)) (q (w 0x263422f87bb0f8a 0x130c1d3445f850a 0x8c3be43a78656 0x5564ae81548047) (w 0x15ba25fc3eb069d 0x6f444e44c38b3a 0x16761f585a88a1b 0x16ae39780eb0cbd))) (q (q (w 0x171a2c2c5850c15 0x73414f45c78386 0xec020429f817e 0x17d61d687988083) (w 0x4c2305c9930d4d 0xa442814645818e 0x91445a87928c8f 0x192e14188e500e6)) (q (w 0x193627e84650be9 0xaac0ed81d91111 0xa0c42d41d98552 0x194616b86b68c9f) (w 0x18fa32ac8130d4d 0x237c16380650482 0x18cc27e85010abe 0x4ba120c11d05de)))))) (q (q (q (q (q (w 0x185431a455f8c4e 0xa1400480b51312 0x189e20a85028c2b 0x1222319c5090a2d) (w 0xfb44b04489818a 0x4de09b813a87db 0x1b1209dc1a503f5 0x20cc29546358fb2)) (q (w 0x148425684068c7f 0x179e30685e68cb3 0x1ce2330c2dd0c7d 0x20ac33846679056) (w 0x1c32335c2cd0cd3 0x2604436874906ae 0x240c39d4357928e 0x12b447b466d85ba))) (q (q (w 0xb7431f866c895b 0x19d641587548cdb 0x19b6336873d0cda 0x19e628c87651331) (w 0x1ba33ec43b1371 0xc0c2998033091e 0x23ac21d83ed060a 0xc0415a4033901e)) (q (w 0x215c127834e80df 0x20ec482863a8cff 0x192e32581f28c77 0x1b84497818d0c01) (w 0x260c18082c30ae2 0x65c42346018506 0x28c05482a1030a 0x1d0c1938781013e)))) (q (q (q (w 0x16940218749049e 0x1904336839d0e1a 0x1a4c12e86fd0e26 0x1b3c06e83d30716) (w 0x4642108614830b 0x1a9c17784890c06 0x12843a187490b7e 0x27140c2852310ae)) (q (w 0x3d414280330e5e 0x1b3c4bf874d0d26 0x1d242478636830b 0xd0433f87430c76) (w 0xe7407a88eb07da 0x552127c6930d9e 0x1ea430480ff03aa 0x55612e866d0086))) (q (q (w 0xfe01f803903b1 0x145c319802f0d55 0x110e22185368913 0xd5e44183570e5d) (w 0xe6a247c53d060d 0xe6e00480030016 0x130a279c52509e5 0xe2427c83cb01a6)) (q (w 0xfc08144c38cda 0x130c25f83c4807f 0x155c01f44bf8712 0x212c30b86230eea) (w 0x25aa01fc50907be 0x206c1a744c38ed6 0xe241e545178796 0xfb444a88ea8a47))))) (q (q (q (q (w 0x130c2b943ed8876 0x1cec05380dd0ade 0x130e4bd86c50e4a 0x13ba1f8c3f10a41) (w 0x13be14d8529032e 0x147a26dc48309b5 0x1cec0c2867b01b6 0x14960de8586830b)) (q (w 0x93e336824f0e75 0x55602181550201 0x1d0c3a4893708b1 0x1c3439d88571246) (w 0x154c2b6857702aa 0x137c2d085a30862 0x27141e980dd10fe 0x1494349824f0e5e))) (q (q (w 0x195443782cd04f2 0x1c4c33686cf030a 0x1d443a686410dfa 0x24c30080ce82ab) (w 0x24bc43783e70042 0x3d40aa85f70dc2 0xe5c11d4155873a 0x1084120892a830b)) (q (w 0x2ac1ab423b886e 0x9063a6873b0d6e 0x7f2019c5e30065 0x270438686cf0836) (w 0x1cec019872f010e 0xe7407a870d0efe 0xcc4a0873a8067 0x1adc33d82410d26)))) (q (q (q (w 0x55409e86510ea2 0x18a40cf89728067 0xca0aac0ab0ed6 0x2484019419f8cce) (w 0x90641586b083fb 0x1962127c947130d 0x3d4127851f1056 0x93e019819f073a)) (q (w 0xd5e41589210ce1 0xfb42c043d385ae 0x227402f808c87cf 0x88c110821f070a) (w 0xe6c0ca88110432 0x103420880e1058e 0x14ac1db83e70302 0xc0418182850a52))) (q (q (w 0x236415803280bf 0x111423b848d0961 0x1034207851d0a66 0x3d402f808d080e) (w 0x14ac127839d0616 0x67c31f81fd0a52 0x103447a405f8066 0x130c338408d91f6)) (q (w 0xc0402f808d1056 0xcc0cf852b0c7e 0x17e019824103fa 0xcc046c66b10dd) (w 0xb5c334418183fa 0xcc0fe818100be 0xe94231846a8067 0x17e1ce8323067e))))))) (q (q (q (q (q (q (w 0xc0c16182430a75 0x6340c785de8303 0x31405a800f0536 0x2d64cf8643050a) (w 0x4be09780810255 0x59a0c6c6b50c1d 0x2d435880b50476 0xaa413d85ca816b)) (q (w 0x59e26a832d0702 0x1dd44d0867d0e5d 0xdac183418f8c2e 0xcc33686cf031e) (w 0x1cec4e080b5005e 0x16bc12d823c816b 0xc1c30b86230eea 0x266c3e5418f8cda))) (q (q (w 0x118c070419580ca 0x25cc1b78166833f 0x185c3ba85090cf2 0x13a430c86290ed6) (w 0x59e319861f0b76 0x31603280c50251 0x541a2885f090d 0x15140ee8103007e)) (q (w 0x155c2fd83df12ba 0x21fc30c876b0c46 0x1dd415580d50552 0xfe2db85090c2e) (w 0x185c3ba887f1235 0x9e433683df0c66 0xcc05a86cf0dc6 0x13cc269811283fb)))) (q (q (q (w 0xf7c4ae81dd007e 0xaa430c876b0b4e 0x158c13c82ab01aa 0xb9c03585830a96) (w 0x6e428486170eea 0x1ad430181870e9a 0x1bf4389821d0246 0xaa411781f70c82)) (q (w 0x1b8c13c86170eea 0x92c0fe81950a12 0x188c2d7866d061e 0xcc1ef86cf0c66) (w 0x2d432a813d037a 0xe941a08522807f 0x51c3a1832706b2 0x158202fc35300be))) (q (q (w 0x16742e4874903b6 0x1904389870d06e2 0x180c143805e8227 0x59c0cf874280bf) (w 0x51e32086fd0976 0x1d241e284850ab1 0x1c34089859d07d6 0xa1c0a341138876)) (q (w 0x18643b5860300be 0x31431986210b7a 0x1dd415580d30d6a 0x9e428486330c2e) (w 0x13cc3a681130dc6 0x57418680f701f6 0x34c21d803f029e 0x21fc15482ab0e5e))))) (q (q (q (q (w 0x1dd43b585bb05ce 0x18cc30b86190c3e 0x1c4c09183df0cda 0x9e401985090dfa) (w 0x19540de86e30d9e 0xcc1b580b5027a 0x106400b83a8807f 0x40c0a7830d0116)) (q (w 0xdc2ab858f0ed6 0x63c31186190152 0xf7c1ce80f50c66 0xcc28486fd0e26) (w 0x1a4c37186cf04f2 0x21fa00bc0b5007e 0x5a01bc5190ef2 0x5e39d803306d6))) (q (q (w 0x4f400b85790ca9 0x10840454017816a 0x1a4c3a68877029e 0x19b41ce80f5002e) (w 0x1cec05a803307be 0x82200bc03306d6 0x7640e78749093e 0x1bf4389827b0552)) (q (w 0x167425f403f8c82 0xe400a870d074a 0xe628480a707be 0xaa40c4857b0e85) (w 0x9ec2a0855b007e 0x158c397843b0072 0x36406a80dd006a 0x40c125825301a6)))) (q (q (q (w 0x18a40dc830f0ade 0x1dd42d785570ed6 0x123c30b86230c32 0xf7c336874d0a7a) (w 0x56432086fd0e26 0xcc3678509014e 0xb6435381bd03ee 0x5c4df86b70cf6)) (q (w 0x1d3201cc73b0616 0xe401fc69310ee 0x56401983df0cda 0x1ada01cc0170cf6) (w 0x1a9c01c803f0af2 0x19b433d815905b2 0x5c4df803307be 0x4c2a340178616))) (q (q (w 0xc6c06c80d50312 0x17f43f385890fa6 0x3d438886b10156 0xf7c498866d073a) (w 0xfe49080168073 0x18b202fc82b002d 0x17c39b408b8ee6 0xb6412c808a816b)) (q (w 0x22e336869f0a7a 0xd94104819303e9 0x6041e5840b0696 0x11040708397030a) (w 0x34c06e80350e4a 0x188c2ab856f0206 0x1b143478633037a 0x14f4142839d0ce2)))))) (q (q (q (q (q (w 0x27c33683df10ee 0x17c05a808b133e 0x3d40198511007e 0x2d429e89290496) (w 0x22e01983df0cda 0x1acc05ac2d70ced 0x1992062c03f0116 0x166c30b87750072)) (q (w 0x6e430c876b0aae 0x188c2d7830f04a6 0x14f433683df0912 0xe416b86b08073) (w 0xcc045805f018a 0x20ac4484033807e 0xce00b803f0066 0x5c01983010c7d))) (q (q (w 0xe616b86708067 0xcc01f808d002d 0x5c39e8675002f 0xce1bc83be802f) (w 0x1c8201fc7a30ea1 0xa3c46e405f802e 0x236212892c8117 0x21f2062c2830569)) (q (w 0x46c30740d58a0e 0x78c1da40f78256 0x44e12b813a81f7 0x17cc30d89010a29) (w 0x4ee1f085188237 0x4f6141864b11c9 0xe4428182870be9 0x5662da85cc828f)))) (q (q (q (w 0x57612f82510f49 0x59e13c82e709ed 0x60628485d7110d 0x7ea0c2c0df1155) (w 0x97c0ff41898342 0x64e0fc81ac831f 0x65601785070d5d 0xbb20cfc97512ed)) (q (w 0x6b618c831102f2 0x3961cc80e5078d 0x1ac1a185830325 0x177400980790ab6) (w 0x3fc07e8137046a 0x268415688ab052e 0x1dd42ed859b0aae 0x9d401785d10bb2))) (q (q (w 0x1cd2035c0dd0156 0x82a09bc8cf0fb6 0x11fa0c9c059094a 0x35e1dd83b901ae) (w 0x19120dcc56b0499 0x18c47141db80ca 0x1cd20eec76300ea 0x1f1a0fac74b1222)) (q (w 0x7e618c831305ea 0x21ca0fec0cb0545 0x10142584209850a 0x8a105c5210a3e) (w 0x8e151829b09fe 0x87e06c815101f9 0xca110c1571329 0xae2b3802b0bd6))))) (q (q (q (q (w 0x1514019c1110121 0x2463ba84eb0a96 0x68a088c2851339 0x2fc150422384ae) (w 0xe441f483ae845f 0xc4c13682ec846b 0x164107423b8632 0x90e2c284328483)) (q (w 0x2c00480030c1d 0x14d2001c6431056 0x1e740fa400985e2 0x93624184b28017) (w 0x12ba127c483069d 0x11840fa42518906 0x966241846684a7 0x7d212dc49703e9))) (q (q (w 0x120c0f9427b8932 0xc1e24e81f483e7 0x7d2186c4a103e9 0x128c0fa431b894a) (w 0xcfe24f81f48647 0x7d21a7c49b03e9 0x11940fa41eb83d6 0xdbe26c81f486cb)) (q (w 0x7d21a5c34b03e9 0x7940fa41ed83da 0x7a60f481f483cb 0x7d20f7c1ef03e9) (w 0x20f40fa43718fb6 0xcee19d81f486f3 0x7d21c2c83103e9 0xa040fa439791f6)))) (q (q (q (w 0xe6e2a181f48503 0xd421cec94703e9 0x120c4a143518906 0xed641081f4874b) (w 0x7d21dcc81903e9 0x16a40fa405b80b6 0xdd61ba81f4877f 0x15521e5c5c503e9)) (q (w 0x120c42243e78906 0x7600e81f487d3 0x275a1f6c79103e9 0x25e40fa440f8906) (w 0x57e0af81f48823 0x7d20d9c1b303e9 0x21d40fa441b926a 0x118643c81f48883))) (q (w 0x145a232c64d03e9 0x64c0fa44678906 0x4f6241813c8327 0x3a0fac4830415) (w 0x3bc1e3400f8006 0x10c0dc80fe81df 0x6e62c78557127a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,135),(4,140203706032315),(5,16711983206),(7,10872832132),(11,5704785945),(14,1031424931995656294),(17,8560320691077555593380),(18,23575750731575332442406921),(19,170428463505415),(20,842272646993485958),(21,3813588059175365253885304809635406781345824774),(22,905319193217540233),(23,974901),(24,1139513520800637076),(25,124824727087445609443172371),(27,299617156065759462315256070169),(28,123155771826229),(31,16644743288),(32,1582208708279871308746537518120969),(34,9740205143287027277828),(35,9740205152083120300036),(36,1134996177076560021),(37,779215655408902277),(40,824256599149428880),(42,12618104422856315822087),(45,69218382631766610765037670),(46,900812294115631236),(47,138552692711449),(48,5903665253400882323589),(53,6916519578589406715916121169666054),(55,1148520721599053990),(56,102816283893919),(61,13577380161132188278793),(63,24482445096286304323436550),(67,14362935495),(69,118210252169363),(70,959369535504416908),(72,2531770939358466645066208969165477395044197816290347368452),(74,122060555853971),(78,9150400309959899422840),(87,11363649259700249575429),(90,85769423691829),(96,8449581680390569140357),(98,104465887043750),(104,7822230220408129495172),(106,108203325431499792375685158),(107,31240913380765589101129951235070679341565734862852),(109,9298280537555638394905),(112,15168364722),(113,824256599484997779),(114,972895730300821651),(119,65289927305006456155340946),(120,495233748600561796288919838868),(121,963870386419851410),(123,67707963195482777087803524),(124,102768029782642673159127108),(125,6752287546632903573640),(133,7969961814379671527572),(136,1148524020402397354),(137,10920981453922304860198),(141,127244165425920274380202025),(146,12544182333624451080221),(147,762607638190789223736091680788),(148,87971467526284),(151,990878240020267153),(155,4543794606302456571646688266756181),(156,17114341559),(157,1693419988264230937),(158,529893651848868175432467521639),(161,10805829785),(162,140202766508086),(163,68312426348514711881293958),(164,1693419987928621111),(170,4649859198306771698498750188629206769458159622),(172,2761029),(173,98832563738330700483633158),(174,2292174752077824943373306961313798),(175,70126036357782601903415398),(176,193137990638882247014594248710),(177,65289041676625739242455173),(179,3456776132010745013923110694575492904293367812),(180,2454463747024210245840383097774116),(185,626428188502357496511366340649),(192,36573732681992429199761428),(194,846786653429897556466059370515),(196,10920711208807604494374),(198,8264956586725259583620),(199,10920981420936486068232),(200,57430876338236701049978920),(201,7416352317238737576038),(202,117659824758903),(204,10920720216006859235363),(207,65289373713512167852130448),(209,10920688689159931633669),(214,869297544232116358),(215,99517144965253),(216,3300646413296486369713160960711797353442492420),(217,70124191570778093102628966),(220,4828231127836489818710328022724780836547362820),(233,7969961814379738636420),(236,421969743184182849975524084990973204103172),(237,8117526754271327133829),(238,3914965619794043018649364512088198),(239,10847144912193109418018),(242,92919941062758),(244,96218610196582),(245,100616656707686),(246,100616522457190),(247,100617059360870),(248,16979828845),(249,783718705347706983),(250,1121521662816362599),(252,869295344739156102),(254,117110136406149),(260,125906632220841),(262,8560194570494699421841),(264,126941380505638513257439277),(265,25691703047370651400871958),(271,84628054247696038992486420),(272,84628054184644544429211665),(273,10920981423135710715909),(274,99517413400709),(277,8707655931444423991429),(279,815249400096039045),(280,13208400238163494576175),(282,990910129816936596),(283,1333126515751460900),(285,869297544030847110),(286,421969742677092898114105378711087295365124),(287,12483649703),(288,8560194570494699405465),(289,1328622920084013102),(291,17114194087),(294,1117020814115668071),(295,13423403111),(296,1117020815994978407),(297,15369789542),(300,125359560605799),(301,1044959371652808806),(304,1135006622772568213),(317,1071980969417031782),(318,103366957998189880329822233),(319,24483552076567813023670276),(320,1062975419631042662),(335,1031423832416788613),(339,9334894769545644548229),(343,815246651652546713),(345,4722911477805097984036),(348,8264956591673061834898),(350,138552827388023),(351,1148524019462701190),(368,1603340847750127651),(370,7822243745500931227794),(371,11437512782895235981337),(372,193137991266184144307630505990),(374,869299743993495686),(375,102815948365981),(382,102816619552941),(383,463042169349179571497212215443),(387,128108474212454),(388,9408663734191557648528),(390,136904835670118),(397,128106594902118),(398,3763523139640452431888),(399,14499591243684718878724),(400,30529029751918534737313796),(401,136904835407974),(402,959369537115160729),(407,11953868503918762827780),(408,126033911292098154030465044),(413,4103783604549093007171521671468789131310039088),(414,68916889258322026468884680),(415,128108473950310),(418,179226167279687),(419,179227241021511),(420,7010586999660775391376),(421,118210990497894),(422,1008895387510186133),(423,136904835899494),(424,136903761911911),(427,2072604),(434,15235047526),(435,69218973125754597615673480),(437,138547123134529),(439,140203772993638),(440,7969961829224621981798),(442,7933005282983690838118),(443,1008905833676054674),(444,1031442525658071142),(445,18777596976114776542098490935151214596),(448,1513254010118275088),(450,1031441426146426982),(451,963869286773473345),(454,31058169933765299258074272600744289513469753999364),(459,136903627710566),(461,1008915724783763528),(462,16711491686),(463,13134536690778379681813),(466,140202565181543),(467,881516070835277074011989319700),(470,990910679573217413),(473,990909030103941189),(474,7933045818130055766118),(476,8191322758109136601190),(478,846786653429897556466059370521),(479,8191327264457543041126),(480,3088713),(481,1148536666665427142),(484,4464575992130372706340),(485,1031432078418583654),(489,16979075125),(490,963880281621602393),(498,117655865319536),(499,139654620700775),(500,107602810669865305176186953),(502,1071982616738316390),(504,16711868617),(506,13134536697925339521029),(510,16711852185),(519,1121515617716723815),(520,100616253915238),(525,1031433178601300070),(534,68917036760191174992896025),(537,1648378493627318318),(544,855784546461098086),(545,17114316959),(546,124258908332213),(547,1148518522240098457),(553,16980287516),(556,13208364209366676987945),(557,2150185511798804781601365795323908),(559,842272647463247916),(560,136903694819430),(562,68614657803417267515474022),(563,8597182655677521379431),(566,1008905833206161436),(567,35969528085169284814766100),(573,76473007690320084378886292),(584,36573991003988746660323369),(585,12544240881519320178708),(586,954873080286224409),(598,136903627710633),(603,102816485187737),(604,100617260679327),(606,126034243333491479996997637),(608,1603340297994346537),(611,125906229543085),(619,8449514108801221181593),(621,16040444007),(622,15168135315),(629,11437512782895236112425),(631,107603732813452689449590857),(632,123157450432540),(637,973128469445673669022462787620),(645,12147007509),(646,842272647731814548),(649,13872528070710259261513),(659,16980476117),(663,1008905833206194308),(668,123157450399897),(671,99516809420947),(676,89464680079549716725309476),(678,1144013822027309205),(679,15089787958356128956422),(680,36573732682008922880770068),(681,3481897),(683,3547417),(687,544750141135454404167666401414),(689,14462598659850004201478),(690,128452869835063674763231274),(692,125906229297285),(696,104466155282579),(699,3514649),(701,881516070392496665598707925012),(702,7971754532725210340484412470247428),(703,15168086163),(709,16020112000496532172603412),(710,104466155413667),(711,3547433),(712,136904567349449),(714,3416373),(716,1396149973036736534),(717,3547445),(725,1135007721545449496),(727,3547457),(728,1017916332270960774),(729,9150400309960637620344),(733,3481969),(734,3514697),(735,4169428086949006385193),(736,1769972932907991106),(737,12544200349122673451028),(739,1135006623242428562),(743,128452537753125304679112740),(745,1031423832416952468),(749,3383639),(751,124257364754602),(752,1582191373794258791636246970105860),(754,1116992225403764856),(755,126941933934986170800283693),(756,26307452958),(758,139648849559684),(759,963859390498111574),(760,1693419987928809537),(765,3383655),(769,138549337931908),(771,100617461989524),(773,1135006622973837356),(775,123156175143044),(776,89070240825456),(777,8560320698774203957381),(781,3449209),(782,13872528070710259277909),(786,8560320674582800539781),(787,15168061595),(788,3416421),(789,8449599694786998206597),(791,9371698170855431282807),(792,1008916277895307353),(794,1008908583326720063),(798,1008923974476701785),(799,17114833086),(803,124258908332195),(807,968378385771700377),(808,138550545227805),(809,67701543152012896275398660),(816,17114832959),(817,117659959255191),(822,63),(825,10920927381589718278152),(828,6896318882398371636432019523182612),(858,99516809453715),(872,139650191532151),(880,12282405028),(939,8449599696438547857609),(940,1008923977697927257),(941,846844682090604492249562013718),(943,7859263334438789087366),(945,869292046472691846),(948,262466865186185459019685085188),(949,3416405),(950,15369412771),(951,3481957),(954,3383607),(958,70126147164364328548991108),(961,999917878962200774),(962,2072685),(963,15168348338),(965,959366237305086086),(966,1031423831544316038),(967,3088743),(973,14295670931),(976,16980287645),(977,2072789),(982,99517413482644),(983,13872496541112740782145),(985,544986138285875220),(986,13909241395078958186516),(987,16980418733),(988,7121258459103539544200),(989,12147957907),(990,16980475997),(991,990910679572963476),(992,120960776315028),(993,12482682909),(994,12148088995),(995,869292046204256390),(999,140203706032311),(1001,1387138925356941332),(1002,1697886199932551188),(1003,8560320698775009566884),(1006,3088681),(1010,12148121763),(1012,1697887299645505556),(1013,6899884012822066233478),(1015,102816283836479),(1020,1148524020670529670),(1022,123153960345665),(1024,88521223381056),(1025,84628054184646193965113349),(1029,38690090668523135130959897),(1032,1148522920890466438),(1033,138550947881005),(1034,6899861500321755955334),(1035,16711753897),(1039,10920927384338228887560),(1041,106114684526745),(1044,140202632290487),(1045,2072801),(1046,8560320698775009304709),(1047,124259244089522),(1050,12550840484),(1052,10920936392637465042980),(1053,11437445230550093021225),(1056,968374537145335961),(1060,1693419988264329289),(1061,1693419987257696329),(1062,102761941677051505598177305),(1064,16711950489),(1065,84628054328766330044620820),(1068,16711868569),(1069,968378385771675801),(1072,881516070392496665598372380692),(1073,13134590743870720811049),(1074,13134568224771998818340),(1076,13134568225872584286281),(1077,100617462005910),(1078,16711983273),(1079,1523770),(1080,118209782268051),(1081,125906229543081),(1083,36574175403855696391118880),(1085,117110539198621),(1092,1582191373794443236556237485244420),(1093,12544339963460102823956),(1095,16711950549),(1097,7969952814327443783828),(1099,990910129817329812),(1100,11437512780696078565398),(1102,102816485245076),(1103,106115624181929),(1105,2072787),(1106,84628054247692739853574152),(1107,84628054391824420939399176),(1108,8117346601489669456017),(1109,103367511405016791560798230),(1110,62870636635070971071570060),(1112,106115422937254),(1113,121510532145350),(1116,4503227309703474857350510905843858),(1117,999917878961709203),(1118,77076142222855768844140678),(1120,1148524020402356384),(1124,1008923978503233625),(1125,1008889887535603797),(1127,1008916275814670421),(1128,7969898756287098986644),(1129,106115691372688),(1130,8191327264457341984921),(1131,13171304057792448725017),(1135,104466155454621),(1136,36574359961388218787110948),(1138,7896030720147173081237),(1142,1582191373794258791633498526580740),(1144,1135006623913361540),(1150,107598567364772951415431204),(1155,12544182333624451440660),(1157,31133566412661804620914708),(1162,136904768757973),(1163,1603343596932341796),(1164,89464679944430731848351769),(1166,138551351525429),(1167,2393542227302386202213211216969736),(1168,2072733),(1170,106114214789265),(1175,12282405012),(1177,1008905833407086636),(1180,819754096349077556),(1181,106115624075313),(1182,84628054184644544429195281),(1183,138551350435869),(1188,6287752498754880331020211216056324),(1190,990910679707459780),(1191,103367511432038939215175750),(1192,99517749108905),(1195,1044928033423794309),(1197,1031449121452834983),(1202,36574359961389319372603428),(1203,206716776947815),(1204,2072669),(1205,12544925428662680100884),(1207,36574359871287086228488228),(1209,881516070650809631075870474260),(1210,972865490711134341),(1214,1008923978503487577),(1227,1031423832416870548),(1228,881516071130456509336536031252),(1233,123156577132593),(1234,16980410540),(1235,49872654702642428931022886),(1236,1031427131153162388),(1237,7010605019008161120418),(1246,16980353052),(1252,17114521790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2382105c3df0a31 0xc03a43c7834a 0xbb600182ec80eb 0x1fe2235c0030fd5) (w 0xc40844778006 0x120e00188bc88ff 0x1d8a242c0031029 0xc15f44878006)) (q (w 0x122600187c6857f 0xa2246c0030f15 0xc3af40298006 0x125e00185b0891f) (w 0x157a232c00308c9 0xc0d644998006 0x51e0018146835b 0x77224dc0030f19))) (q (q (w 0xc11d41dd8006 0xe00181f88477 0x18420fcc26f1159 0xf42a7426f8f76) (w 0x154c2dc8231103e 0x164c2cb83450bf6 0x242c2c580dd01b2 0xbc05582130fa6)) (q (w 0x3660eb845704ea 0x8e409f808900e9 0x30c11a40898626 0x1cdc48c8704827f) (w 0x8c63d1873a8427 0xb3c1a2c7b70d3d 0x127e2028520893b 0xe842ea85cf0e6d)))) (q (q (q (w 0x127c3828327079e 0x2164392838b0356 0x1dbc3c283e88357 0x14ac20c83a90baa) (w 0xc9c1ee842d073a 0xf3e055873306a6 0x25aa06cc0d9072d 0x514055806b80d6)) (q (w 0x18e4388872512fa 0x1cf432b86ed0e2e 0x1bb21eec73b0462 0x3643994145828a) (w 0x18e438883530b22 0x1f4c2cb85530426 0x366055868f0342 0x21b425683cf0e09))) (q (q (w 0xe941cb842c8427 0x84c06c869f0f6e 0x195c1ee81450a56 0x8c439e86ed0e2e) (w 0xe7434740d98e76 0x1ccc19383a502e6 0x6aa0a2c7b70a56 0x14aa0b9c69f12d2)) (q (w 0x5cc399800b074a 0x1c94382838b028a 0x148442c83cd080a 0x1cec376873d01b2) (w 0x118206cc2310e2e 0x248401c4145880a 0xb0a01cc73b01b2 0x126423f8115090a))))) (q (q (q (q (w 0x366177834d1152 0x62208ac07700e9 0x2004018417384ae 0x1f4c04f80ad0ce2) (w 0xc618581390d8a 0x4ac45481170905 0x2b43388801084e 0xb3c14b869f013e)) (q (w 0x166c01886db04ee 0x138422c40318616 0x14c413d41179072 0x34c09b83bf09fa) (w 0xb741548599039e 0x9d446783cd005e 0x17fc08b839b1392 0x164c3ba88c90a2a))) (q (q (w 0x2b43e985970aa6 0x14641ed83d10ce2 0x1c5c018802f0c46 0x73c0eb8378822f) (w 0x1ccc3db869f02e6 0x1f4c2cb8553022e 0x1b144908671015a 0x188c28c88cf1192)) (q (w 0x1c5c01786570062 0x91c0f983b4822f 0x216c15d8501051a 0x233c08b82f701d6) (w 0xc431185191192 0x1c5c017873b0e7a 0xe439c81f70cae 0x6841a287328063)))) (q (q (q (w 0x1cec0188117834e 0x6b436d40318e6e 0x4de411867105a2 0x122439e82fb0885) (w 0x136c3e74137826e 0xc409b868e82e7 0x5cc0f540318cae 0x1cf4414814b0576)) (q (w 0xc44133848905ea 0x1c9209bc73d05ee 0x18e438889c900d6 0x6ca035c3df0156) (w 0x1c140ee831b00ae 0x2bc193819703b2 0x1dd42cd81550fa6 0x82c30b86230c32))) (q (q (w 0x127434f86710e66 0x1bec38882cf05a2 0xf7c055802f0c72 0x1b6c03b848904ea) (w 0xbec23b82f905e2 0x1b1439e806b05ba 0x1c5c39d8737026e 0x15e01c87390062)) (q (w 0x1b6c33882eb11bd 0x132434f82cf05b6 0x1ae25d81270e66 0x2be30c87bd0661) (w 0x15c34781170e75 0x2bc139806a822f 0x188c2cd8117052e 0x2ac017873b0416)))))) (q (q (q (q (q (w 0x1ce4018871707be 0x15e02b868f0072 0xbc08b87e90415 0x1ce401887170156) (w 0xc602b86c50072 0x1cdc01cc53d0a29 0x1ae490873a80af 0xc437682d70ce2)) (q (w 0x55c44440318462 0x1cf2057c10301fe 0xcd444941038272 0x1e6c30783770196) (w 0x82c1e686310e2e 0x7f208bc6570a32 0x49e3cd860f06ee 0xa74151828906ed))) (q (q (w 0x116a09bc0310d62 0xddc48b8471011e 0x18e437d8711032e 0x5564b9832d0656) (w 0x20abc6610e79 0xc431c86fb05a6 0x1c5c32b86170066 0x9a411f82268003)) (q (w 0x40ce869f0f72 0x7c019832108e2 0x1b6c14480cf0032 0xcb40aa88350536) (w 0x18e438889730656 0x11b4091809f03ee 0x49c38b88cb026e 0x1864314876b0c2e)))) (q (q (q (w 0x1b142848657022e 0xc435887c50206 0x8ac14480ce8003 0x131434f826912a2) (w 0x48c09380010976 0x1ac43e2813708da 0x9f439240018062 0x93c30b80ef0bb6)) (q (w 0x12ac08b87050816 0xa240678625067e 0x439988730a02 0x11b409185110cae) (w 0x1f140938717026e 0x1b1428480310d62 0x2fc29740018206 0x1cda00cc0310d62))) (q (q (w 0x1f1409b80190002 0x19c2000c0310d62 0x1e8c38b401f85b2 0x45e39d80ef802e) (w 0x632b80010dda 0x401885390d61 0x5c43d87168003 0x269439d41278cae)) (q (w 0x5562348137843a 0x5ce281842308c9 0x14620c4c2cb0db5 0xa0c14f419d8f6a) (w 0x69c3b6860e834f 0x1ccc38b80170cae 0x6ae01886b102aa 0x6ac00680290311))))) (q (q (q (q (w 0x5c32b80310d62 0xa1407041ab8e2e 0x1b6c451844481c3 0xc435882530596) (w 0x6b639d81550e66 0xa8404f89690f65 0x1c944648169032e 0x6ac36285090e2e)) (q (w 0xa14000868f035a 0x6ce01886b10e76 0x38601880e10d61 0x122c29e878f0a29) (w 0xf3407283410e6e 0x2cc150819702d2 0x1154231829f0c1e 0x1ac414281b301c2))) (q (q (w 0x195c0aa87330062 0x75c2848717002e 0x1b14000868f035a 0x8d2070c1890356) (w 0x1ac4061873b0846 0x11ea0b4c7590062 0x49c00f41ab8846 0xc4358818901ea)) (q (w 0x183c1ca81aa803f 0x30c14f82a10376 0x624142801f0cae 0x1cec01886b101c2) (w 0x5ca00fc1550e66 0x5244b386c50506 0x146c1e6863d0722 0x5c38b87370ffa)))) (q (q (q (w 0xc4358873b0cae 0x1cdc0a486c481c3 0xc435880c3125e 0x2fc007412781c2) (w 0x3ac072892f0822 0x1c941e6834b0d8a 0x1ebc28d89670a12 0x1c5c39b87fd00ae)) (q (w 0xc435880e1024e 0x3863f2801880af 0x49e01886b1125e 0x195c01880e10d61) (w 0x7c34f8717002e 0xb8c152802a81c3 0x1c40c1887700ee 0xc2c31c8711029e))) (q (q (w 0xc3a038c1d50a12 0x22ac3f7834702b6 0x1c408380d30cc6 0xd4c31c87110e4a) (w 0x14243fe86170bb6 0x7ec0ea8549050a 0xd432b81270d8a 0x38444e81970402)) (q (w 0x5c39b89a30b5e 0x1ac400f869f0e2e 0x15c311858f0062 0x1c633880010d1e) (w 0x362072c34b01c9 0x3944648071084e 0x65c0e485490c1e 0x43478285113a))))))) (q (q (q (q (q (q (w 0x1b1439e87370b1e 0x1c5c00b8657024e 0x15c31180e10f5a 0x1ac439d801f0d3e) (w 0x65c0c640718062 0x940838201009e 0x19c40a7813501a6 0x13ac166830f0556)) (q (w 0x1c436d863504f2 0x1dd438880e10f5a 0x188c2c785af0c2e 0x1ac44d187fd00ae) (w 0x1424000868f0062 0x5c32b81270d8a 0x13e00f869f0e2e 0x4d403f81f109d1))) (q (q (w 0xb3418782ab0ce2 0x1b6c31a827909d6 0x16bc30b87750c72 0x15c30f85bb0c46) (w 0x1cec39b89a30ffa 0x1b1428480010d1e 0x1c5c00b8657024e 0x1ac2038c01f0d3e)) (q (w 0xc3a06cc031096e 0x1dac31185af024a 0x47c08a41258c32 0x15240ea82a50056) (w 0x2cc44e819703f6 0x1fbc17186390e22 0x1ac414281270d8a 0x724117402b8062)))) (q (q (q (w 0x4542c6860e822b 0xb7416182150056 0xa1406c8671024a 0xfcc392838b00e2) (w 0x1b14284804f079a 0x1cdc3fe89a3024e 0x1a3c38b80170cae 0x1ac400f869f0002)) (q (w 0x185c2ed83530062 0x8c402b86230b1e 0x10bc0ed80f68057 0x13fc13d404f8d3e) (w 0x65c26883410542 0x1fc10084e706b6 0xaac0e78135004a 0x16ec27582a91076))) (q (q (w 0x187c3ba858f0b7a 0x144c30b86230c42 0x1eb40278717119e 0xc3c338814f017a) (w 0x1c4413c82df059a 0x1a3c01587050c72 0x268c3fe873701ea 0x1a7c09386c50a12)) (q (w 0x1cec01886b1003e 0xe7c07c40258002 0xc9c470857b0976 0x26a444e8733032e) (w 0x1a7c39d80310d62 0xac4678705003e 0x18643b5862901c2 0xac38287170a26))))) (q (q (q (q (w 0x49c36285090ffa 0x7c34f80250db6 0xb8c0a9830e809f 0x8040fd86710082) (w 0x23c311858f01b2 0x1eb40cb860f0292 0x45402780c3064a 0x1c4401286db050a)) (q (w 0x1a3c01587050df6 0x1b144d187fd0e6e 0x1ac400f869f024e 0x1c5a012c0010062) (w 0x186c289851b02d2 0x14243fe80250b5a 0x7c34f81270d8a 0x195a00fc02b0e0a))) (q (q (w 0x1cea00fc01f022e 0x6415c40258a56 0x183c00c85688057 0xc435887bb0eda) (w 0x10610e89a48033 0xaa027c019026d 0x13c015c69f0fca 0x13e01886b10f76)) (q (w 0x155c49e81570479 0x82c30b86230eea 0xa6c36282730a12 0x29c00881c905ca) (w 0x1f94278860f0246 0xc435886fb0e22 0x8c438b88cb0e76 0x4347804f0cae)))) (q (q (q (w 0x1cec31f873c80af 0x1c61d1894905ba 0x25ba02bc0570d3d 0x87c48b85e102ba) (w 0x18642ab8629127a 0xcb4284820b0c46 0x1fe05385510656 0xbcc0f9840d0771)) (q (w 0x1b14076808b10e2 0xc9c1cc870500fe 0x29c3d985510e4a 0x65c499806b0ce2) (w 0x1bb431c86fb0e22 0x106401886b1003e 0x8c438b88cb004a 0x4347804f0cae))) (q (q (w 0x36602b808f001a 0xdec3b482330ac9 0x66c1c6823d0ca6 0x1c4403f84bd074e) (w 0x1dd430f86390df6 0x87c49e86290c2e 0x13e444586230aae 0x18643b583a309ea)) (q (w 0x1cca03fc5090416 0x19c404f807f0f6e 0x1b8435a82a10d8a 0x15c047828901b2) (w 0x1cec01886b10d3e 0x1c5c46580250832 0x1a3c02786570462 0xb744d540578002)))))) (q (q (q (q (q (w 0x194c4a486db045a 0x6640d183a30122 0x163c3b5893d043e 0x188c30c87750aae) (w 0x1c44284820b0c2e 0x29c10e86390df6 0x1fc08186c480ff 0x106400f86ed0ce2)) (q (w 0x8c438b88cb004a 0x15c12b804f0cae 0x23c00680010d1e 0x109c01886b10512) (w 0x1c200fc0250e76 0x163c3b5893d0346 0x188c30c87750aae 0x1b14284820b0c2e))) (q (q (w 0x1ac33882e5014e 0x232c02b8257003e 0x9420c804f0cae 0x1a3c01886b10e22) (w 0x1cdc11887170002 0x7e46b88648003 0x183c23c81c90999 0xa8c14382890a52)) (q (w 0xc4358873b053a 0x2c206846680af 0x1dbc27740718a3e 0x1ccc19383a90baa) (w 0x33c049809900e2 0x9420c80210532 0x19c438b80a7079a 0x101c28f805700d6)))) (q (q (q (w 0x1ce439d80310d62 0x195c11887050002 0x13ac17080ae8043 0x17543ba85570ede) (w 0xea423785d10bb2 0x1c602180a7064e 0x2c1a888b908cd 0x4420680710e66)) (q (w 0x1b1429480cf0976 0x1b84280828910de 0x15c010829b106a 0x19c437d87110d1e) (w 0xf34012841900d6 0x101c28f87050e2e 0xc435886570462 0x4600087390e76))) (q (q (w 0x17543b7878510d1 0xc8c39983270752 0x1c1428f80110952 0x106400087390e76) (w 0x1c5c05383cd004a 0x1ac33886570462 0x428f87388023 0xcc11081668043)) (q (w 0x24ba02bc77501ba 0x21bc02b86c5027a 0x1a7c3f28259092e 0x115c39b83f510c6) (w 0x1dbc010830d081e 0x17442ec85d50aae 0x1bec38887330b86 0x1c5c05383cd0832))))) (q (q (q (q (w 0x1a3c1f887250ce2 0x195c1188011102e 0x439c802500d6 0x147a010c0310d62) (w 0x1ce40088021094e 0x439c85210002 0x6429c81f48023 0x1ce401886b10022)) (q (w 0x69447e40218002 0xe842ea876f0056 0xf3438b83270716 0x14841fe87370e0a) (w 0x1ccc3928021028a 0x1eec00c88590d1e 0x9420c80110a72 0x439c80310d62))) (q (q (w 0x13c07786568003 0x600086ed0e76 0x3a008c0e7033d 0x12ac309401988c6) (w 0xcbc0ac83808043 0xa3c071402586da 0x4bc235812a8057 0x9ac13180748063)) (q (w 0x15e1a0825a809f 0x1ae1b0835f0761 0x2038c8510001 0x20ac000407f8806) (w 0x2464478000811f 0x204cc3ff0001 0xf0428c40d9922a 0x3861f0804306b6)))) (q (q (q (w 0x2071c34b04b5 0x97427340ed883e 0x3de1fb800081df 0x207cc1770001) (w 0x10a4000410387f2 0x47e1fd8000822f 0x2093c1750001 0x10ac000412f82e2)) (q (w 0x4de21d8000826b 0x209ec4370001 0x10fc00041458872 0x55621e800082a7) (w 0x20abc3830001 0xfac00041598802 0x5761f7800082b7 0x20b4c3e30001))) (q (q (w 0x1074000417182fa 0x5d6210800082e7 0x20bbc4350001 0x594000416b82d6) (w 0x5f60bf800082cb 0x20bdc17b0001 0x1134000417f8892 0x62622780008307)) (q (w 0x20c6c44b0001 0x5e40fc400188a2 0x3961f980e482f3 0x66629e825d1015) (w 0x1c4a0cdc24909b5 0xe4419e419f811e 0x6ae0e2853e8347 0x6b60ab817d0001)))))))) (q (q (q (q (q (q (q (w 0x1eba0d9c16b00e9 0x14f41e8838b024a 0x7ac4388086824b 0x1f5410541bb8836) (w 0x67c47640ab8156 0x75e0cf856283ab 0x13ea0ecc19f0b81 0x67c11e41db833e)) (q (w 0x5860cf816083bb 0x17820f8c19f05d1 0x67c3b441f5833e 0x59e0cf816683f3) (w 0x2ba0dcc19f0371 0x11940a340af833e 0x14441f38518828f 0xe4c0b98756833f))) (q (q (w 0x25d4059862e83fb 0xa0c42080eb0216 0x1ae4398815d0da2 0x42085c02f0a0e) (w 0x3ac028401180da 0x1ae4398817b0506 0x42e01785070216 0xbb2018c11d0061)) (q (w 0x47611d831102fa 0x84e0b5817d00e9 0x22ca10fc08f0e41 0x5f423b422b8696) (w 0x121c23b8310845b 0x920b5c16b02fa 0x13a403d801506aa 0x69412b820108ea)))) (q (q (q (w 0x18342c78629098a 0x145408d86230c32 0x8be1418446804b 0x43a093c12700e9) (w 0x23c3aa423182e2 0x8d625587d68467 0x226201ec03d031d 0x5440fa418f805e)) (q (w 0x2bc0ea80a10202 0x10cc27240a183a2 0x7560f588b0815f 0x8211ec25308f9) (w 0x37c1dd4021838e 0x56446840df871e 0xd940f280e2838f 0x9662128030848f))) (q (q (w 0xc0c182816d05fd 0x2c6058857108fe 0x1d3c05882a70c21 0x1e8438e80170cb6) (w 0x1b7c05a86a305de 0x962058c74d0592 0x5ec03a40b58526 0x2c616a80b082db)) (q (w 0x1d212cc395001d 0x7f2131c17b0286 0x5a41e141fd81ee 0x9ae10e84cc84cf) (w 0x43213ec1770789 0xa147c05902b2 0xa34184400382e2 0x13602680530bde))))) (q (q (q (q (w 0x17ba14bc17b0219 0xc2425c804b01f6 0xae398802b009a 0xac36c82cb0d39) (w 0x1bac14681e300de 0x1a72015c7310006 0xb2c357866f055e 0xe1a025c2c9059a)) (q (w 0xc040fb819111be 0x1bac02586d90516 0x1aba026c7310006 0x1b6402682d50052) (w 0xc375802b0096 0x5040f3816c8053 0x5ec1a4402b82c6 0x74c1e2897502aa))) (q (q (w 0x3ac42d850102ba 0xac4ba404b8052 0xa40ae804b01d6 0x13602982968057) (w 0xa3c0a6824f11a9 0x7ac026805100ea 0xac0e9884103ce 0x12c01480eb02ba)) (q (w 0x241c0ec85e88053 0x12e03680508057 0x414084815900b9 0xa0c00280b30096) (w 0x1df2002c0e700da 0x6741938745049a 0x18bc39181ed0316 0x27c05f83ab0a9a)))) (q (q (q (w 0x1c3c00880f1079a 0x12e41c484fd0a22 0xa0c15b806d00a2 0x1d3a025c22f01ce) (w 0x188c2c781ff04ba 0xd8c000404d833e 0x1341e8873111aa 0x30c01a81ed0e46)) (q (w 0x25d4084810d001e 0x53434a804b02b2 0x12e402882b7039e 0x8bc073806d0506) (w 0xf44026404b800a 0xf140868731006a 0x1174015404d82b2 0x3541a1838b129e))) (q (q (w 0x27c2ed85fb0ed6 0x41430b86190e62 0x1741ed884b02ba 0x1c026870f0022) (w 0x4cc036807303e6 0x50434a86ff01ce 0x460e7810b029a 0x1534082801b0545)) (q (w 0x39c00884110bda 0x8bc0a0804b000a 0xa0c15b80e710d6 0x564084400581ce) (w 0x30c15b814101e2 0x39c14180050e46 0x1c43a94005845e 0xa5a002c22f000a)))))) (q (q (q (q (q (w 0xac41228075005a 0x234c244820c8023 0x5a40a3401b85ea 0xb60be83168057) (w 0xb601681b3062d 0x1a9a025c4ab041d 0x564008404d811e 0x1460b983ae8023)) (q (w 0x118c11a4053891e 0x1b618d824680bb 0x6a037c13d0a6d 0xc4200dc1eb0636) (w 0x5cc0c140738112 0x35624d82a08113 0x282073c4630c8d 0x13ac1568161014a))) (q (q (w 0x185c3ba827905ce 0x188c2ab810101fe 0x12e02c804a8143 0x3c61c88169075d) (w 0x9f207dc1590461 0x172082c39102d2 0xbc424405d836e 0x42e0b281268213)) (q (w 0xc4c18c82fb0911 0x49c116863e824f 0x4ce04786b6824f 0x16e0dd81eb00b5) (w 0x4dc3c1835f02fd 0x110209bc117129a 0x1174108401d803a 0x25e04b80cc8283)))) (q (q (q (w 0x902066c21d099d 0x1320a3c4ab0382 0x46c2f3414d8fca 0xc1c309411b8a7a) (w 0x72c0264155839a 0x6e00d801c82c3 0x197a00ec287132d 0x1f940074163811e)) (q (w 0x1d320b2c7bb044a 0x23c37a416d811e 0x434049810e82f7 0x43e16786b6821b) (w 0x1320bfc7bb0c05 0x164128418b844e 0x1320c8c205040e 0x1f14137419f842a))) (q (q (w 0x1acc05886f08367 0x196c0d781b28377 0x1acc3d1871d002e 0x2c6378874d0162) (w 0x1d3c05881270e99 0x30c08f80528163 0x28e05188a480a7 0x132093c26d0099)) (q (w 0x72402641af837a 0x6f60df804c8367 0x8620dfc2290099 0x87413841c1843a) (w 0x72e134804c8393 0x1320e9c2170099 0x874033406580ca 0x766132804c80cf))))) (q (q (q (q (w 0x132031c0630099 0x1eb402641e38f72 0x7ce17e804c83cf 0x132102c4870099) (w 0xafc0264207898e 0x83e2c6804c841b 0x132108c5d30099 0x16cc026421585de)) (q (w 0x86611d804c842f 0x13210ec3cb0099 0x13c0264227913e 0x896112804c809f) (w 0x13208ac1150099 0x1434026411d823a 0x5ae0b5804c8453 0x1320a3c1470099))) (q (q (w 0x5ac106404d82ca 0x5c37a41658466 0x1fc0b5c08f0cbe 0x5940488521043e) (w 0xa840d9825880ff 0x2a4430416583ce 0x142401b40a9865a 0x17e02f865e806f)) (q (w 0x2e614480b90421 0x21020d9c24904c5 0xa4002864f0022 0x23c33d40058506) (w 0x54e0a982048023 0x39603680e5001d 0x1dac432850b1331 0x54c460420d8c52)))) (q (q (q (w 0x67c17882130a6e 0x74c2ef41118222 0x51e0e5814682a7 0x93a116c0cd0479) (w 0x4de1338169026e 0x1304170824303bd 0x163c3148113046e 0x13140d286230c32)) (q (w 0x3e607c80108227 0x77e14e814d0919 0xdd209ac1350021 0x42072c0e5066e) (w 0x23c349422f825e 0x32606480108463 0x24e2088c1110465 0x6f40c5402f805e))) (q (q (w 0x4bc09441bd809e 0x182094c0650176 0x8ca030c47f0582 0x8cc030806f80de) (w 0x8ca030c0bb025e 0x5740c6412f827a 0x63629b8232827b 0xa4c1488061001d)) (q (w 0x8d6282896480c3 0x8de34380170d15 0x20ba11dc05f0de9 0xe4407883ad012e) (w 0x4dc119402b8056 0x45c07a84630056 0x3c049827c8057 0xe441d680f10056))))))) (q (q (q (q (q (q (w 0xf3408b81a31242 0x1c3424a80f507aa 0x72c11f818a8057 0x5d4008409783c6) (w 0x2763b6809c822f 0x8ca098c1310021 0x8942f241378602 0x47c0284175842e)) (q (w 0x592028c0c30726 0x8ca0b2c3af0f7e 0x4a400840098012 0x4e609c82328253) (w 0xa0c0628073056d 0x31c05b860280e7 0x3160cc870c816f 0x2d430180650119))) (q (q (w 0xb5410a805f016e 0xb5c008830b123a 0xc416b8116811b 0x18416a82150092) (w 0x247416b8011011a 0x87a018c3d30616 0x42024c01702e6 0xedc04340618216)) (q (w 0xaa046c0290836 0x1fc0ba402b87c2 0x2de28780de816b 0x552025c1c50095) (w 0xf8442940c784a6 0x35628080d481bf 0x1872002c3b70009 0x14241e3410b8a0e)))) (q (q (q (w 0x3be29e80ee82ab 0xda02dc08d00b5 0x9c2be403787b2 0x2361ed8678804f) (w 0x8ca02ac05501ad 0xbc411940d785ee 0x62e1b7823282eb 0x8ca0d1c2f90465)) (q (w 0xc1411941e385f6 0x85e1818232842b 0x8ca11ec5350465 0x46400842338a66) (w 0x2f605e80108233 0x420b7c16f0021 0x19400840bb8176 0x18e031801080cb))) (q (q (w 0x42095c12b0021 0x48c0904011825a 0x19e09180668243 0x632067c123019d) (w 0xb12091c2330336 0x229a096c503082a 0x5cc3e0419b87ae 0x48e0978122847f)) (q (w 0xc62008c0630021 0x35c0c6424182de 0x78c0d180748487 0x1d0c0aa870c8347) (w 0x8ca0aac7510d26 0x1f14246424582ee 0x83e107848c848f 0x926064813502c9))))) (q (q (q (q (w 0x9360648135112d 0x6d614381b50541 0x1b3a107c20f0451 0x9dc13a86e303aa) (w 0x8a608c82c483ab 0x6ae0d580c70c05 0x64c4ab81b70c05 0x180c16d80ba8327)) (q (w 0x3ec086819303ca 0x1640ac814702e2 0x2ee01886f480b3 0xc7a02cc6b700b2) (w 0x15741c5884d120e 0x1e43eb80470e42 0x1f4c07e81970026 0x9d43868743123e))) (q (q (w 0x15dc2cf876b0b2a 0xf6406e818f0b46 0x80c1b340138a12 0x840074047870a) (w 0x82437140218732 0xab40c782790d6e 0x1e610586170eea 0x11c1b8872101a6)) (q (w 0x841a58509039e 0x39432f825303ca 0x1d0c0ad81eb0d9e 0x197c28480788043) (w 0x1e407b872080f3 0x1b3c0e7865f01ba 0x162072c15903d6 0x3ee0f284ab0356)))) (q (q (q (w 0x1adc035809f0025 0x714101836904b2 0xe14199882d008e 0x197c06e80790e42) (w 0x8439780e501f6 0x73c0f281eb0d9e 0x94c349870d0956 0xa4c11440138e86)) (q (w 0xb7416d82cf0dc6 0x6c0ea86cf006e 0x180c35b80310dea 0x174416821d038a) (w 0x94c25583850666 0x176c02b88aa8043 0x1b3c06e85190c2e 0x84390823b0036))) (q (q (w 0x1cbc283865f07b2 0x1a4c38684ab01c6 0x135c02c401b84a6 0x1d0c25580130036) (w 0x11f2009c6930e1a 0x135c11c895b019a 0x51c255804b038a 0x67c161401b8006)) (q (w 0x11e16786e28043 0x10c09d87dd0ce5 0x15e01881328097 0x14ac02b82851025) (w 0xdc0b4872e80b3 0x1b8c367875105be 0x9cc295805900fe 0x14041d68283050a)))))) (q (q (q (q (q (w 0x5c10f8289001e 0x1260248057050e 0x122202cc1770319 0xa24478405d828a) (w 0x1e605e82a280d7 0x3962e380e385b2 0xa436740fb8166 0x232014c5070a12)) (q (w 0x22cc0c1408d898a 0x1df419f8177049e 0x1dac04687430032 0x2fc04f85190c32) (w 0x1bd40b880b30b8e 0xf6c0ae802901f6 0x23606187210e1a 0x1d40ab806702f1))) (q (q (w 0x6c244819103c2 0x1444147806d01d2 0x2f43a6808d02e2 0x2cc2e380bf0c06) (w 0x60a00dc0fb0dea 0x56414780f30296 0x7e2033c1710006 0xcfc0a08343030a)) (q (w 0x82400c86e30efa 0x1c3424983290e86 0x186c2ed876b00ce 0x10641b986170c32) (w 0xe2c3d98519033a 0x190400d872f07a2 0x30c390809f0dfa 0x171c05f8603030e)))) (q (q (q (w 0x1bd400186cf0166 0xe3a6802901f6 0x249200cc2170041 0x764109401b82fa) (w 0x68a010c3110626 0x35c0394067824e 0x97c0e881b080db 0xa1400c403d807a)) (q (w 0x1ce0c5823c8033 0x60a03ac08f0e85 0x2fe0ac808d825e 0x6f2061c1a30319) (w 0x84a003c0070436 0x9ac29640e98316 0x19c18940f3937a 0x3ee0b780678632))) (q (q (w 0x862075c0eb0209 0x1bca004c00901d2 0x3ac01740e98062 0xd5c3a840eb832a) (w 0xc40bd40fd80e2 0xdf40bb813c821b 0x96c19d8419010e 0xe7c0e784550742)) (q (w 0xf242a881fb08e6 0xa82043c3db064e 0x45c098806500d6 0x16ec0438127832e) (w 0x163c3b586290b7a 0x188c30c86210c3e 0x12d438683db0be2 0x14f403a8511045e))))) (q (q (q (q (w 0x41a043c0bd04ba 0x42c01a86cf0b56 0x163c30c82010292 0x14f407a85f90c52) (w 0x1ec13f413b84ba 0x163c2dd820109d2 0x13b401c86230c3e 0x11d4238832b065a)) (q (w 0x1cba03dc25d0a7a 0x52408586cf000a 0x182c15040058a7a 0x41c032809b00d6) (w 0x45c01a81310256 0x2f412e822f0402 0x134407740358b1e 0x5dc000824506fa))) (q (q (w 0x188c09380348003 0x2f40438159000a 0x5b41ab822f0d6e 0x1608680fd02f6) (w 0x47c12484530d6d 0xd4002821e806b 0xd5c3494005821a 0x17c2002c005006b)) (q (w 0x1c340aa83db0226 0x1d408d84c50a22 0x56409d807a80cb 0x69407a806506a6) (w 0xaf2032c075098a 0x87c0128135027e 0x1adc15980bd00ca 0x1d341b582d5098a)))) (q (q (q (w 0x69407e822f0dea 0x8ca032c075000a 0x19203dc4d1025e 0x1601a800501e6) (w 0xd61ab807f0ea1 0x141c11a82e100a9 0x1961ab86f480ab 0xa8c07b81970189)) (q (w 0x1d3435b80c902ca 0xc40b1821f026a 0x1940b5821f08a6 0x1d4201ac005006a) (w 0xd5c02f807f8122 0x1ab202fc00502f6 0x21e01881bb0332 0x6940cc83e50095))) (q (q (w 0x1e8c386409b84aa 0x21c06480f10136 0x5c10f8135034a 0x1cbc2838024810f) (w 0x9343d1836b0e9a 0x5c10f808700ae 0x1d401a805f02c6 0xa72012c065000a)) (q (w 0x1a0411b80c90092 0x1a1c00286490062 0x6cc0c64005804a 0x960bb82450306) (w 0x114034807d015d 0x540ed855d0c0a 0x16ec10084c108ea 0x186430f858f0c52))))))))) (q (q (q (q (q (q (q (w 0x146447084910c46 0x13140d2850707a2 0x960768024802b 0x4ca01ac66d0249) (w 0x1160bd800505ae 0x1c43a880410169 0xd43974041808a 0x52201ac25d011e)) (q (w 0x4367860d0c36 0x640c68263026e 0x940ae81770dc6 0xd40ae82d9059a) (w 0x5ec002804102da 0x58a000c045043e 0x87c0008019802e 0x1ec271400182f6))) (q (q (w 0x16ec32885270976 0x97429e80390c3e 0x400280eb0376 0x4028804102f6) (w 0xc43d186b6804b 0x12416c81de806b 0x4012803502c6 0x6118817b000a)) (q (w 0x6bc03c400580a6 0x9401886b6804b 0xb3422f86e2804b 0x58c01282d70d6e) (w 0x40bd821f002e 0x6600c821e804b 0x1ada01ac0710ea1 0x1314106403985aa)))) (q (q (q (w 0x2c41e885190c32 0xb6411740418e5e 0xc020870d038e 0x401a80290072) (w 0xe2001c07502f6 0x5dc0ae88bb01ca 0x87c0bd80010006 0x23c0bd8019004a)) (q (w 0x66064829c8007 0xc3d1807f0005 0xa608686b6804b 0x197c01480050005) (w 0xd6123892e800b 0x854265804f037d 0x1b8c246820f03a6 0x640d782cd053a))) (q (q (w 0x1adc02480030002 0x660bd80050062 0x70c23a82590765 0x18a40da82a1032e) (w 0x32426281490c32 0x403a81350162 0xc435b80250092 0x64001817b000a)) (q (w 0x160bd801905b2 0x1435b80350d9d 0xc0bd80010062 0x3ec000c0030f46) (w 0x1607c80668007 0x7c38640198002 0x131412b809902c6 0x1c43a681a50a42))))) (q (q (q (q (w 0x1d43a8821f0462 0x40c04640198032 0x400c80f9026a 0x4e436740198ea2) (w 0x147c06d8162803f 0x1d4400c821f00e2 0x8200cc7510122 0x4bc044402182ea)) (q (w 0x1f0a01ac11f004b 0x58c02686b702ea 0xf4402c872e8073 0x1c82020c0ad0302) (w 0xc01c8041006a 0x58c0b8804d0d6e 0x6400080750d26 0xe60b880be8007))) (q (q (w 0x56401c822b0e5d 0x14443908155002a 0x131412b81630dfa 0x1a4c03a80030b7e) (w 0x5c401a80010032 0xe3a681630002 0x7a00ac0f90629 0xaa001c0010006)) (q (w 0xb200fc3cd035a 0x200c0b3403583e6 0x474110814f0dc6 0x2dc16e8015062a) (w 0x1dd42ed85570eb6 0x37428c86170c46 0x5dc102872f07b2 0x1a4c37e8431028a)))) (q (q (q (w 0x1c82020c6cf0a12 0x6a405480d3020a 0x1dac31481dd0556 0x185c30c872f0eea) (w 0x7c13c8519006e 0x5d40d186e300ee 0x63428486fd05ba 0x43678041003f)) (q (w 0xc00c869300ea 0x5401a87c2806f 0x1adc06b8145040a 0x90c000803700da) (w 0x15201ac001006e 0x88c025847109ea 0x176c0d28257098a 0x18a4311858f0c2e))) (q (q (w 0x141c1ec85190c32 0x10c40bb872f0e9a 0x6434980750dfa 0x1b3a01ac0350006) (w 0xd41218693003e 0x403a80190006 0x25409084168007 0x660b98393047e)) (q (w 0xa00fc4130021 0x1bc00081a30036 0x3440984001811e 0x17400a40038022) (w 0x9c0eb401b831a 0x72c120402783e2 0x2040428096806b 0x89c18c81750346)))))) (q (q (q (q (q (w 0x5fa01bc1af0396 0xd62022c225029a 0x11a4000403b8076 0x12e0fe80008093) (w 0x9a00dc1750035 0x28408080a502a2 0x1dd406e819b0442 0x10c31185570c2e)) (q (w 0x1360b9862a804f 0x13e19c80cd0901 0x79c108804d0c05 0x140a026c0010172) (w 0x32c028c39300d6 0x435b8253009a 0x14e1168000809b 0x15600082530f0d))) (q (q (w 0x94c02a804f00d5 0x734028404f8002 0x1adc129804d009e 0x714000404d8002) (w 0x1460e68000809f 0x202ac76d0001 0xd3c00040578182 0x1761bc800080b3)) (q (w 0x202fc3070001 0x8c00040658502 0x19e12980008047 0x2034c3ed0001) (w 0x69c000406d867e 0x1c606a800080df 0x203ac0e70001 0x2c0004079818e)))) (q (q (q (w 0x16e02d80008017 0x203dc2070001 0x844000407d82c2 0x7600e800080ff) (w 0x4a000c09d0001 0x12401e40138092 0x1260d08918807b 0x1416880210dc5)) (q (w 0x1b8a010c0310dea 0x1a4c16782db0036 0x1464311858f0092 0x1c3401580210e9a) (w 0x142401886f50096 0x1e8c32f86cf009a 0xc437a8139007e 0x4e40744021809a))) (q (q (w 0x863d180208057 0x86010805901b1 0x137403a8057001d 0x7a403440318726) (w 0x50c00c822e807f 0x47c012812f0062 0x19200cc02100ce 0x19c02f834b02be)) (q (w 0x960c5803e8043 0x180a018c05f00a5 0x70201fc2a300a2 0x46409682c7042e) (w 0x4b200ec01d00e2 0x334010404982ea 0x140c05e801c8043 0x45c001401d80ce))))) (q (q (q (q (w 0x78c0d18063000e 0x9403080190626 0x11c35b40038036 0xe00d8003000f) (w 0x6c00180070069 0xca401d40038052 0x8140d18014800f 0x60c07c8145003e)) (q (w 0x45c01c401b81f2 0x9d40d080ab0cbe 0x6439086cf0d26 0x4c404181c8803f) (w 0x5408b809f00e6 0x166c37187d302ea 0x4240d08623021e 0x1c84367870d0d26))) (q (q (w 0xbc07c8005003e 0x2ec35b80030032 0x2437140038d6e 0x1adc16d893f05a2) (w 0x14c01b40038006 0x3a002c06d009e 0x2603380790afe 0x4bc08b80110185)) (q (w 0x19c00482870c4e 0x33c0f3401181f2 0x6403c8009001a 0x36142801c8013) (w 0x4540598153001d 0x3e03e8285113a 0x1b400983530045 0x4e03e801903ee)))) (q (q (q (w 0xd7418e83290079 0x10c07083b70146 0x6c386837d0812 0x3e408b80110312) (w 0xf7c37e8641052a 0x188c2c785570082 0x13ac17386210b7a 0x58c10586170eea)) (q (w 0x64390816d008a 0x1a4c28481110dc6 0x4636780030026 0x7d416e893b03fd) (w 0x53c18e800703ba 0x1c3406f8043004e 0x240538033127a 0x16f417384eb0022))) (q (q (w 0x18843ba85570b1e 0x82c13c86170c46 0x4440b186e307be 0x1904390830b008a) (w 0x1a4c28480190dfa 0x1e36780030026 0x2f403f812900d5 0xb3400786e28013)) (q (w 0x1c37a823b0012 0x1e00c800300ce 0x1437a80e30475 0xef2002c019009e) (w 0x840af872f0682 0xf7c033805f0062 0x142410586170bb6 0x2600c87210d9e))))))) (q (q (q (q (w 0x3e03382850091 0xd040e4818b04f5 0xdfc0d180e1062a 0x1b8c17381f500ee) (w 0x28c0ff81cf001e 0x3e4004870d0086 0xf7c12b86fd00ce 0x88c2ab86170eea)) (q (w 0x142410586230b1e 0x1434986cf0e42 0x1c32007c01902da 0x3c05381b90012) (w 0x82c311858f0446 0x142439086fd07be 0x14349801902da 0x98401f40058d9e))) (q (q (w 0x1432f87bb00aa 0x1b8c16c800c800b 0x1437a823b0596 0x23c00c8003000e) (w 0x4e4001c08f0ea2 0x1e00c823b000b 0x2392004c0050051 0x7ac02d892f00ba)) (q (w 0x2f4497400d8506 0x1e0018009000e 0x1cbc3038507134d 0x5b4045809304ae) (w 0xadc03d80790c06 0x35c15a81ed039e 0x92c016400f8506 0x3fc2ba855303fe)))) (q (q (w 0x34c007870d0086 0xad415b81cf03de 0x1a4c06b83df014e 0x34390823b0cbe) (w 0xc00482830032 0x1543014007800e 0x24003806f0f76 0xa003c08f0006)) (q (w 0x2600381330056 0x1bcc00b80010cb9 0x64003871f000a 0x2c00180090506) (w 0x246 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h52 h58 h62 h63 h92 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z996 u28 28) u52 52),Z2267,Z3805⟩,⟨(R u71 Z362 71),(R u57 Z1254 57),(R Z2592 u122 122),Z3981⟩,⟨(R Z571 u28 28),Z1592,(R u121 Z2944 121),Z4105⟩,⟨Z807,(R Z2033 u48 48),Z3495,Z807⟩⟩,⟨⟨(R u65 Z69 65),Z1109,(R u109 Z2359 109),Z3863⟩,⟨Z441,(R (R Z1339 u94 94) u122 122),Z2681,Z4012⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4138 u62 62)⟩,⟨Z875,(R Z2138 u58 58),Z3577,Z875⟩⟩,⟨⟨Z160,(R u71 Z1169 71),(R u109 Z2420 109),(R Z3935 u62 62)⟩,⟨Z481,Z1485,Z2760,Z4041⟩,⟨(R u71 Z739 71),Z1765,Z3319,Z4155⟩,⟨Z903,Z2203,Z3663,Z903⟩⟩,⟨⟨Z284,Z1202,(R u121 Z2516 121),(R Z3959 u63 63)⟩,⟨Z519,Z1556,Z2868,Z4062⟩,⟨(R Z782 u48 48),Z1849,Z3382,(R Z782 u48 48)⟩,⟨Z944,Z2243,Z3724,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1019,Z2273,Z3824⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),(R Z2616 u52 52),Z3987⟩,⟨(R Z595 u92 92),Z1598,(R u57 Z3003 57),(R Z4110 u120 120)⟩,⟨(R u1 Z814 1),Z2064,Z3509,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1124 u94 94),Z2367,Z3875⟩,⟨Z455,(R Z1363 u28 28),Z2688,(R Z4016 u63 63)⟩,⟨(R Z699 u94 94),Z1727,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4142⟩,⟨Z880,(R Z2143 u58 58),Z3610,Z880⟩⟩,⟨⟨Z178,(R u71 Z1175 71),(R Z2482 u128 128),Z3940⟩,⟨Z485,(R u30 Z1501 30),Z2797,Z4045⟩,⟨(R u71 Z748 71),Z1791,Z3324,(R Z4160 u62 62)⟩,⟨Z907,(R Z2221 u123 123),Z3689,Z907⟩⟩,⟨⟨(R u7 Z305 7),Z1219,Z2541,Z3965⟩,⟨Z526,(R Z1577 u63 63),(R Z2885 u52 52),Z4070⟩,⟨Z791,Z1870,Z3388,Z791⟩,⟨Z950,Z2253,Z3752,Z950⟩⟩⟩,⟨⟨⟨Z35,Z1032,(R u109 (R u101 Z2311 101) 109),Z3830⟩,⟨Z410,(R u121 Z1279 121),Z2627,Z3996⟩,⟨Z605,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3052,(R Z4118 u48 48)⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),Z3524,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1139 7),Z2382,Z3902⟩,⟨Z467,Z1384,(R Z2696 u120 120),(R Z4027 u48 48)⟩,⟨(R Z704 u94 94),Z1735,Z3257,(R Z4146 u63 63)⟩,⟨Z889,(R Z2167 u122 122),Z3620,Z889⟩⟩,⟨⟨Z183,Z1189,(R Z2486 u128 128),Z3946⟩,⟨Z490,(R u30 Z1506 30),Z2806,(R Z4049 u63 63)⟩,⟨Z759,(R (R Z1817 u97 97) u103 103),Z3331,(R Z4165 u62 62)⟩,⟨Z919,Z2226,Z3707,Z919⟩⟩,⟨⟨(R u71 Z327 71),(R Z1231 u120 120),(R (R Z2563 u52 52) u58 58),(R Z3973 u48 48)⟩,⟨Z541,Z1583,(R u57 Z2922 57),(R Z4075 u120 120)⟩,⟨Z797,(R u37 Z1908 37),Z3432,Z797⟩,⟨Z964,Z2257,Z3776,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1072 u69 69) u117 117),Z2329,Z3859⟩,⟨(R u65 Z422 65),Z1322,(R Z2646 u123 123),Z4005⟩,⟨Z631,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z3076 u28 28) u52 52) u58 58),Z4134⟩,⟨Z865,(R u121 Z2106 121),Z3569,Z865⟩⟩,⟨⟨Z156,(R u71 Z1161 71),(R u109 Z2412 109),(R Z3925 u48 48)⟩,⟨Z476,(R (R Z1391 u92 92) u123 123),Z2722,(R Z4033 u63 63)⟩,⟨(R u7 Z714 7),Z1758,(R (R Z3262 u123 123) u128 128),(R Z4150 u48 48)⟩,⟨Z895,Z2191,Z3651,Z895⟩⟩,⟨⟨Z187,Z1197,(R u57 Z2493 57),Z3955⟩,⟨Z499,(R u30 Z1514 30),Z2850,Z4057⟩,⟨Z770,(R Z1842 u52 52),Z3341,Z770⟩,⟨Z932,Z2233,Z3715,Z932⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1248 57),Z2580,Z3977⟩,⟨Z548,Z1588,(R u57 Z2928 57),Z4085⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),Z3439,Z801⟩,⟨Z973,Z2261,Z3783,Z973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z999,Z2268,Z3806⟩,⟨(R u71 Z363 71),(R u121 Z1265 121),Z2594,Z3982⟩,⟨(R Z572 u28 28),Z1594,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4106⟩,⟨Z808,Z2055,Z3505,Z808⟩⟩,⟨⟨(R u65 Z70 65),Z1112,(R u109 Z2361 109),Z3864⟩,⟨Z444,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2682,(R Z4013 u120 120)⟩,⟨Z652,Z1712,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4139 u63 63)⟩,⟨Z876,(R Z2140 u58 58),Z3578,Z876⟩⟩,⟨⟨Z161,(R u71 Z1171 71),(R u109 Z2424 109),(R Z3936 u62 62)⟩,⟨Z482,(R (R Z1495 u94 94) u125 125),Z2765,Z4042⟩,⟨(R u71 Z740 71),Z1773,Z3320,(R Z4156 u62 62)⟩,⟨Z904,(R Z2217 u123 123),Z3665,Z904⟩⟩,⟨⟨Z287,Z1209,(R u121 Z2523 121),Z3960⟩,⟨Z522,Z1559,(R Z2881 u52 52),(R Z4063 u62 62)⟩,⟨Z787,Z1851,Z3384,Z787⟩,⟨Z945,Z2250,Z3745,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1020 u92 92),Z2275,Z3825⟩,⟨(R u71 Z370 71),(R u121 Z1274 121),(R Z2618 u52 52),Z3990⟩,⟨(R Z596 u92 92),Z1606,(R u57 Z3013 57),Z4111⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3512,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1128 u94 94),Z2368,Z3881⟩,⟨Z456,(R Z1364 u28 28),Z2689,Z4017⟩,⟨(R Z701 u94 94),Z1729,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4143 u120 120)⟩,⟨Z882,Z2147,Z3613,Z882⟩⟩,⟨⟨Z179,Z1182,Z2483,Z3943⟩,⟨Z486,(R u30 Z1502 30),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z4046 u120 120)⟩,⟨(R u71 Z749 71),Z1799,Z3325,(R Z4161 u63 63)⟩,⟨Z908,(R Z2222 u123 123),Z3690,Z908⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1220,Z2551,Z3968⟩,⟨Z529,Z1580,(R u57 Z2919 57),Z4071⟩,⟨Z794,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3390,Z794⟩,⟨Z952,Z2254,Z3754,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),(R u109 (R u101 Z2317 101) 109),Z3833⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),(R Z2641 u123 123),(R Z3997 u62 62)⟩,⟨(R (R Z621 u5 5) u45 45),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z3073 u52 52) u58 58),(R Z4128 u62 62)⟩,⟨(R u65 Z853 65),(R u121 (R u109 Z2096 109) 121),Z3563,(R u65 Z853 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1143 7),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3904⟩,⟨Z469,(R Z1388 u92 92),(R Z2698 u120 120),(R Z4030 u120 120)⟩,⟨Z705,Z1752,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4147 u48 48)⟩,⟨Z891,(R Z2168 u122 122),Z3633,Z891⟩⟩,⟨⟨Z184,Z1191,(R Z2487 u128 128),Z3948⟩,⟨Z493,(R u30 Z1508 30),Z2807,Z4050⟩,⟨Z761,Z1818,Z3335,(R Z4166 u63 63)⟩,⟨Z921,Z2227,Z3708,Z921⟩⟩,⟨⟨(R u71 Z330 71),Z1235,(R (R Z2565 u52 52) u58 58),Z3974⟩,⟨Z545,Z1584,(R u57 Z2924 57),Z4076⟩,⟨Z798,(R u37 Z1910 37),Z3433,Z798⟩,⟨Z966,Z2258,Z3778,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1075 u69 69) u117 117),(R (R (R Z2353 u45 45) u48 48) u62 62),Z3860⟩,⟨(R u65 Z424 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2675,Z4008⟩,⟨(R u109 Z632 109),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3078 u28 28) u52 52) u58 58),Z4135⟩,⟨Z868,(R u121 (R u109 Z2109 109) 121),Z3570,Z868⟩⟩,⟨⟨Z157,(R u71 Z1163 71),Z2414,(R Z3926 u48 48)⟩,⟨Z477,(R (R Z1392 u92 92) u123 123),Z2753,Z4034⟩,⟨(R u7 Z722 7),(R (R Z1760 u97 97) u102 102),(R (R Z3263 u123 123) u125 125),(R (R Z4151 u48 48) u62 62)⟩,⟨Z899,Z2193,Z3656,Z899⟩⟩,⟨⟨Z189,Z1199,(R u57 Z2497 57),(R Z3956 u120 120)⟩,⟨Z500,(R u30 Z1517 30),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4058 u48 48)⟩,⟨Z772,(R Z1843 u52 52),Z3351,Z772⟩,⟨Z935,Z2237,Z3716,Z935⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1250 57),Z2586,(R Z3978 u62 62)⟩,⟨Z551,Z1589,(R (R u57 Z2929 57) u58 58),(R Z4089 u48 48)⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z3446,Z802⟩,⟨(R (R Z992 u28 28) u52 52),Z2262,Z3784,(R (R Z992 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1017 u92 92),Z2269,Z3820⟩,⟨(R u71 Z365 71),(R u121 Z1268 121),Z2607,Z3983⟩,⟨(R Z593 u92 92),Z1595,(R u57 Z3001 57),(R Z4107 u48 48)⟩,⟨Z810,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3506,Z810⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1121,(R u109 Z2362 109),Z3866⟩,⟨Z451,Z1358,Z2683,Z4014⟩,⟨(R u30 Z664 30),Z1723,(R u57 Z3123 57),(R Z4140 u48 48)⟩,⟨Z877,(R Z2141 u58 58),Z3579,Z877⟩⟩,⟨⟨Z163,(R u71 Z1172 71),Z2427,(R Z3938 u63 63)⟩,⟨Z483,(R (R Z1496 u94 94) u125 125),Z2766,(R Z4043 u48 48)⟩,⟨(R u71 Z742 71),Z1787,Z3321,(R Z4157 u63 63)⟩,⟨Z905,(R Z2219 u123 123),Z3666,Z905⟩⟩,⟨⟨Z290,Z1210,(R u121 Z2529 121),Z3963⟩,⟨Z523,Z1564,(R Z2882 u52 52),(R Z4064 u63 63)⟩,⟨Z788,Z1852,Z3385,Z788⟩,⟨Z947,Z2251,Z3746,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1021 u92 92),(R u109 (R u101 Z2304 101) 109),Z3828⟩,⟨Z386,(R u121 Z1276 121),Z2621,Z3991⟩,⟨(R Z597 u92 92),(R u30 Z1620 30),(R u57 Z3014 57),(R Z4112 u62 62)⟩,⟨(R u65 Z843 65),(R u57 Z2074 57),Z3514,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1129,Z2371,Z3898⟩,⟨Z459,(R Z1365 u28 28),Z2693,Z4022⟩,⟨(R Z702 u94 94),Z1732,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4144⟩,⟨Z884,(R Z2164 u122 122),Z3616,Z884⟩⟩,⟨⟨Z181,Z1183,(R Z2484 u128 128),Z3944⟩,⟨Z487,(R u30 Z1503 30),(R (R (R Z2802 u102 102) u117 117) u120 120),Z4047⟩,⟨(R u71 Z751 71),(R (R Z1813 u97 97) u103 103),Z3327,(R (R Z4163 u62 62) u120 120)⟩,⟨Z910,Z2223,Z3691,Z910⟩⟩,⟨⟨(R u71 Z320 71),Z1222,Z2560,Z3971⟩,⟨Z535,Z1581,(R u57 Z2920 57),(R Z4072 u48 48)⟩,⟨Z795,(R u37 Z1906 37),Z3401,Z795⟩,⟨Z958,Z2255,Z3756,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1051,(R u109 (R u101 Z2320 101) 109),Z3854⟩,⟨(R u65 Z418 65),Z1288,(R Z2642 u123 123),(R Z3998 u63 63)⟩,⟨Z628,(R (R Z1656 u94 94) u128 128),(R (R (R Z3074 u28 28) u52 52) u58 58),Z4132⟩,⟨(R u65 Z856 65),(R u121 Z2100 121),Z3564,(R u65 Z856 65)⟩⟩,⟨⟨Z141,(R u7 Z1146 7),(R u109 Z2409 109),Z3906⟩,⟨Z472,(R (R Z1389 u92 92) u123 123),(R Z2699 u120 120),Z4031⟩,⟨(R u7 Z710 7),Z1753,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4148 u48 48)⟩,⟨Z892,(R Z2169 u122 122),Z3635,Z892⟩⟩,⟨⟨Z185,Z1193,Z2488,Z3952⟩,⟨Z496,(R u30 Z1511 30),Z2810,Z4053⟩,⟨Z764,Z1831,Z3337,(R (R Z4167 u62 62) u63 63)⟩,⟨Z922,Z2231,Z3712,Z922⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u57 Z1239 57),(R (R Z2567 u52 52) u58 58),Z3975⟩,⟨Z546,Z1585,(R u57 Z2926 57),(R Z4077 u62 62)⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z3436,Z799⟩,⟨Z969,Z2259,Z3780,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,(R u109 Z2356 109),Z3861⟩,⟨(R u65 Z430 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2676,Z4009⟩,⟨(R u109 Z635 109),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4136 u120 120)⟩,⟨Z871,Z2117,Z3572,Z871⟩⟩,⟨⟨Z158,(R u71 Z1165 71),Z2415,(R Z3932 u120 120)⟩,⟨Z478,(R Z1393 u123 123),Z2754,Z4035⟩,⟨(R u71 Z733 71),(R (R Z1761 u97 97) u102 102),Z3282,(R (R Z4152 u48 48) u63 63)⟩,⟨Z901,Z2194,Z3658,Z901⟩⟩,⟨⟨Z190,Z1200,(R u57 Z2499 57),Z3957⟩,⟨Z503,Z1553,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4059⟩,⟨Z775,(R Z1844 u52 52),Z3352,Z775⟩,⟨Z940,Z2238,Z3721,Z940⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1251 57),(R Z2589 u122 122),(R Z3979 u63 63)⟩,⟨(R Z569 u28 28),Z1590,(R u121 Z2942 121),(R Z4099 u62 62)⟩,⟨Z803,Z2011,Z3469,Z803⟩,⟨(R (R Z994 u28 28) u52 52),Z2265,Z3789,(R (R Z994 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1018 u92 92),Z2271,Z3823⟩,⟨(R u71 Z366 71),(R u121 Z1270 121),(R Z2615 u52 52),Z3984⟩,⟨Z594,Z1597,(R u57 Z3002 57),Z4108⟩,⟨Z811,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3508,Z811⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1123 u94 94),(R u109 Z2365 109),Z3868⟩,⟨Z453,(R Z1362 u28 28),Z2687,(R Z4015 u62 62)⟩,⟨(R u30 Z668 30),Z1726,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4141⟩,⟨Z879,(R Z2142 u58 58),Z3589,Z879⟩⟩,⟨⟨Z164,(R u71 Z1174 71),Z2468,Z3939⟩,⟨Z484,(R (R Z1498 u94 94) u125 125),Z2769,Z4044⟩,⟨(R u71 Z745 71),Z1788,Z3322,Z4159⟩,⟨Z906,(R Z2220 u123 123),Z3670,Z906⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1213,(R (R Z2537 u97 97) u117 117),Z3964⟩,⟨Z525,Z1565,(R Z2884 u52 52),Z4067⟩,⟨Z790,Z1868,Z3386,Z790⟩,⟨Z948,Z2252,Z3750,Z948⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z1022 u92 92),(R u109 (R u101 Z2307 101) 109),Z3829⟩,⟨Z387,(R u121 Z1277 121),Z2626,(R Z3992 u48 48)⟩,⟨(R Z598 u92 92),(R Z1631 u28 28),(R u57 Z3015 57),(R Z4113 u63 63)⟩,⟨(R u65 Z847 65),(R u57 Z2080 57),Z3515,(R u65 Z847 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1135 7),Z2374,Z3900⟩,⟨Z460,(R Z1366 u28 28),(R Z2694 u120 120),Z4026⟩,⟨(R Z703 u94 94),Z1734,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4145 u62 62)⟩,⟨Z885,(R Z2166 u122 122),Z3619,Z885⟩⟩,⟨⟨Z182,Z1187,(R Z2485 u128 128),Z3945⟩,⟨Z488,(R u30 Z1505 30),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z4048 u62 62)⟩,⟨Z758,(R (R Z1814 u97 97) u103 103),Z3328,(R (R Z4164 u63 63) u120 120)⟩,⟨Z917,Z2225,Z3696,Z917⟩⟩,⟨⟨(R u71 Z321 71),Z1225,(R (R Z2562 u52 52) u58 58),Z3972⟩,⟨Z540,Z1582,(R u57 Z2921 57),Z4074⟩,⟨Z796,(R u37 Z1907 37),Z3424,Z796⟩,⟨Z961,Z2256,Z3763,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1054,(R (R u109 Z2325 109) u125 125),Z3858⟩,⟨(R u65 Z421 65),(R (R Z1312 u28 28) u58 58),(R Z2644 u123 123),Z4000⟩,⟨(R u109 Z629 109),(R (R Z1657 u92 92) u128 128),(R (R Z3075 u28 28) u58 58),(R Z4133 u48 48)⟩,⟨Z864,(R u121 (R u109 Z2102 109) 121),Z3568,Z864⟩⟩,⟨⟨Z155,(R u7 Z1148 7),(R u109 Z2411 109),Z3924⟩,⟨Z473,(R (R Z1390 u92 92) u123 123),(R u37 Z2703 37),(R Z4032 u62 62)⟩,⟨(R u7 Z713 7),Z1754,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4149 u48 48) u120 120)⟩,⟨Z894,Z2170,Z3645,Z894⟩⟩,⟨⟨Z186,Z1195,(R u57 Z2490 57),(R Z3953 u48 48)⟩,⟨Z497,(R u30 Z1512 30),(R Z2832 u63 63),Z4056⟩,⟨Z769,(R Z1839 u52 52),Z3339,Z769⟩,⟨Z926,Z2232,Z3713,Z926⟩⟩,⟨⟨Z334,(R u57 Z1242 57),Z2568,(R Z3976 u120 120)⟩,⟨Z547,Z1586,(R u57 Z2927 57),(R Z4078 u63 63)⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),Z3437,Z800⟩,⟨Z970,Z2260,Z3782,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1106,(R u109 Z2358 109),Z3862⟩,⟨Z440,(R (R Z1338 u92 92) u122 122),Z2677,(R Z4010 u48 48)⟩,⟨Z637,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4137⟩,⟨Z873,Z2126,Z3574,Z873⟩⟩,⟨⟨Z159,(R u71 Z1167 71),Z2418,Z3934⟩,⟨Z480,Z1473,Z2757,Z4038⟩,⟨(R u71 Z736 71),(R Z1762 u97 97),Z3317,(R Z4154 u120 120)⟩,⟨Z902,Z2195,Z3660,Z902⟩⟩,⟨⟨Z191,Z1201,(R u57 Z2503 57),(R Z3958 u62 62)⟩,⟨Z509,Z1554,Z2862,(R Z4061 u120 120)⟩,⟨(R Z780 u48 48),Z1845,Z3359,(R Z780 u48 48)⟩,⟨Z943,Z2239,Z3722,Z943⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1253 57),(R Z2591 u122 122),Z3980⟩,⟨(R Z570 u28 28),Z1591,(R u121 Z2943 121),(R Z4101 u63 63)⟩,⟨Z804,Z2030,Z3488,Z804⟩,⟨(R (R Z995 u28 28) u52 52),Z2266,Z3792,(R (R Z995 u28 28) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
