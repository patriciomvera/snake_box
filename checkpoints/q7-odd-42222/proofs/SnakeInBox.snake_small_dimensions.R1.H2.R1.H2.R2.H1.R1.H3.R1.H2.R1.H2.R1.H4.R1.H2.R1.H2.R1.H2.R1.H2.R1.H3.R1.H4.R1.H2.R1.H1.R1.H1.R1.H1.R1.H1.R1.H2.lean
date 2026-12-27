import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2488151 : Store4 := (node (node (node (node (node (lf 155653) (lf 11476983971) (lf 15906480325) (lf 7584194661)) (node (lf 1433759) (lf 8560081976655523119240) (lf 122610110881943) (lf 974899)) (node (lf 117110136348821) (lf 417827) (lf 1826911) (lf 69826908110942)) (node (lf 414348759850500108) (lf 55530236715013) (lf 1044961022799544484) (lf 3309867))) (node (node (lf 2508919334607006007301) (lf 6778429477) (lf 132505178579145) (lf 1135039063399416012)) (node (lf 14027071633) (lf 102266259726498) (lf 53332287332425) (lf 1859763)) (node (lf 86871620378770) (lf 103916265447589) (lf 140202699612375) (lf 141304359002353)) (node (lf 6375596055) (lf 954875284611965060) (lf 9076870068535266394310) (lf 3195229))) (node (node (lf 40134925950981) (lf 3154436131) (lf 14430150867) (lf 140203907735783)) (node (lf 15944596496403) (lf 11879702695) (lf 1008925627905638552) (lf 8389615707)) (node (lf 119307817394313) (lf 12416614568) (lf 123709622460577) (lf 3326211)) (node (lf 2214846489) (lf 3837319128084159971396) (lf 62129453998121) (lf 3252619))) (node (node (lf 15944059559941) (lf 216195324652584968) (lf 119311307530437) (lf 132507192107217)) (node (lf 83418980732527781374738436) (lf 925745) (lf 68725987057755) (lf 2072701)) (node (lf 102815008792731) (lf 139100906021021) (lf 15369789603) (lf 3277077)) (node (lf 123705863938193) (lf 181426532859980) (lf 7449960491) (lf 1867876)))) (node (node (node (lf 1335443) (lf 2751766563) (lf 53331750395977) (lf 68726792429645)) (node (lf 5435957261) (lf 1400875) (lf 8191327264458147414166) (lf 811091)) (node (lf 1677910035) (lf 12148170915) (lf 69825498701911) (lf 141304358887647)) (node (lf 103914654638235) (lf 11953868503918762827780) (lf 61029942616103) (lf 3227975))) (node (node (lf 11074117765) (lf 125906229436579) (lf 132505178546321) (lf 62129856929839)) (node (lf 1812127763) (lf 26391097933836) (lf 12691792317210438467608) (lf 8523800679)) (node (lf 13745439023113) (lf 846777897163571348) (lf 1843297) (lf 141304291885296)) (node (lf 12819112095) (lf 1630279) (lf 9076870068535266164902) (lf 3293535))) (node (node (lf 9740205143287027277828) (lf 96218610196643) (lf 14430134419) (lf 140203773452463)) (node (lf 46731190509587) (lf 12819226795) (lf 1794139) (lf 8523833403)) (node (lf 7969822190145161576596) (lf 32438948806682) (lf 1153045214564843680) (lf 3227913)) (node (lf 2214830097) (lf 119310502125765) (lf 128108608659625) (lf 1277980))) (node (node (lf 1946263557) (lf 468400752277372936) (lf 972894631594852500) (lf 132507057856721)) (node (lf 117108257235091) (lf 132503030849705) (lf 68725718605853) (lf 68727664902236)) (node (lf 120409073885339) (lf 138551150149788) (lf 1053968771944571042) (lf 3326231)) (node (lf 1008894837821505680) (lf 15705260236) (lf 16040943787) (lf 2080894)))) (node (node (node (lf 1409359877) (lf 6778298403) (lf 62127843418129) (lf 132507057873125)) (node (lf 5436219409) (lf 7181131819) (lf 9076798001593970114710) (lf 2056439)) (node (lf 5838675991) (lf 837768498751226002) (lf 69825364418591) (lf 140204578693311)) (node (lf 846764701413228692) (lf 125907840344261) (lf 4353927054535982596166) (lf 3260747))) (node (node (lf 13221798021) (lf 125906229436549) (lf 1080987069898653840) (lf 69826438324327)) (node (lf 12013707411) (lf 59376849420300) (lf 123709622509769) (lf 974951)) (node (lf 396330512580509704) (lf 3422871575) (lf 436900847076180048) (lf 3195139)) (node (lf 14966579355) (lf 14362935495) (lf 57731273498697) (lf 3342691))) (node (node (lf 110512261111941) (lf 95668787273890) (lf 51132995624981) (lf 1974385)) (node (lf 46731190542357) (lf 16040583343) (lf 4501428942933745877018) (lf 16980599019)) (node (lf 1269787) (lf 105016045559979) (lf 6913040483) (lf 3162383)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 132506789388489) (lf 109963645616186))) (node (node (lf 112710479093893) (lf 128105521160359) (lf 52232775720983) (lf 9445818464107210014896)) (node (lf 86321931657349) (lf 131953275027600) (lf 68725987057741) (lf 1153060609606910140)) (node (lf 837756402579759250) (lf 139650796044462) (lf 468429893160960036) (lf 3326235)) (node (lf 2617548835) (lf 7315529805) (lf 62129722712165) (lf 2617548835)))) (node (node (node (lf 2483134469) (lf 29139809902597) (lf 62128917192721) (lf 132507057823949)) (node (lf 10805715081) (lf 102816082649251) (lf 48934106603545) (lf 2056419)) (node (lf 10256777031044749778962) (lf 3557064724) (lf 140202833862875) (lf 9445881521099733975230)) (node (lf 1302559) (lf 125907571875973) (lf 128108608413863) (lf 3244369))) (node (node (lf 22541129293829) (lf 1368103) (lf 5704933395) (lf 13503584177088541573166)) (node (lf 12013756563) (lf 3154468903) (lf 123709622493337) (lf 16577781975)) (node (lf 119309428007063) (lf 64874541793302) (lf 436900846807679008) (lf 3260675)) (node (lf 8191210140627843104918) (lf 44535120453641) (lf 57731273269289) (lf 3260783))) (node (node (lf 110512261243017) (lf 22542605918217) (lf 414379549934632980) (lf 508967238280806448)) (node (lf 29139004465157) (lf 401449) (lf 14698569883) (lf 17114816731)) (node (lf 50031738724379) (lf 9224218816401005428890) (lf 6913024035) (lf 3293455)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 126458199326806))) (node (node (lf 385055) (lf 101716168319113) (lf 4353854988144777674774) (lf 9445818463007429755056)) (node (lf 117108257235077) (lf 3959857203) (lf 51132995575837) (lf 2089087)) (node (lf 18143888236565) (lf 46734412161093) (lf 130307766132933) (lf 3309863)) (node (lf 3615787041520735256611) (lf 5167947789) (lf 7315742821) (lf 3615787041520735256611))))) (node (node (node (node (lf 141839281831940) (lf 12013854883) (lf 13758931085) (lf 68727060930637)) (node (lf 11678236816) (lf 8560118005452542083208) (lf 119311441649815) (lf 1007715)) (node (lf 117110136283269) (lf 417811) (lf 53332690034775) (lf 572024230805094494)) (node (lf 414347110381682700) (lf 55531042086981) (lf 1062975421309026468) (lf 3350935))) (node (node (lf 10000343173) (lf 6778298373) (lf 132506252353741) (lf 1957999)) (node (lf 14027202705) (lf 128654538793122) (lf 53332287332377) (lf 1728691)) (node (lf 117658348617879) (lf 101716973625493) (lf 140202699579551) (lf 141304359002337)) (node (lf 423355959239458838) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 3211615))) (node (node (lf 22541666230281) (lf 6912532515) (lf 14698586323) (lf 132507192058031)) (node (lf 29138736029715) (lf 12819243183) (lf 977398781112287384) (lf 8389615675)) (node (lf 119309428072601) (lf 12416614552) (lf 1153045214564909264) (lf 3350935)) (node (lf 6509830175) (lf 3837319128084159971336) (lf 13282128667113555558440) (lf 3187075))) (node (node (lf 1140957189) (lf 468400752277372964) (lf 119311307415701) (lf 132507192107185)) (node (lf 83418980840616371454885892) (lf 3288670225) (lf 53332555816989) (lf 68727664902236)) (node (lf 120407194837147) (lf 139100905971869) (lf 15772475619) (lf 3211543)) (node (lf 123705863905425) (lf 1794253) (lf 16040960235) (lf 1884262)))) (node (node (node (lf 10872832132) (lf 29139809902627) (lf 62127843418185) (lf 8389501029)) (node (lf 2214731785) (lf 3959808043) (lf 9076798002144061571222) (lf 811059)) (node (lf 47830433718291) (lf 12148170899) (lf 53332690001951) (lf 141304358887615)) (node (lf 103914386186389) (lf 11953940561512800755716) (lf 61029808365607) (lf 3162443))) (node (node (lf 13221601413) (lf 99517145063557) (lf 132506252353681) (lf 69826572574823)) (node (lf 3025491222364862709779) (lf 59376849469476) (lf 123709622509781) (lf 8523800663)) (node (lf 48929945346057) (lf 828761849185206420) (lf 53332690051153) (lf 141304291786976)) (node (lf 14966595743) (lf 56630687899719) (lf 9076870067985174806694) (lf 3318163))) (node (node (lf 9740205152083120300036) (lf 127004935774371) (lf 14698569875) (lf 1080995317913796782)) (node (lf 46732801122323) (lf 16040452267) (lf 6376104027) (lf 8255266875)) (node (lf 7969822186296669536392) (lf 67074169126954) (lf 9445746397715736690848) (lf 3326217)) (node (lf 53328528777233) (lf 110514274869385) (lf 132506789404873) (lf 131952670539816))) (node (node (lf 5167620109) (lf 468400752277356552) (lf 117112082825364) (lf 141303419347121)) (node (lf 99516339626131) (lf 132503030800529) (lf 53332555767885) (lf 8389492828)) (node (lf 120407194820755) (lf 140200551866543) (lf 1876069) (lf 3195163)) (node (lf 1008894837821472912) (lf 1679437) (lf 15772442795) (lf 1008894837821472912)))) (node (node (node (lf 2483101701) (lf 3557105701) (lf 62128917192777) (lf 139104396091627)) (node (lf 2951695242168969035784) (lf 58827026554915) (lf 1777753) (lf 2023651)) (node (lf 2080563219) (lf 1482805) (lf 12913153249393756520478) (lf 140204310388927)) (node (lf 846764701413228684) (lf 112713432342661) (lf 4353927054535982596134) (lf 3342667))) (node (node (lf 7231862348606289805445) (lf 810740302977712260) (lf 1728595) (lf 69826438324271)) (node (lf 10403111059) (lf 1433647) (lf 123709622509721) (lf 974935)) (node (lf 396334361072549896) (lf 3355754518) (lf 3579091739248066953248) (lf 3219847)) (node (lf 12819095703) (lf 15436677319) (lf 57731273498665) (lf 3309929))) (node (node (lf 92919001391241) (lf 126455515512999) (lf 46734814781461) (lf 62129856946257)) (node (lf 29138736029701) (lf 8781505959783715651750) (lf 14967070931) (lf 16980599003)) (node (lf 32437673631771) (lf 105016045559963) (lf 7181475939) (lf 3211535)) (node (lf 6509830169) (lf 7969930299079227113608) (lf 132506789388457) (lf 1523770))) (node (node (lf 112159850864772) (lf 128104447402121) (lf 4353854988144777773126) (lf 8892402629997261095088)) (node (lf 99516339658901) (lf 131953274978448) (lf 53332555702301) (lf 140754468946108)) (node (lf 981871590655615122) (lf 139650796044446) (lf 486444291670442020) (lf 3211559)) (node (lf 2885984291) (lf 5436448781) (lf 68727060930667) (lf 2885984291)))) (node (node (node (lf 4630618117) (lf 55528894308389) (lf 12396644407632368042000) (lf 139104396091597)) (node (lf 11879456905) (lf 129204361715875) (lf 53332287348809) (lf 2056403)) (node (lf 87421443301523) (lf 103916265447603) (lf 123710025195679) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 125908377247941) (lf 131407143526599) (lf 3342673))) (node (node (lf 40133315338245) (lf 2751782947) (lf 6107619411) (lf 13503584176538450182190)) (node (lf 14161240211) (lf 7449468971) (lf 119311307448473) (lf 2056315)) (node (lf 88520954912905) (lf 7919157270) (lf 436899747296051232) (lf 3285391)) (node (lf 1318945) (lf 57729796874309) (lf 62129454227529) (lf 3285391))) (node (node (lf 756688309946753156) (lf 57727112241189) (lf 396363501956268052) (lf 508967238012370992)) (node (lf 46731190509573) (lf 3288670225) (lf 16846119067) (lf 17114816699)) (node (lf 50031738740763) (lf 9224227823600260169882) (lf 13060772241828668530722) (lf 3326223)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 7449976939) (lf 1753174))) (node (node (lf 148437157003280) (lf 128105521160357) (lf 122610110882003) (lf 1007735)) (node (lf 117110136316053) (lf 3557187619) (lf 68725718556701) (lf 69827176611950)) (node (lf 15944730714125) (lf 55530505183301) (lf 130307497435301) (lf 3326247)) (node (lf 11208532131) (lf 7315628109) (lf 8389501035) (lf 11208532131))))) (node (node (node (node (lf 1204357) (lf 8338730055520019054755) (lf 15906480269) (lf 8389533805)) (node (lf 1187857) (lf 8560118009301034123400) (lf 122609976631495) (lf 1007699)) (node (lf 6641530511650192507012) (lf 3959840787) (lf 69825498701915) (lf 141304358985967)) (node (lf 414348759850450956) (lf 46734412128261) (lf 1062977070777794724) (lf 3178821))) (node (node (lf 11074084997) (lf 99517145063587) (lf 132506252353737) (lf 62129856929895)) (node (lf 1204243) (lf 7315218469) (lf 48933972287513) (lf 1126035161941164210)) (node (lf 117658348609682) (lf 103915996881045) (lf 1008928926708973726) (lf 141304358904033)) (node (lf 10805829787) (lf 1026937276696404100) (lf 8781695141208057757862) (lf 3244383))) (node (node (lf 40133852274697) (lf 6912598055) (lf 14295916691) (lf 140203907735727)) (node (lf 46730922074131) (lf 16040468655) (lf 1008925627905540248) (lf 8523833451)) (node (lf 6789122479188201341064) (lf 12416516248) (lf 1013431976446263456) (lf 3178761)) (node (lf 2214830105) (lf 3837319128084159954952) (lf 132506789404901) (lf 3219847))) (node (node (lf 1946296333) (lf 3837138962656239321096) (lf 118761551708356) (lf 132507192074417)) (node (lf 86321931657363) (lf 7583703081) (lf 68725718605909) (lf 8389607532)) (node (lf 102814874558611) (lf 103916332548252) (lf 15504007331) (lf 3277079)) (node (lf 725166411895472272) (lf 1925325) (lf 15906726115) (lf 1966192)))) (node (node (node (lf 1089541) (lf 55528088969251) (lf 62128917192781) (lf 7315693645)) (node (lf 3288473609) (lf 3959775267) (lf 9076770979996205891734) (lf 679987)) (node (lf 2080579607) (lf 12550824099) (lf 69825498701855) (lf 141304358756543)) (node (lf 103914654638229) (lf 11953940565911115702276) (lf 56631493189671) (lf 3195211))) (node (node (lf 11074183301) (lf 125906229469349) (lf 1008921229187940496) (lf 62129856897071)) (node (lf 10134659219) (lf 59376849469452) (lf 119311441764553) (lf 1040503)) (node (lf 144128933447761928) (lf 846776247694688404) (lf 53332690018385) (lf 141304157569248)) (node (lf 10671579287) (lf 179227241021511) (lf 1908841) (lf 3342687))) (node (node (lf 92919001325701) (lf 127005338443943) (lf 981902380739747986) (lf 1144046262788374702)) (node (lf 15944596496389) (lf 12819226791) (lf 6241869851) (lf 8255135803)) (node (lf 7969822190145161576584) (lf 67074169126938) (lf 1153045214162190496) (lf 3178765)) (node (lf 6509830173) (lf 119311039013063) (lf 132506789404841) (lf 1376296))) (node (node (lf 9887797112474236461060) (lf 97318121824393) (lf 118761551593620) (lf 132507057660081)) (node (lf 117108525670547) (lf 97318457376912) (lf 68725987057749) (lf 141304224653501)) (node (lf 120409073901723) (lf 140200551866527) (lf 486445941139456068) (lf 3244315)) (node (lf 1008894837687255184) (lf 5436448837) (lf 9224444023324234498218) (lf 1008894837687255184)))) (node (node (node (lf 4630585349) (lf 2751766533) (lf 53331750363153) (lf 139104127639781)) (node (lf 10805715085) (lf 58827831894059) (lf 53332287348821) (lf 2023635)) (node (lf 5838659603) (lf 3557179428) (lf 12913288357382577635358) (lf 9445881521099734106334)) (node (lf 846763051944411276) (lf 125908377215173) (lf 4353900032388126785574) (lf 3178833))) (node (node (lf 1122313) (lf 1026913085091496068) (lf 5839167571) (lf 69826438291503)) (node (lf 12013723795) (lf 3288719399) (lf 119311441666201) (lf 17114783975)) (node (lf 396334361072533512) (lf 7919255590) (lf 436900847076180000) (lf 3227907)) (node (lf 14966579351) (lf 15436792007) (lf 62129454243913) (lf 3211631))) (node (node (lf 110511187435657) (lf 126455515504802) (lf 51132995510293) (lf 508967238281003056)) (node (lf 46730922074117) (lf 3288719401) (lf 16846151899) (lf 16980598971)) (node (lf 32437539397651) (lf 9224227824150620029098) (lf 6778806307) (lf 3244303)) (node (lf 6509830161) (lf 8560226109437932765320) (lf 128108474212521) (lf 1638472))) (node (node (lf 253969) (lf 101716705222821) (lf 4353854988144777773078) (lf 9445818464107209818288)) (node (lf 117108525703317) (lf 1466419) (lf 68725987057693) (lf 139105000063164)) (node (lf 981886983952621714) (lf 139650795946142) (lf 486445941139210276) (lf 3227943)) (node (lf 6644080675) (lf 6241755205) (lf 7584194667) (lf 6644080675)))) (node (node (node (lf 4630683653) (lf 55528088969221) (lf 12396716465226405969936) (lf 139104127590605)) (node (lf 14026940553) (lf 129205167055019) (lf 53332287348761) (lf 2056371)) (node (lf 118207768879251) (lf 103915996995749) (lf 140202833862871) (lf 9445881518900173848766)) (node (lf 2080595991) (lf 117111747289221) (lf 127008828350631) (lf 3277139))) (node (node (lf 22541666164741) (lf 3154452519) (lf 5839151123) (lf 132507192090855)) (node (lf 7748434236364146507923) (lf 7449468967) (lf 123709622395033) (lf 8523849851)) (node (lf 101715094446217) (lf 64874541793302) (lf 141302345490649) (lf 3293443)) (node (lf 18144022470681) (lf 44535120437257) (lf 62129454227497) (lf 3309935))) (node (node (lf 900803498022609028) (lf 57727649128487) (lf 414377900465750036) (lf 508966138500743216)) (node (lf 46732801187861) (lf 7583703081) (lf 1126021967331868826) (lf 16846250171)) (node (lf 10404368998033204142098) (lf 103916399665309) (lf 15504023779) (lf 3178773)) (node (lf 88521223381137) (lf 876621) (lf 7315742819) (lf 139652339056726))) (node (node (lf 1302673) (lf 6789194545579406164104) (lf 119311441748167) (lf 974947)) (node (lf 99516339626117) (lf 3557187603) (lf 68725718491165) (lf 69827176611934)) (node (lf 144131132739452940) (lf 55531042054213) (lf 1062977070778040516) (lf 3162411)) (node (lf 11476967587) (lf 14027432133) (lf 68727060930661) (lf 11476967587))))) (node (node (node (node (lf 1335429) (lf 1351717) (lf 1712209) (lf 7584194637)) (node (lf 1140957193) (lf 8560118009301034107016) (lf 9076798002144061571270) (lf 1007667)) (node (lf 1237015) (lf 12550840499) (lf 53332690034719) (lf 141304358953151)) (node (lf 88521223397525) (lf 55531042021381) (lf 1892455) (lf 3227973))) (node (node (lf 13221568645) (lf 125905424130211) (lf 123709085524113) (lf 69826572574827)) (node (lf 1543675923) (lf 7315169293) (lf 53332287234073) (lf 2023543)) (node (lf 1253401) (lf 846777897163571364) (lf 1144037465621479582) (lf 141304224686305)) (node (lf 10805829783) (lf 1026937276964839556) (lf 9076843046387410583718) (lf 3277151))) (node (node (lf 40134926082057) (lf 10847144907794660253730) (lf 14698602707) (lf 140203773485287)) (node (lf 29139004465171) (lf 11745452199) (lf 1008925627771322520) (lf 8523833435)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1153045214564909216) (lf 3211529)) (node (lf 53328528777241) (lf 114912455614661) (lf 128108608659657) (lf 1245208))) (node (node (lf 42333143965709) (lf 468396903785332744) (lf 118761551708308) (lf 141303419347177)) (node (lf 99516071190675) (lf 7583703057) (lf 51133398294557) (lf 8389607516)) (node (lf 120407060603027) (lf 138551150198940) (lf 15772442787) (lf 3293463)) (node (lf 1008894837821505688) (lf 1925339) (lf 15906726059) (lf 2064508)))) (node (node (node (lf 872488965) (lf 3557072931) (lf 53331750395921) (lf 8389501005)) (node (lf 5435957257) (lf 7181000739) (lf 9076798002144061472918) (lf 549504032302579762)) (node (lf 47830836387863) (lf 12550824083) (lf 69825364451415) (lf 140204578824383)) (node (lf 720662262378037388) (lf 117111747322053) (lf 61029808136231) (lf 3244363))) (node (node (lf 13221666949) (lf 125905424130181) (lf 1080978823225868432) (lf 69826572574767)) (node (lf 10403094675) (lf 59376446767116) (lf 119311441764505) (lf 7986798679)) (node (lf 396334361072549908) (lf 846777897163456660) (lf 53332555800657) (lf 3162371)) (node (lf 12819095707) (lf 127008023060679) (lf 62129454243941) (lf 3228003))) (node (node (lf 110511187370117) (lf 127005338427555) (lf 1744981) (lf 1144045712696983726)) (node (lf 29139004497941) (lf 16040452263) (lf 6376087579) (lf 17114833147)) (node (lf 7969822190145161560200) (lf 67074169061402) (lf 1859683) (lf 3326221)) (node (lf 2214797329) (lf 119311039013001) (lf 128108608430249) (lf 1474612))) (node (node (lf 112710479126669) (lf 101716168335497) (lf 1761367) (lf 9445818464107210014928)) (node (lf 117110136283283) (lf 131953275027624) (lf 53332555767837) (lf 140754468946156)) (node (lf 120409073868947) (lf 105015844126878) (lf 486445941139456036) (lf 3277083)) (node (lf 1335331) (lf 6241787981) (lf 1941613) (lf 1335331)))) (node (node (node (lf 1409392645) (lf 6778331173) (lf 62127843385361) (lf 139104396091621)) (node (lf 11879456909) (lf 10994736881380318601250) (lf 48934106603593) (lf 2023603)) (node (lf 5838725143) (lf 3557179412) (lf 123710025195735) (lf 9445881521099734106302)) (node (lf 846764701413179532) (lf 117111478853765) (lf 131407277777095) (lf 3211601))) (node (node (lf 13745036271621) (lf 1026919682161262724) (lf 6107603027) (lf 13503521126143666995246)) (node (lf 14161207443) (lf 7449485359) (lf 123709622493385) (lf 17114783959)) (node (lf 119307280507017) (lf 7919255574) (lf 436900847076114464) (lf 3252619)) (node (lf 14966841503) (lf 1646665) (lf 62129454243881) (lf 3244399))) (node (node (lf 110512261177481) (lf 1384489) (lf 414379549934633028) (lf 4169459615997977296944)) (node (lf 46732801155093) (lf 7583703087) (lf 14967070875) (lf 17114816747)) (node (lf 50029725442067) (lf 9224227824150620029082) (lf 7181492323) (lf 3260687)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 132506789159081) (lf 1736788))) (node (node (lf 385041) (lf 97318121808009) (lf 4353827965996922093590) (lf 9445818464106941382832)) (node (lf 99516071190661) (lf 434227) (lf 68725718556749) (lf 140754468831420)) (node (lf 1286173) (lf 1613893) (lf 130307497681093) (lf 3260711)) (node (lf 2886000675) (lf 7315497029) (lf 68726792478821) (lf 2886000675)))) (node (node (node (lf 4630814725) (lf 3557072901) (lf 123709085556937) (lf 1080994218402152652)) (node (lf 11879587985) (lf 129205167022243) (lf 48934106505241) (lf 1859795)) (node (lf 118208171548823) (lf 103915996995733) (lf 140202833862815) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 125908377182341) (lf 131407143297191) (lf 3227993))) (node (node (lf 40133852209157) (lf 6912548903) (lf 12470404365078758055954) (lf 140203907735787)) (node (lf 1220629) (lf 495422350444281894) (lf 1008925627905638600) (lf 8389615723)) (node (lf 119309428007061) (lf 101716973658265) (lf 123710025113761) (lf 3318163)) (node (lf 2214846493) (lf 57729796874249) (lf 57731139051561) (lf 3342703))) (node (node (lf 1155085) (lf 57727112241161) (lf 414379549934518292) (lf 132507192107241)) (node (lf 46732801122309) (lf 401425) (lf 53332555817045) (lf 16846119099)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 15772459235) (lf 3227925)) (node (lf 123705863938201) (lf 876635) (lf 7315742763) (lf 1835104))) (node (node (lf 1433745) (lf 8560118009301034123428) (lf 122610110881991) (lf 974931)) (node (lf 117108525670533) (lf 483379) (lf 105181121531399715726917660) (lf 69827176546398)) (node (lf 414348759850500116) (lf 46734143692805) (lf 1062977070778040484) (lf 3195179)) (node (lf 12013838499) (lf 15906513101) (lf 62129722662989) (lf 12013838499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d23f5c39508c9 0x14ea3f6c4e30a06 0xcda3f7c40d09e6 0x142c3f8c4750d1a) (w 0x18b42c947f3822e 0xdf422b47f5848a 0x894115800a8fef 0x7840ec80828ff3)) (q (w 0x10ac17586768ff7 0x1ffe36186e48ffb 0xf8439a87c10f1d 0x2fc19648018006) (w 0x1f403f836e9007 0x201e0838336900b 0x1242404c2f7062d 0x1cdc39a480b888e))) (q (q (w 0x1d4a39bc0030e6b 0xc03d87310f8a 0x1a40aa8153101b 0x8d2407c18502fe) (w 0xcd2408c0050012 0x1a92409c6b1047e 0x10ac2a448158896 0x206617c8316902f)) (q (w 0x95240dc21b0629 0x88418a481d8402 0x20861098314903f 0x1d6e03d87430eb5) (w 0x1d12411c1010659 0x1ec02587510f86 0x209e0f18082904b 0x119a414c4fb0dcd)))) (q (q (q (w 0x20b6074882b888a 0x122a417c441090d 0x8c400548318882 0x18ac32a48338452) (w 0x6b40598120906b 0x20e6184800a906f 0x17242d1483b8616 0x1114352483d8aba)) (q (w 0x210636a86a4907f 0x210e27781cd0a69 0x211618580ef0651 0x1602423c4410919) (w 0x1e32230c69f08c2 0xf843a988498f8a 0x18b4312884b80f6 0x1dde3dd8776909b))) (q (q (w 0x175419f822d0505 0x214625a87da909f 0x52a429c33f0f99 0xac242ac0fb0976) (w 0x111405e48578c02 0x216e074800a90b3 0x1f7a42ec4bb0fad 0xcfc3e7485f897a)) (q (w 0x218e21283d890c3 0x21963e788550fad 0x1372433c69d0de9 0x1f143bf451b8a36) (w 0xc2c07383288eff 0x1dae3e2876a90d3 0x1adc245486b8ec6 0x116a437c51d10db))))) (q (q (q (q (w 0x216c2344871886a 0x2f242dc69f0ac2 0x1a842b0800b01ce 0xff41d348738d3e) (w 0x1d9a43ac3d907ae 0x110c233473f8e7e 0x21de18483268ecf 0xac243cc43308b5)) (q (w 0xbfc19a487b8c16 0x215e42b87e490fb 0xd6243fc225064d 0x4418c48818512) (w 0x89c00548838026 0xb0c0d48082910b 0x22261ca8580910f 0x21c6249887110a1))) (q (q (w 0x21cc2bf85ef0561 0x116a439c7e10f9e 0x10d41da88750926 0x1ccc3b1811908de) (w 0x18342fc83e10f1a 0x1f4c12581590562 0xc9c073835f0016 0x20ec42a87e70656)) (q (w 0x15ac3e7886510f6 0x4c000828310e6 0x2184046803700ea 0x54008810702a2) (w 0x60068035001e 0x52c05e849310f1 0x219441d87f901ce 0x54443080010f9e)))) (q (q (q (w 0xd400a8011020e 0x601d87d5001a 0x1f82399c6850dcd 0x21562eb85d510ae) (w 0x1f5242bc6c30dcd 0x4c007800110aa 0x1b92000c08d0076 0x215635e808d8c16)) (q (w 0x21961d786b90919 0x1bba000c8830001 0x100437748738d9e 0x15340d581e490f3) (w 0x185c2bf487b8a86 0xdc00087c69107 0x15f2000c0390f9a 0xb24041488b8aba))) (q (q (w 0xc3c186800a911b 0x224607a87c8911f 0x4c00883190f9d 0xa140fd82869127) (w 0x225e36983e8912b 0x21c442e48998da2 0x1f24079814b0faa 0x5401a8871867e)) (q (w 0x4083803b0022 0x1a7c23340019126 0xdc00087c69137 0x1f22000c0390f9a) (w 0x5dc438489d82fa 0x3c01a8893113a 0x22c01d8011002a 0x2232000c001020e)))))) (q (q (q (q (q (w 0x461ab83590352 0x1e4a01dc5090df9 0x22e3b483e10e86 0x3d43a1c44108cd) (w 0x147435b871890e3 0x20a449c723111b 0xd3244ec36b06da 0x1e341f0489f85fe)) (q (w 0x228e2b0857e9143 0x601b80010f8d 0x1bd201bc3af0921 0xe542be48a58d32) (w 0x22a61668284914f 0x601c80010f99 0xcda455c6870dcd 0x1a1c37e48ad8d5a))) (q (q (w 0x1b241a548af8d02 0x1c0433d86fe9163 0x1c0621a84748dff 0x22ce0d884d70a4d) (w 0x79e0f3807d03d9 0x225a0f6c69f0b4d 0x1bdc37986130c36 0xb441658354912f)) (q (w 0x5c245ac5e30c9a 0x1af437248b7835e 0xed42e783b09173 0xb9c20c865c9177) (w 0x22fe17c8314917b 0x230604f82c50105 0x1c5a461c38f08c9 0x3e423448c58d32)))) (q (q (q (w 0x18442af857c918f 0x232e17480829193 0x1192466c2270afd 0x111c24348cf8886) (w 0x145c2a148d18a2e 0x8bc1cf858091a7 0x235e1cd83e891ab 0x236623286d10da6)) (q (w 0x15741ca85c70b01 0x2376221846a91b7 0x236246fc39b08c9 0x1f0c3ae48d98d36) (w 0x1d7600180e10e5e 0x6ac470c09f0105 0x2396117828291c7 0x1d32473c0d70631))) (q (q (w 0xf84036878b0f86 0xcd23c5c40d0832 0x1a0437d48e985ee 0x8fc13148eb8d0e) (w 0x1b92477c5b311db 0x1ffa478c56f0d06 0x171c2d348f38c0a 0x23d62ae86b9075e)) (q (w 0x23de2e084130785 0xe82413c1db104d 0x15fc2c08401004e 0x235411788f98506) (w 0x15742e488cc91f7 0x23f617c8820919b 0xf0431183a90b55 0x1a0c2b748ff8cb6))))) (q (q (q (q (w 0xe642c049018dd2 0x241634c86ee9207 0x1e42483c23d0669 0x9aa39dc3e10e76) (w 0x175c33c4791842a 0x242e2e4857e9213 0x1294486c0470269 0x24461bb845e921f)) (q (w 0x244e250837d08bd 0x74c097491589de 0x16ec2ba49178946 0x1b3c3f4491986fa) (w 0x24762a8856c9237 0x14ea3c7c78f07c1 0xbfc409491f8826 0x248e2e2857e9243))) (q (q (w 0x5d2492c28d1001 0x4fc23541758362 0xca20d8c69b08ca 0x3d41b249278202) (w 0x1d4e3a9807a9253 0xcda495c5fd0dc9 0x1162496c1110d66 0xdf448e492f8d1a)) (q (w 0x434084880c923b 0x24ce17b83149263 0x24b249ac68508b1 0x13b422c493785fe) (w 0x155c2ac88009273 0x90c31288008aaf 0xdfc2ab85950b22 0x1641eb45598b6a)))) (q (q (q (w 0x125c1be845a9277 0x1a8c234493d886a 0x17a4339493f8656 0x250e2f786f49283) (w 0x1b9a3c9c79307c1 0x13124a2c6c309ea 0x251e235846d0882 0x16a3eec6b30fb9)) (q (w 0x4ee04c80230276 0x1a444a4c61b0ddd 0x1ad432085a09297 0x1d263e08748929b) (w 0x1e1a4a7c0590509 0x1cbc00147878f82 0x1af437e472f8f86 0x10ec281847292a3))) (q (q (w 0x254e0b281908877 0x122a4aac5e90545 0x25324abc1070a02 0x41c24549598aba) (w 0x239602888e492b7 0x168a4aec5d10af9 0x19724afc24d0c92 0x10d423b49618826)) (q (w 0x259633f845892c7 0x259e373868508ad 0x1c6e38e86910e35 0x152a38ec0bf062d) (w 0xbdc4104969884e 0x25b631186fa92d7 0x122a4b7c43508b1 0x114c2b84971823a))))))) (q (q (q (q (q (q (w 0xebc24344538d12 0x172c320867692e7 0x1904462894c92eb 0x1d5e3dd8756918b) (w 0x25de35c83af091d 0x123a4bcc6bd0dcd 0xc5a244c4890d2a 0x1ae441e448f81ba)) (q (w 0x25f631185aa92f7 0x25fe2ae86b90b55 0x212a229c45308ad 0x1a924c0c5110a1e) (w 0x147438f42038406 0x24be49783169307 0x1ed24c2c501090d 0xf8431b878d0f8a))) (q (q (w 0xdcc04083708f1b 0xc39a876c86e3 0x1e0c3d8437382ba 0x1cd6001855b0e82) (w 0x1ec621284b10a85 0x1a2c2b749878a3a 0x262e34c85a29313 0x99a443c09f110d)) (q (w 0x1cc4001498d847e 0xf8442487a28e63 0x1ea424c51307c3 0x263e3b287578eae) (w 0x11d249dc3af1275 0x16824c8c4350222 0x25524c9c6b9075e 0xb1c40e49558596)))) (q (q (q (w 0x213e02c884e903b 0x1372456c2ff1159 0x1ad44af49958886 0x1fd635887f492bf) (w 0x1fca4c8c4991321 0x1ab447447f38d66 0x15661bc8558932f 0xa3a0c7410005)) (q (w 0x1cf400147398e72 0x1cf63aa807a8007 0x1ea3a8c75100f5 0x1e7421f407b8eb2) (w 0x156e3d7855a887f 0x1d423aac7c30ef9 0x1f143d047518f86 0x1cc63e287308eb3))) (q (q (w 0x1e223bec7c51141 0x1f043af47898f82 0x1dd63e087748ebf 0x156a3cec7c10f3d) (w 0x1eec3dc455b8f82 0x1ce63dd87388f3f 0xa3d0c7ab0f51 0x1eac03d40038f56)) (q (w 0x1d2e3c1874a80f7 0x1da23a7c7830e9d 0x1e0c3b847698f06 0x1dee3c1877a8ee3) (w 0x26523a0c7830e81 0x1acc4c847838da6 0x156635885588f53 0x16a23d5c16f0015))))) (q (q (q (q (w 0xcda2d2c5a50d26 0x1a8c23547af85ee 0x1eee18683588f73 0x1a3a3e0c30f10b1) (w 0x5b428d47c38aa6 0xd5a28dc4430dbe 0x11aa3e2c6df0f56 0xbf439b48a18802)) (q (w 0x157c352499185f6 0x122c35c83b2932b 0x145c26e49998912 0x13724cdc6df02de) (w 0x1d6c3d6499d8dbe 0x51c13781488f5b 0xa0409e827e8293 0x9be34d8466827b))) (q (q (w 0x2ce0d680b30249 0x267e35a86470b41 0xa2c19a867b0695 0xcd24d0c2ff047a) (w 0x85c13549a38d5a 0x19420a8092934b 0xcd433e81f8934f 0x24c411d8209051a)) (q (w 0x10c3e889a105fe 0x4bc09a803d008e 0x26a606881c50fa3 0x16042bf84010741) (w 0x26b636486fc9357 0x140428e87e90d5a 0x41c45687e8935f 0x26bc2a384890e46)))) (q (q (q (w 0x1f6c3ef87e3075e 0x129449087d50fce 0x19724d8c4a30932 0x82413349b385c2) (w 0xb7432e42678476 0x26de11d8930936b 0xf417f83351342 0x133c1b949b98086)) (q (w 0x26e427789649377 0x12c409a812f0fbe 0x7144d489370fb6 0x124c3e987c901a2) (w 0x26a611e89b692cb 0xdfc02082150041 0x23da020c0db00d2 0xcd247bc047094e))) (q (q (w 0x1ab417f88ad1352 0x200e1038802936f 0x73c04984190a25 0x1d5c3d186370086) (w 0x17c3b7876b0f3e 0x133c148819302ba 0xb641a688b102a2 0x14ea02fc6c902ee)) (q (w 0x104c48783c508aa 0xf1625180470b82 0x16843b5c69f090d 0x21ac08c479f875e) (w 0x43402f486b82ba 0x22b437d86fd0212 0x204c49686ad0d92 0xf1202fc9a105fe)))))) (q (q (q (q (q (w 0x17c48d43c583a6 0x103442549bd8de6 0xc2c0758328937f 0x1c2434f85a09383) (w 0x24624e1c489091a 0x35c18b49c58c02 0x3f4075800a938f 0x19ec146834a9393)) (q (w 0xf402189b91262 0x268417f8917026a 0x2a48bc4a303a6 0x65c05c83090052) (w 0x2fc194832f0322 0x1fa439187df122e 0x17e1b189bd00be 0x41c3ef89af0911))) (q (q (w 0x1f440978917075e 0x1f240e280d11362 0x1f6c3f1805f12ca 0x1f9c3e7892d1026) (w 0xbfc1a287c70fae 0x35c40c405f8fa6 0x1f1c3e9805f0fa3 0x1ab4483405f8fae)) (q (w 0x25963138800922f 0xac24d7c43908b1 0x2aa4d8c2db00ca 0x1f524dcc4390212) (w 0x16b42e085a1075e 0x170413549bd8d72 0x74409a49cb808e 0x143442549cd8086)))) (q (q (q (w 0x15744de49cf8a0a 0x6dc26e49bd8fc2 0x1e241d649d1835e 0x18ac37d43ad8e7a) (w 0x1aac01d47898d52 0x105420489ce93a7 0x275e203854893ab 0x1e4a4ecc6c90f11)) (q (w 0x15c24edc4df09d6 0x18044b049dd86fa 0x15fa4f0c2dd13bf 0x193412885e303f6) (w 0x157447a85a1059e 0x1b244e949e3875e 0x279e10b856e93cb 0x27a630e861507d1))) (q (q (w 0x1bca4f5c2130631 0xa2415649ed86c6 0x1b4430a86f493df 0xe442e3857c93e3) (w 0x25761c8895c93e7 0x17c62f885530add 0x27d63ea83af0b55 0x1dba4fbc5ef0ddd)) (q (w 0x133c0ae82470eee 0x42408682bd03ee 0xd344ec86fd0df6 0xbfc45683351162) (w 0x25f23bbc6c90d5a 0x17c3e6497d8472 0x2296452858280bf 0x1bea4fcc3870e61))))) (q (q (q (q (w 0x1bf24fdc6c90c5e 0x27fe36489fd8a1a 0x280636481a10df9 0x280e21b84cb08b1) (w 0x28160e081a1025d 0x278e35c85c713c5 0x1dca503ca030a25 0xfd422d4a098e62)) (q (w 0x13ac29843f588b2 0xfb422f4531881a 0xd141974a0b87de 0x283e26f8534941b) (w 0x1cdc3a986290f1d 0x4c1344a118e62 0x81c1314a1384c6 0x285e0e5853a942b))) (q (q (w 0x152250cc20d0add 0x185c3774a1b8846 0x287e3118992943b 0x9aa510c0c51001) (w 0x2a511c03d043a 0x26a419b4a258ac2 0x8ec13149a9866a 0xf43c84a278412)) (q (w 0x28a651387370f23 0x1a9201bc6b9006d 0x12c42a34a2b888e 0x15742e3857e945b) (w 0x28662aa8a18945f 0x1bea518c19d0699 0x14745164a338c66 0x1e3c2aa8736945b)))) (q (q (q (w 0x18fc36b8714946b 0xbfc0868336946f 0x241e17f89069473 0x28ee15e82b704c5) (w 0x28f618284390d1d 0x66e0cd81a10a69 0x1a9251fc55313cd 0x1b9a520c44b0616)) (q (w 0x128c49c4a4389da 0x1064206884c9273 0x5fa426c65d0caa 0x25ba0dec153037a) (w 0x13943734a458932 0x3440e2890e948f 0x1dc63b887929493 0xd2c1a685df02ba))) (q (q (w 0x292e1a680a902bb 0x279a526c2cf04a1 0xb6c4984a4f8c16 0x294634f846885b7) (w 0x1602529c51d105d 0x165252ac39514a2 0x204a52bc6b1047e 0x295e2dc8a570d16)) (q (w 0x296618083030e61 0x296e10b82dd11dd 0x28fa52ec29f0409 0x1a1c37d45f98bf2) (w 0xf40668134947f 0x2986211854c94bf 0x119c531c02f0745 0x3d42334a6588ca)))))))) (q (q (q (q (q (q (q (w 0xf6a533c4b90d46 0xbac4654a69884a 0xc3c0b283569197 0xc64009813494d7) (w 0xb3c38b4a6d81a6 0x18143724a6f859a 0x29ce1cf800a94e3 0x220a53ac4bb08d1)) (q (w 0x14044cc4a778ba6 0x15742d34a79820e 0xc2c1848a7294f7 0x272a49fc32b127e) (w 0xeac52b4a7385ca 0x71e0e3812e94af 0x206a53ec6230e29 0x180432a481b85ee))) (q (q (w 0x21e401883a094ff 0x11d434289d29503 0x193a542c49d1507 0xb1633c866f058a) (w 0x11d2327c6890ae5 0x44424e892d0d1a 0x26fe20c89be950f 0x1a92544c397118d)) (q (w 0x1b1c4254a8b8ac6 0x1bfc36289ce951b 0x1192547c62b0f12 0x10d42394a918882) (w 0x2a363628a8c9527 0x49254ac0fb08cd 0x1b254bc14f015a 0x16423a6c7510e9a)))) (q (q (q (w 0x4822c8c7890d06 0x123424381b5015a 0x2a6620985388243 0x16042bf861d0741) (w 0x1a642bf4a9b8ac2 0xe8430e8a9d8dea 0x1bcc33386f4953f 0x2a861bb856c8ccf)) (q (w 0xc5c551c0bf08cd 0x9c0188282954b 0x18bc313884a954f 0x17cc35f86e49553) (w 0x11d608784748be7 0xc52555c8ab138d 0x33c18c49899312 0x2abe27a86ea955b))) (q (q (w 0x23aa558c1b50249 0x1e3a559c8130c56 0x1b9c37283fb09c2 0x15742b08254956b) (w 0x2ae607a846c956f 0x11da55dc10108cd 0xb341284abd8d1a 0x2b062768534957f)) (q (w 0x270a561c1d30946 0x1a3419c49c3875e 0x127c1d58ac588ee 0x2032563c6b10222) (w 0x24b2564c23d0476 0x1ccc49c4acb85ee 0x17ec372473389da 0x1a1437449398d7e))))) (q (q (q (q (w 0x1a2c2c946e988ae 0x1c5a2c9c813047e 0x190435a8715036e 0x14743928714959b) (w 0x25662e28958959f 0x264a00ac0150719 0xe362ae88f5149a 0x168a260c3af0981)) (q (w 0x264a568c63d0ac6 0x1bd2569c63d0ac6 0x17144454ad58c36 0xc54345857095af) (w 0x147435b848695b3 0x53c0d3814a95b7 0x1cbc3c2838895bb 0x154e2a98a348e5f))) (q (q (w 0x1e3c21f86c50d1d 0x138c2828534887f 0x116c344856c946b 0x1afc2fb86e495bf) (w 0x112c05784dc8bef 0x112e1148876815f 0x21de36c86b71455 0x28ae02384a70269)) (q (w 0x1ae42e783af0b51 0x186c30983e88b53 0x11042558a6495c3 0x2b8e117888494cb) (w 0x26e13f809b0505 0x1cf2572c4ab08cd 0x4d214ac78f052a 0x11b2573c0d3007e)))) (q (q (q (w 0x28aa574c0f50976 0x1641434aeb83a6 0xcf617f833c95db 0x2bbe2a885af0add) (w 0x27f635689fd0ea5 0xa8a578c5e70545 0x3bc0054af38592 0x188c2d24af588ce)) (q (w 0x2be620083a695ef 0xd5a441c22d1105 0x2bee36a830706be 0xa1a43fc30910fd) (w 0x17bc32c4afd845e 0x1aa431a86fa95ff 0x2c0e30288b89603 0xf52582c20f0e6d))) (q (q (w 0x11aa583c0510732 0x2c2646a80ff0d3e 0x9fe13f80250509 0x14ea584c39f1611) (w 0xcaa585c4f5039a 0x2c3622287f90d46 0x19041d8847f0e29 0xb844ef4b0f929a)) (q (w 0x2c46013827c93bf 0x11ca589c8b30921 0x2c5628489d30d0a 0xdee1bd83811001) (w 0x14ea1c0c4150a71 0x168a58bc41503aa 0x188258cc5650496 0x2b40054b1b8bc6)))))) (q (q (q (q (q (w 0x2c762328467005e 0x17604d805d0505 0x15f204dc5c914f5 0x17544724a7b8baa) (w 0x2c7e07f800a91cb 0xd62590c6930afd 0x141f387c515e6 0x5be0b7830f0012)) (q (w 0x149e0db84d30a4d 0x1f163eb84410fb5 0x4ba555c4ed1555 0x4940a64af3893e) (w 0x2b1a591c07d00a6 0x16d41e04ac7847e 0x12740e34b258826 0xe5423441c78222))) (q (q (w 0x2ca656e8124964f 0x2cae07b822b0655 0x2cb614382c104a9 0x98a597c4fb08b1) (w 0x29a2598c5b705ca 0x177439a4a69897a 0x1cd62b1899e8bbb 0x2b4a4cfc61715ad)) (q (w 0x11244cd4ad38b96 0x257630c895c9337 0x29724f9c55d13e5 0x15744914a5d861a) (w 0x2b3e35b8ace9247 0x2c1a19ec6ad0679 0x16c448e4ad78baa 0x198e3318b1a923b)))) (q (q (q (w 0x26e20b7c6df02dd 0x1b0452349b98606 0xe362e3838c948f 0x23ea462c6b51189) (w 0x72c4d348e591ca 0x17e12b805e91f7 0x2a6a4d3c6b51385 0x1a7c58e49c3800e)) (q (w 0x164e35885929537 0x1fc2543c6b3150d 0x2a7c1d247f18d66 0x2a7e3558b14874b) (w 0x2a124f0c5c113c1 0x1ad45874a858a12 0xbbc03f82f2960f 0xbce276897885df))) (q (q (w 0x2c3e36b86d907d1 0x2b9252ec56714b9 0x3144dc4b158882 0x2c6e3558a849373) (w 0x1bba58ec0d1165d 0x12ec5284b2f9236 0x15f2599c8a7072a 0x5a44ce4b358d3e)) (q (w 0x1b742f3835a966f 0x116c40185709673 0x2cee1ab87d29007 0x269259ec6ad0f5d) (w 0x22bc40949a58b7e 0x2d0636d87d2967f 0x2d0e28e84b30a8d 0x2d1630c861107d1))))) (q (q (q (q (w 0x82e10c820b0e6d 0x182410cc4f10dd5 0xd740ef8952968f 0x11244b84b4981ce) (w 0x1b7c0b4835692e3 0x2d36308857e9697 0x4ca3ddc6dd0f75 0xcb25a7c1d10086)) (q (w 0x5a40c94b518452 0x1eee14f87ba96a7 0x2cd25aac21f1321 0xffc3384b358ba2) (w 0xe7c3dc4b578cee 0x2d6e48d86f296b3 0xc5a4d7c0c5135d 0xb9431c4b5d9156))) (q (q (w 0x1ec39887bd1426 0x1c943f246398ea6 0x1b923dec7e90fbe 0x219c1964b5f8cf6) (w 0x2d8635e89d290cf 0x1bf25b1c6d50de5 0x9924abcb3d12ae 0xcca132c2bd056e)) (q (w 0xcd2199c33b0d02 0x29c19c433b8472 0x268e17f89a296cb 0x16aa5b3c23f0665) (w 0xd7c194476b8ed6 0x2dae1b086f696d3 0x29da5b6c6930409 0x8041284b6f845a)))) (q (q (q (w 0x7e62aa81f88403 0x8c42aac4450015 0x82c3c74b718452 0x2dce0e98a988417) (w 0x38e39c876101c5 0x13f630184fd0dd5 0x1baa3b0c4110cb9 0xc41d14b758c06)) (q (w 0x285e20c8a1696ef 0x14e2592c3ab1649 0x11b21f7c53507de 0x23d43f04b79872a) (w 0x2dee3f187db0faa 0xc525bec67b1255 0xe640054b7f8d02 0x18042de89e69703))) (q (q (w 0x15be2de856e9707 0x2cda5c1c67d1705 0x12b43f54b85888e 0x135626a86a4970f) (w 0x157457188e500b9 0x119c43c8a6291cb 0xbc2334a6388ca 0xd845b14b8988ca)) (q (w 0x2e3622389e89717 0x1a9436e86df07d1 0x2e1a5c7c55d0736 0x1acc3ec4b918882) (w 0xae442547d98d62 0x2e5632085a29727 0x84c5cbc2d904d5 0x2e6e2f788729733))))))) (q (q (q (q (q (q (w 0x13725cec1fb04a1 0x59c26e4b9f8172 0x1a642af839b07d2 0x17bc280857f0b0a) (w 0x2e8633d86e51532 0x2e8e39887a30a29 0x1faa5d2c6ad0fd1 0x229c4f48ba78886)) (q (w 0x1f6a5d4c5c70aba 0x1ac43f14bab8d66 0x2ea62568ba9175b 0x2ebe30d84210cdd) (w 0x1b925d8c7211439 0x15744538bb38bde 0x2e1a5dac67b0b8e 0x1f8c35787db0f8a))) (q (q (w 0x11aa5c3c44f176a 0x271a5dac3e90736 0x20825dbc7d70d02 0x2eee3e68bb98d02) (w 0x2ef632085cb0cdd 0x1f5402385c11731 0x2f060d9836e977f 0x151c056818d0209)) (q (w 0x2c544368b890de6 0x1b3c28e84410956 0x1904567418d8e46 0x2f164ae83e89787) (w 0x152a5e3c5610d49 0x235c5484bc98962 0x11243524bcb8956 0x69c04a81ea979b)))) (q (q (q (w 0x2dfa0d3c191032a 0x48423341eb8442 0x11042568121875e 0xc442908b9e979f) (w 0x15fc12589e9111e 0x1a94499820700ba 0xc4c2e4855d11aa 0x1f9c5e784410d9e)) (q (w 0x2e7e35381271776 0x2e7c0f5c1eb0fc1 0x49c1898bab0686 0x1f825cfcbad174a) (w 0x2e1e5c38bcf96fa 0x1741258ba10015 0x2eec09385c91612 0x1763ea84a703a6))) (q (q (w 0x1f2402e892b0fc1 0x24cc4048207019e 0x19ec3f28b870686 0x2eac22081270626) (w 0x2a02ec7df173e 0x148426e88770172 0x184446b824b0db2 0x2c2449185810b46)) (q (w 0x19042e684410aba 0x2e440f87e08173 0xc5406782070f92 0x1a04353805d062e) (w 0x1765d28bab1776 0x1b6405cc8d70b01 0x17602e8bac903f 0x11aa5c3c7210de5))))) (q (q (q (q (w 0x26525cfc4670792 0x1745db4ba18dae 0x2c7e0768b1e80bb 0x168a4c5c98b159d) (w 0x262a45dc5ab1176 0x9bc352498b8b9a 0x235400580b5015a 0x1f6c28e84ab10da)) (q (w 0x2f0205ac44f0f8a 0x1ef4567871b0db6 0x2d43f08b7d0fca 0x93412585990b3a) (w 0x1a9c24385291776 0xc4c093818d0fce 0x1f6c28e84ab10da 0x1f1435687e900ba))) (q (q (w 0x1f922cec44f0d66 0x20f44c587e116fa 0x6343f38bbb0b3a 0x1ab43f48313024e) (w 0x1acc3ed86a700ba 0x239400480b48b3b 0x113c3e28487075e 0x2f3c3ed84ab0a3a)) (q (w 0x167c2cd85970fca 0x121c3f3859d0c82 0x1f1428e818d0956 0x2eec35386b30fb6) (w 0xc4c093834300ba 0x17622786ad0fd2 0x1c5205ac6411315 0x2eda0c6c6cf0e46)))) (q (q (q (w 0x2bda02ecbad00ba 0x119a2cbc2390752 0x167627a859b9122 0x115a2cfc6ad0fb9) (w 0x1f7633f837d0942 0x1f72472c0550105 0x2e6c2b647dd89da 0x1f14257859c9317)) (q (w 0x167623784ed0fae 0x28e33780a30ce1 0xa52406c28d1019 0x5540ac81530e6e) (w 0x19ec340834d0696 0x3c4072800a852b 0x2e6e33d8a4295ef 0x21c25d5c4490015))) (q (q (w 0x1b9a438c7c9095e 0x4745c04bad8b3a 0x23d44d383d70496 0x172425a83af00b2) (w 0x1a042208aa491eb 0x2e124d3c6b30fb6 0x2e064f48aa58a42 0xe9443b80050621)) (q (w 0x270c4f486ed1702 0x24cc103857f0b02 0x1a043eb848f0f92 0x1acc3ed88f50626) (w 0x15742e4805d0f8e 0x2e945dd86b10fc6 0xe9425789a6874b 0x1acc3ed805d0f8e)))))) (q (q (q (q (q (w 0x1f6c33d8bac874b 0x23d602e87c70d66 0x2e061d289a78fce 0x19ec5c08a710f79) (w 0xe943f38ba50df2 0x2df43f343a583d6 0x19642908a7c94e3 0x81c2bf85ef13d2)) (q (w 0x1f342e482e116fe 0x2ea43ea8bb90826 0xe9435987db0d4e 0x1f8c2ae8ba50d9e) (w 0x6b41b74a7d8d62 0x137438c8b370916 0x2df63678521088e 0x257c5be89e910e5))) (q (q (w 0x1f245dc87cd0b92 0x157453e87d7091e 0x1f8c5d286810d4e 0xe9435987db0d62) (w 0x2b8443941eb83d6 0x190438a85210d03 0x1f8c35381eb0fca 0xe9435987db0d62)) (q (w 0x7ae4d38ba50d9e 0x269e36c85210e29 0x29f632488271685 0x2eea5a1c51d031a) (w 0x47c04182cd107a 0x1a6c36d848b100a 0x1f7c28e87150e36 0x1acc3ed83a503d6)))) (q (q (q (w 0x1743e386b10fc6 0x1f7c53e86a7174a 0x1acc3ed83a503d6 0x1743e386b10fc6) (w 0x2d0c5384a7d974a 0x1f6c1d281eb0fbe 0x1f1c35887e30d66 0x1f843538ba500ba)) (q (w 0x108c2a14a7194fa 0x2b3c4d386d707d2 0x1f9253ec51d0c82 0x7ac3ef8a7d14e2) (w 0x1ac43f18ba50d4e 0x7ae1d286b30fb6 0x29c638a847f0b41 0x29c43118aff10e5))) (q (q (w 0x2ee43e685c905c2 0x104c5d286a70d9e 0x12d43ea84b30fbe 0x1f1c35987db03d6) (w 0x1ac43f1855d00ba 0x2e6c3f34a71874a 0x1f7c25787d714e2 0x1acc3ed81eb0966)) (q (w 0x1f9a538c05d0f8e 0x16ec1be87dd1316 0x2e9433e8a710fc2 0x1f5425787d7074a) (w 0x7ac25987df096a 0x1743e386b30fb6 0x2c1c36787e68cfb 0x2e942ae85c511ea))))) (q (q (q (q (w 0x12d41d286b10fc6 0x1f6c0f584b30fbe 0x1f9402e87c70d66 0x1a043f348f58cfa) (w 0x269c47a87e10fba 0x1a9c33e87e50c82 0xe9435887e3174a 0x12d43ea84af0fae)) (q (w 0x1f6c0f584b30fbe 0x17602e87c70d66 0x7ae36c85210e3d 0x231a1d2c02d0015) (w 0x1bc0cb467d873e 0x1a06017858080df 0x2a3eec1650179 0x1d0a463c0ef0206))) (q (q (w 0x1b4454548f58202 0xca41d283269317 0x28c452543a590fe 0x292e57086f49463) (w 0x1e32538c69b088e 0x1f4a51dc6fb1476 0x2a2e1b08a7d93ca 0x1f9201dc6bd0075)) (q (w 0x13bc0e68b07923e 0x3dc0054b438fbe 0xd7c53e4b7d81ce 0xe84018892296ff) (w 0x14d24cfc99f0c2e 0x114c4894b818386 0x1c40cb445386fa 0x1b4c368807187d2)))) (q (q (q (w 0x235c20183a29227 0x1b4436989130362 0x2a4a0d8c0f5032e 0x137c3be49138a12) (w 0x1cf25d2c53507de 0xe025d4c1bf0392 0x17442bf41cb8396 0x185c39543818c2e)) (q (w 0x20825d6c6f50de6 0x15444ee4bb7915e 0x2c0431889ce93bb 0x2df41954bb98df6) (w 0x10f405384769777 0x374277892e887b 0x2f3e2828a0e9783 0x2cca5e8c3f70e5d))) (q (q (w 0xd7c1934b338ba2 0xe542e883d097a7 0xfbc3f6884a97ab 0x149e293835697af) (w 0x11325ecc6230dfd 0x10a41ec4bdb89b2 0x2f7e457831497bb 0x17b25f0c4951085)) (q (w 0x1a1c18a4be38abe 0x2f9e07c800a97cb 0xf5a5eec5d717b9 0x2fa602c83950baa) (w 0x174c19580f71355 0x12543eb4beb845a 0x2fbe3a3804897db 0xbd45f8ca150659))))))))) (q (q (q (q (q (q (q (q (w 0x1f725f9c23f1026 0x2c4c05e47dd8892 0x8a40058b138892 0x204a5fac32d0462) (w 0xb8c5094bf785ea 0x27743f04bf98eae 0x1f4a5fdc5b90fae 0x2ffe1ae8bfd9242)) (q (w 0x28525facbf717ea 0x8fc5ff832d05b2 0x1f342dc8bf50d2e 0x85c3f04bf58682) (w 0xecc5fa87cd17f6 0x4e409f83b7097e 0x2fd442887d497eb 0x142459f4bf58fc6))) (q (q (w 0x2fd63f18bf50f9a 0x9425fbc3870ae1 0xcd25ffc78d0566 0x1aec44f4c0194b2) (w 0x2f435287d302a2 0x8a400584490fba 0x290a44fc32d0462 0xd8c3e987e70d92)) (q (w 0x157444f4c0386ba 0x1a0c51d489f8d72 0x17e42b884eb09be 0xdf410b89e108a6) (w 0x227c3f08a3b8b7e 0x1f5c3ed87d51806 0x4e409f849310a2 0x227e5fa85870682)))) (q (q (q (w 0x30161a681510321 0xc6c18387d30d92 0x50c09f889f05ea 0x8e42d2489f8682) (w 0xea419a8c078c46 0x171c48988af0dfe 0x4545644c098a12 0x65a605c335066e)) (q (w 0x10140394c0d8052 0xdd403f81970dea 0xd641aa8c0f82c2 0x29f442a87e70daa) (w 0xcb4606823503fa 0x3024606c7e11806 0x30461838a7c9813 0x4fc249885d1812))) (q (q (w 0x12fc5fa83410286 0x227e3e6889f08de 0x1d8c3b28bf90e61 0xc0c0d086350232) (w 0x2cfc5b385930602 0x210231ac23f1026 0x7ec5264841860e 0x6425fac5a70b42)) (q (w 0x227c3ef4bf982d2 0x30262dc87d4913f 0x6a41ba4c138fc6 0x1bfc362878c982b) (w 0x30664b587ce982f 0x8c43f08bfb1475 0x2fee10387d71076 0xca260dc11d0fb9))))) (q (q (q (q (w 0xcbc24987d517f6 0x2fee07987d71806 0xca260ec2f30fcd 0x300c5fd88511822) (w 0x227c60c80f30fae 0x2da61838b68913f 0x1f325fdc30f1835 0xe8a44fc7df113e)) (q (w 0x23741f44c118056 0x1cac3098c111837 0x65c3798bad080a 0xd041b181b10dea) (w 0x6c607a84bb0286 0x27c434d86d31769 0x14245db4341975a 0x1f6a202c7db0f9e))) (q (q (w 0x12bc2024bb7895e 0xc411a4405913e 0xcbc1a083090f72 0x1f3211ac363124e) (w 0x3d40d88235080a 0x2d843f341b1913e 0x227c0d88235976e 0x2f043e441b18fbe)) (q (w 0x101624987d70f9e 0x36c0648ac91801 0x98c0528ac8913f 0x81c11482310016) (w 0x185c31a87e31246 0x10e456482608c6b 0xefc4918457040e 0x185c31a8c130776)))) (q (q (q (w 0x114a1ddc7d50fae 0xeec3f085bf042e 0x1f5c27782d90082 0x2c5c28683bb8faa) (w 0x124c09388430a76 0x11bc0e687d709de 0x1f545a184b50faa 0x1f5c2028493096a)) (q (w 0x2f821dfc1b10f92 0xefc3ed84058a12 0xefe0d887d70f92 0x1f9c3e484ef12f1) (w 0xefe0d883bf0fae 0x1f3231ac0dd1011 0x27121dfc7df077e 0x305c4e94927842e))) (q (q (w 0x8f454c8a3507de 0x142452b81cd11d2 0x295e3ea87db0f9e 0xee4546821d04c9) (w 0x72c29c83ef1816 0x2a7c4e988af0dfe 0xd043f085bf0fe6 0x124c0e6850916fe)) (q (w 0x1f542498a570fb6 0x6c43e48a5701f6 0x124c1df84af0976 0x1f6c01d87e68363) (w 0x1f341df84af0362 0x3945fd403b8fbe 0x278c5fa838081cb 0xebc35c85c70aba)))))) (q (q (q (q (q (w 0x996047853a8363 0x219445986a30a4d 0x188c3b5438192ee 0x1a1c45786fb0a02) (w 0x1ae419983370472 0x1bfc4be83348773 0xefe280869f115e 0xcb21f7cc190f99)) (q (w 0x39418385279066 0x25f61b180e581e6 0x25dc1dcc1070771 0x256c19b49e3875e) (w 0x1f4a4adc2f50d46 0x25f64be89ad935a 0x1f4c19687dd1065 0x2d9c4d182f5020e))) (q (q (w 0x1f8c52bc23f1026 0x8c45d54bb781e6 0x41c196848b0452 0x2edc35c88ad12b6) (w 0x25f428080e50fa6 0x1f5c60180f30076 0x25f610e8bf681cb 0x1b243e983071005)) (q (w 0x300c37e86830d0a 0x200e1be85bf0942 0x300c36a83b90701 0x1f544d683af0fae) (w 0x1f5c59f87e31006 0xea42ca48038fc2 0x8fc5b381070912 0x26b63f185510b66)))) (q (q (q (w 0x28ea5d5c5010fc2 0x278c3ea4a3b8942 0x14045d585871476 0xec07287e11006) (w 0x1f5c60e87d707de 0x200e34b895a81cb 0x2eb2072c0e50f99 0x256e1b189d30d76)) (q (w 0x1bd451dcae10e55 0x77400881690de6 0x3cc4ad8c0c9757 0x274c35d83071756) (w 0x1f6c1b189e50fa6 0x3963eb80e507de 0x1f240728c1d0fad 0x256e31a87ce81cb))) (q (q (w 0xfb40454bab8fae 0x23ac22b81190c62 0x204c5b3868d0606 0x2d0c58b83ba8117) (w 0x22c3f189e30faa 0x1f6c5d589790fce 0x734277853b146a 0x1f5c421850d0a02)) (q (w 0x39401d81270117 0xb8c01c80928777 0x1e4c52c875700ce 0x18c43b187650ed2) (w 0xc0c37d8b010232 0x1414286852d0d0e 0x1f8c59f881316ce 0xeec25087d50362))))) (q (q (q (q (w 0x25e43f381270fb6 0x3943eb84ef039a 0xe607287d7080a 0x1f4c083835f0701) (w 0x1f8c35d86c9066e 0xe0659f86fd115e 0xe0428089e31359 0x1f6c04584a10faa)) (q (w 0x13bc4bc87e7024e 0x39401d8bab0fae 0x1f5c20280390fc2 0x28fc19a403981ca) (w 0xe601c87cc8117 0x23a448985970dfd 0x289c4fc857481cb 0xe062de82170c02))) (q (q (w 0x247a1ddc30f1029 0x91454644058942 0x165e17b868f132e 0x1da621a84390231) (w 0x1bfc37e86c71551 0x2aa454686fa902b 0x1fde21987f6935b 0x1612072c49501c9)) (q (w 0x25ac3e643998732 0x2fcc1af87d293f3 0x1f3a5a1c2d91242 0xec4fc8441152a) (w 0xc0c5644a958072 0x21941d783b8976f 0x2f0627a89788773 0x2fce19b8a7912a1)))) (q (q (q (w 0x1e343df840f0eb5 0x28ea5fbc9bf0c6e 0x119c37986f50886 0x2dfc07d86d51477) (w 0x1f6c3e789e50fa6 0x2a544fc80390076 0xaf42c78bf68073 0x1f9c5b087da8077)) (q (w 0xe654a803916c3 0x204a53cca790df9 0xe43ef4a959156 0x169435c83b08073) (w 0x52c02c899897ef 0xcfc0738449023a 0x271611089c497f7 0x63a5fcc36117f1))) (q (q (w 0x2c4c459800b0056 0x270c34f86a10922 0x22ce590857f0b0a 0x202410380dd0f92) (w 0xecc30b85d31266 0x18ac32d4c018b0e 0x1f9420985b505c2 0x81c4994c019802)) (q (w 0x302e3f189231807 0x2bfc2bf4c0d8c2e 0x24cc41e82070c46 0x157435c89970472) (w 0x1f8c20982e10b92 0x4e46008c0d0fca 0x4e625a813f0286 0xa0c0a081371165))))))) (q (q (q (q (q (q (w 0x81c3e489970472 0x202449980bf01ba 0x4e425a85870766 0x185c60585d30c2e) (w 0x91c2988a8e826f 0x46403c80750a1a 0xc39c87790eca 0x24cc06f80cb041e)) (q (w 0x1f944cb8b3d1012 0x124c12b8127026e 0x884499413788de 0x4dc09fc7e10273) (w 0x1f8a09bc4b50faa 0x244c37f85318b1e 0x39628480e5132e 0x244c37f85cf0a61))) (q (q (w 0x214428480e5132e 0xe42498137097e 0x83c10f875c826f 0x4de09b87d68a63) (w 0x66c4fe86c513b5 0x1d9408c807900ea 0x1d63a087390e62 0x1bec3b282bd0ead)) (q (w 0x1fe419740798ed2 0x1d761b180f31382 0x29dc4e186a11775 0xcda3b4c22d0ba6) (w 0x1a34342833500f2 0x1da43f0837d08ae 0x101458b850d0fca 0x1f240e684ef1086)))) (q (q (q (w 0x1f5443087cf0eba 0x124c01c8127096a 0x2f843e44079826e 0x21843e785090eba) (w 0xe403c84bf10a2 0xc2c3fc4079826e 0x21fc5be832f0652 0x1da641d832a826f)) (q (w 0x1f5a459c33f026d 0x9044c7407980f2 0xc5a4c7c0750232 0x2c5c5bd40cb8196) (w 0x66c03a898f0486 0x265c49780df0472 0x1d617b80cb167a 0x1a6c34886bb12ad))) (q (q (w 0x2e024abc13f175a 0x1e44ab498f8a1a 0x27f631586fe92af 0x1bf405484cf10d5) (w 0xbdc59e834d13fe 0x27143f2486b8d92 0x173c2e687e10faa 0x1bfc2c787e30b92)) (q (w 0x142407289971226 0x255c3ed80e5892a 0x1d2489c7cf0072 0x21aa03ac0e50272) (w 0xd843e986c913a6 0x1d603a84ef0f92 0x1f4a072cbab0f91 0x2eac072836110d6))))) (q (q (q (q (w 0xe40938075092a 0xa0a03ac7cf1226 0x1f543f280590bae 0x141429d89d5137e) (w 0x36c22f40e58a1a 0x1d8c3be8731070a 0x39411c833d0232 0x554145828d0522)) (q (w 0xbfc093834d1162 0x1bf4284850d0a0a 0x1fe427786c9039a 0x140428487db17f6) (w 0x396364833f0dfa 0x1f8c2eb87890fc9 0x24a2d4c5a90506 0x1d5c034800105be))) (q (q (w 0x4643b187650e62 0x1fe42d48239067a 0x1404296862317f6 0x1bec0aa828b051a) (w 0xd3445889ff0dfa 0x1b240e6833f024e 0x1f5402c87db05fe 0x1f4c07284950942)) (q (w 0x1d7409b87c906be 0x1e401c8075067e 0x1e62ae888280eb 0x26ca03ac0750fad) (w 0x16ec4ef40e58826 0x1b1415e8bd6867b 0x23a44e986ff0396 0x218409b41cb839a)))) (q (q (q (w 0x2fc197452d8f9e 0x1d9608e87f88b53 0x1f8a327c64f08ad 0x220e33b886b8b9a) (w 0x1d63eb80751839 0xd043f0822117bd 0x1f6c28487c901ea 0x72a489c075095e)) (q (w 0x72e3d781170a12 0x72c3e48a8b1225 0x12bc3ed84bb0faa 0x2022489c0750926) (w 0x28ea4abc4411546 0x1f2407a826f1516 0x14e4362803a9367 0x274c54f86ff0fda))) (q (q (w 0x45c4d981cd11d2 0x255c3ed85090f5e 0x1d201dc91300ea 0x22fa4abc91312ae) (w 0x1f844d9c7d30442 0x9bc51d839506c2 0x3d63e480f51572 0x57c27980670301)) (q (w 0x1cdc3a9876d0f1e 0x20240f880d90e62 0x1b1436382bd17be 0x274c37f8115022e) (w 0x7344f288e9167a 0x142424d87d501ea 0x244c01d89570fb6 0x173403c403b80ea)))))) (q (q (q (q (q (w 0x1e645083e880cf 0x4da07ac03b0f9d 0x1f6c3e7833f16fe 0xec03a8039095e) (w 0x4de07d87428077 0x4dc5b48a7d0fb5 0xec07a80fb067e 0x166a01dc0750072)) (q (w 0xec11a87e71782 0xec5b080750882 0x1d625787428077 0x17243f140f581f6) (w 0x16020c0c3ab026f 0xec3ef42358b92 0x13419d82828077 0x39c195433b8456))) (q (q (w 0x18ac2c847438616 0x265c2c586fa8b23 0x162e35e82f70d1e 0x2cc201dc03b0fd1) (w 0x3e442d476d847e 0x45c28584789227 0x236c5b8846888f3 0xbf40654957872a)) (q (w 0x128c06b892e8197 0xec3e387df0fae 0x1bec3188246925f 0x239a4e2c6c5066a) (w 0xd845d687e10442 0x1b5449784ef0f92 0x1f7c3eb87d10fa6 0x1f9a497c03b0f8e)))) (q (q (q (w 0xec3ef87c71556 0xaaa497c7d7125e 0x143455449e5852e 0xb5c29586589477) (w 0xb5e55489ad102a 0x29f6275840d0a75 0x239e4e38b5511cd 0xa02545c03d0269)) (q (w 0xcd409a8239006a 0x2a7e27d8978951f 0x28ee37d8a3b0df9 0x1f1a3a5c74b0f35) (w 0x174c54e479b8076 0x69a54ec617045a 0x24bc3e74aa3906e 0x250630989409557))) (q (q (w 0x269255cc5cb1325 0x267c3f089a585b2 0x26641d9869b15aa 0x140428487db0912) (w 0x10544d44489876e 0x41c2448539115e 0x2bac263813301aa 0x128c01d83b7008e)) (q (w 0x1b14519441583a6 0x1e5c3ca877d0ea2 0xfc41584489883a 0x295c5bd479587e6) (w 0x10c05f82610472 0x15ac3ca8489139a 0x2aac20a8bcf0ca2 0x14243ed853b131e))))) (q (q (q (q (w 0x1e6c25181d30a6a 0xfb41f8864e8f2b 0xebc0f68036933f 0x16cc11c87e30d72) (w 0x9ac13081070b5a 0x267c2448043169e 0x2f3c32887950fc2 0x14ec4c784150faa)) (q (w 0x14d428487db0a02 0xb643cd84a303a6 0x1a643698bc4806f 0x1e5a0f6cbad13e2) (w 0x1bf420e86c5174a 0x2ae43f1441d8a72 0x1aec37d8bb90c46 0x14e628487db0d32))) (q (q (w 0x1bec14882bb139d 0x1f4c0a886c9069e 0x1bd45708b8509ba 0x14243ed8a710a72) (w 0x1f54328841d0a02 0x1aec4b685a2883b 0x17bc37a86990d22 0x16cc11c85730fc6)) (q (w 0x9ac13085530b5a 0x10c06a80c508aa 0x1f8420e82e3139a 0x1f5401b84eb03da) (w 0x74c2518bcf082a 0x16fc22940378f36 0xde01b87cc83db 0xb8e05f883b0659)))) (q (q (q (w 0xdf4196822d0fc1 0x1a1422c8457017e 0x262c3fb87e0882b 0x2ee43f180670d72) (w 0x2e1456a83e9082a 0x1f6c28086d5060e 0x1a340ae44158a12 0x26bc1be84570c9e)) (q (w 0x2ee43f180670fc2 0x102420a87d30d92 0x263c29a853b162e 0x5dc2518aab179e) (w 0x19e3cd81d3006e 0xc1c3ee87f90659 0xaa42ed89248813 0x1f4c36486fb0562))) (q (q (w 0x35406281070812 0x22409a8133017e 0x128c244808f0122 0x20dc1ac408983a6) (w 0xcb41f482751282 0xc1c5c28b690812 0xadc40640918daa 0x1b2437d82b1055e)) (q (w 0x35406280910fa6 0xfcc1f88a0b017e 0x175c04483eb081e 0x142420387d50fb6) (w 0x263c29a853b0a02 0x1944251803b179e 0xdc555806703a6 0x17bc2b940678f36)))))))) (q (q (q (q (q (q (q (w 0x1f8435d86830dea 0x2fc5514089953a 0x292a048c107025e 0x266213ac6d5170a) (w 0x14043ed8a710122 0x131c04486fd13a6 0x74c25183b706fa 0x2d4a044ca9d0fc2)) (q (w 0xdd460a807d00e6 0xd6419682c901fa 0x5bc0b487f915f6 0x1bd43e98ae1060e) (w 0x24635d86c915aa 0xa441468a210269 0xac41558063010e 0x28f417f815c81fb))) (q (q (w 0x3f42ed878d0aa2 0x1dc16f82750fa6 0x140428687db083a 0x22437e89d30df6) (w 0x19440bb84a30076 0x137c275879b03a6 0x19c0488a9d0fc2 0x28ea01bcaab006e)) (q (w 0x1aec3e985ef01fa 0x29f44f68b8b0dee 0xb840e984a3179e 0x1e6c01b872b0fca) (w 0x28ec24440379556 0xfe40328067877a 0x4d45e7898f0a76 0x128c0c2845f126a)))) (q (q (q (w 0x1e6c044c0d103a6 0xde01b87c909de 0x19a048c00f0e99 0x4d422f89351416) (w 0x128c29d8bcf0946 0x3f620c853a80cf 0x19a132c2650269 0x19e0e984a3131e)) (q (w 0x13bc04442a984ca 0xabe1b187c90113 0x1f7c55580370f36 0x144c3d08778806f) (w 0xde01b8c1c856f 0x1ea216fc0d51515 0x113c01b43f18a12 0x1be43cd40378df2))) (q (q (w 0x10564e487c8881f 0x2f4a1d0c02b0741 0x27340334453860e 0x10743e440678946) (w 0x1b54379872b1456 0x13bc25189cd03a6 0x283405f806709d6 0x81c17987e704ae)) (q (w 0xdc20786f90076 0x1f943648a3a8913 0x79c515841d0fa6 0x137c275848900be) (w 0x283405f89cd00ce 0x74c12b84a3040e 0xbcc207803b0fce 0xabc37c844f006e))))) (q (q (q (q (w 0x19e20782f30fce 0xaa20f3c089081d 0x1f4a154c4a303a6 0x1f944e2827505fe) (w 0x1bec28086270c66 0x1dcc3c786c50dfa 0x42400987310e6e 0x137c275812f026a)) (q (w 0x7bc1f887db0552 0x74c25187c91392 0xbcc20780670fce 0xabc0f380bf006e) (w 0x4e179840f0fce 0x2f3c0f8810906e5 0x28e419b8335069a 0x1f4c00686c90112))) (q (q (w 0xbd40e984a31076 0x4c207832d060e 0x1f9c1578037040e 0x24bc3e782f3081e) (w 0x228a009c6f9089e 0x4c3ef40378452 0x19e0e787528027 0x16a2044c7f90f99)) (q (w 0x241453b41e7840e 0x16e43e641f18c2e 0x2df42b08bea84eb 0xaa6116832b0fca) (w 0x225a157c5d710c5 0x1b243e982f386be 0xe0c22b43f18e4e 0x21a4419440f89f2)))) (q (q (q (w 0x15f220ec35f08a6 0x1c9c2e98617120a 0x131e1708a7e8913 0xa9648e82a50ae1) (w 0x232c413811f0299 0x12f414182870582 0xb12275c5d700b2 0x8ac57c83a707ca)) (q (w 0x1c9c53483b509d6 0x12f42eb8425055e 0x2cb455342af80b2 0x7c639381f0858b) (w 0x53a275c6b90f3d 0x2aa229cc1df01e6 0x5640cf84170816 0x1bec1a686fd0cba))) (q (q (w 0x2b8437745718d92 0x1544152834a8b53 0x8b40f842a586fa 0x18ce53580888bb7) (w 0x4ca1d3c879074d 0x2122327c1cf008a 0x43431884f709ca 0x2d9c37d86e70222)) (q (w 0x4c29486bd167e 0x13fc52285128d23 0x1b4e023826889ff 0x1bde1a581f7048d) (w 0x1bec4a884cf0f19 0xbfc35e8907069a 0x105c2058a108e9b 0x180448c865d043a)))))) (q (q (q (q (q (w 0x8ec50084cf0152 0x22b41a686fb0dfa 0xbfc36482e51346 0x1e5634589a8843b) (w 0x11cc1fa850f09fd 0x1fc2239c4350932 0x183c2fd823d1302 0xb6445c82690c9e)) (q (w 0x200227fc111008e 0x17042b880410c0e 0x10636486fb0c4e 0xfcc024874b0835) (w 0xac4135865d00d2 0xb642de86011362 0xbdc4e343f3842e 0x19e0e080668c9f))) (q (q (w 0x15b406280d50aa5 0x12941be85bb15be 0x714068812e81ab 0x14e602c85388e97) (w 0x15b40868455025d 0x1e6e58187e48f2f 0xcda25ec4bd0a71 0x1e6c3f3453994b2)) (q (w 0x2bdc038800a8f3f 0x1bd2038c299053a 0x1ac0c1429d93d2 0x1a2422e418389f2) (w 0x80616382008d13 0x269a3d0c4031821 0x1adc0f547dd8d6e 0x1fc602e88e883d7)))) (q (q (q (w 0x2e1a3d7c05d0f5d 0xcfc59547f78d9e 0x15e02b8bdc901b 0x8d2424c4bb1511) (w 0x12d449d42358aba 0x2d635b80b490c7 0x225a3aec33f0eb9 0x21c04848698e4e)) (q (w 0x2463548590810f 0x11e20e8c1d104c9 0x1ab44f142658d66 0xa962d882a488f3) (w 0x218a19dc33f0675 0x16c44ee45918b9e 0x3f60ea80fc90c7 0x26ea1c0c2dd0701))) (q (q (w 0xd3406f81f3033e 0x206445f86fd0696 0x32c3e986c905f2 0x14b629687c69033) (w 0x17e44f248a38f9a 0x26b22fcc601042e 0x2962474c4e709f2 0x1174254868f06fe)) (q (w 0x10dc2878a030ab6 0x1d4c54689ad07be 0xab21bfc73d0f3a 0xf74303806b052e) (w 0x1e042fc837e87bb 0x23a41ee881500f6 0xd1c294807b0f02 0x18bc11e808a86ff))))) (q (q (q (q (w 0xdfe513837e8117 0x16044f4816f1065 0xf7e2ae835f1116 0x10d41ef837708b9) (w 0x1f543f081b10fb6 0xdfc2d685c10b7a 0xd7c3e388b30df2 0x1d4c44f88e90fc6)) (q (w 0xd642f789ee8363 0x1b540be81510dea 0x81c4a189b082fb 0x1940be80bf065a) (w 0xd7c18386d50392 0x674457833686ff 0x44c055419f833e 0x1952089c3030872))) (q (q (w 0x68a1efca2712ca 0x26f20d1c511022e 0x17bc45a83df0b7a 0x60c03484e70dea) (w 0x1be40be811302fe 0x20ca089c6d50ca2 0x60e35c855d179a 0x249c1c08bef04d5)) (q (w 0x81c0c187e10b7a 0x2fc06480db065a 0x67c0d187db0226 0x4c1bf81b1037e) (w 0x1f8c17283070daa 0xd7c451808b1566 0x18d4328879f0f9e 0x14a410e83f28227)))) (q (q (q (w 0x67e08987d30026 0x2604474838508bd 0x6e404180851592 0x2dec1698471104e) (w 0xbfc328804105de 0x41c11d823904ae 0x188c37e85011402 0x67a020c6c90df6)) (q (w 0xdc400980410b7a 0x245c55987c70df2 0xa2445680a91346 0x5640a8834b0bc2) (w 0xb9437d82ff069a 0x10608987d30d92 0x24c30382591361 0x2b243a087930822))) (q (q (w 0x10406d817b02f2 0x280405485e102b2 0xd2c1a686fb0476 0xbfc17289a3115a) (w 0x10608987d30d92 0x1a427c80db0309 0x1dd4398877d1752 0x17840ac82470ee6)) (q (w 0x276437d81f70152 0x22b41a5834d13f6 0xbfc36480411346 0x268a020c1130fa6) (w 0x44e17f86c90dee 0x1cfc1a680a90231 0x27ec0898a010ef2 0x5e617f86c9115a))))))) (q (q (q (q (q (q (w 0xcb40c88029181d 0x1b5418380f3032e 0x7f4578402986c2 0x1bd45fc832d00e2) (w 0x2d24079802906aa 0xd840ef86d5060e 0xa63e387c91832 0xa2038c687066d)) (q (w 0x4c328879f0df2 0x3cc60240298082 0x1b240ef8c1906c6 0x1f4c3e387c905fe) (w 0x104328879f0026 0x2fe414e40298052 0xc5c11080bf0fc2 0xbdc1b086d51266))) (q (q (w 0x1f240ef83611146 0x19443cf80130f8e 0x1f3a0bdc0290082 0x1f243e6875d1032) (w 0x104014817b0f8e 0x1012014c6510f3e 0xa2020c4ef039a 0x19443cf40298d5a)) (q (w 0x67e34089aa82f7 0x29ca05dc0bb17b5 0x12c43b541a3842e 0x1e9c23941b1875e) (w 0x19c3ab83ad0eb2 0xd640d783750566 0x68c0e081cf06aa 0x27243f0812f03fa)))) (q (q (q (w 0x114c5b48833017e 0x1b8437c83070daa 0x95c1a289c11566 0x1d2c3e48363024e) (w 0x5ec01484990222 0x6e645687d280cf 0x14a4014811100ce 0x11e41df83b880cf)) (q (w 0x29243ea83af0962 0x2acc3f186b90052 0x7ec0d189f4837f 0x272445a87e10aca) (w 0x114c5b486f50306 0x1ae432883070daa 0x272a0c1c7c906c6 0x6c43ea890f03ce))) (q (q (w 0x1bec11c85010c46 0x1b240dd89a30dfa 0xd8c0c187d300be 0x1f6c35c81bf0f92) (w 0xd1455987e300ce 0x1b8409386f9089e 0xa4172825702f6 0x1ab4009405f8d5a)) (q (w 0x24b202fc05f00cf 0xcba0c1c6ad147e 0x21fc4e089c90112 0x18ac0c141a38f9a) (w 0x1f4a0d8c0290fc6 0x6c43ed41bf93b2 0x44424c874a8363 0x1f820f3c0290383))))) (q (q (q (q (w 0xec42d285c9127a 0x11da10ec7db0faa 0x8742e785a50752 0x1ab405f89c90496) (w 0x1f6c08884350932 0xb24578421d8f92 0x8940b28a6b06b2 0x22d410e832d0ff2)) (q (w 0x1be418386d50dea 0x6e43e483630ca2 0x1f6c08881b103ce 0xa402f87cd02f6) (w 0x281c1fa83e08363 0x1bfc34286c50d8e 0x14a43a5810d0f12 0x34431586ad0026))) (q (q (w 0x24a0dcc7e30052 0x1d5c030841105ce 0x1e8c3d387370efa 0x90c12285130f4a) (w 0xcd408681090256 0x1a1c36286c7066e 0x4c29487890dfe 0x18ac0d8846f0d5a)) (q (w 0x11bc0dc8029038a 0x20d2030c7e30362 0x2e144f4412b8b5e 0x1bfc09585010fc2) (w 0xb842f787c90c56 0x1f8c0d886d50dea 0x5ec03087c906c6 0x12a030c7e3037e)))) (q (q (q (w 0x281c06a87a50e92 0x1ac03488151406 0x14a402f817d00ca 0x6c423786ad0026) (w 0x4340bd835f060e 0x71406881350e96 0x1b5437a85ef0052 0x15fa06ac17b06be)) (q (w 0x17241168841171a 0x1bfa095c6b90aba 0xee4280869f143e 0x12943ea85cf08f2) (w 0x4ac3f080d50926 0x17c3e6817b05c2 0xa403081b10d5a 0x56415b811281ab))) (q (q (w 0x28e41a689fb0dfa 0x3543e982ff0d92 0x4c294802900be 0x161c0d8846f0d5a) (w 0xffc2a240d580c2 0x2974242847d0c3e 0x159412588410b56 0xc1c35c832d1392)) (q (w 0xd8c36a86f50256 0x1fe419189528257 0x1022095c3630256 0x7840088837030e) (w 0x1b5437a88b50256 0x463e48363060e 0x68c00887770fa5 0x18406a87c906c6)))))) (q (q (q (q (q (w 0x1f3435680130362 0xa4093817b00be 0x25da008c6f90ca2 0x27ac3e6405f8962) (w 0x193c3e740618f9e 0x46008802901ab 0xa642a82a90fc1 0x21543f08b490a4d)) (q (w 0xd743e380f3060e 0x1f3c0098a9f0f92 0x4422780288257 0x1f842e9833a82f7) (w 0x12f40bd88551076 0x2a7c3e489210f9a 0x1f3c00887e50026 0x4ac3e982ff0f8e))) (q (q (w 0x13dc49c874c82f7 0x1af4008817d8dce 0xcec41d8028830f 0x61c3e685cd097a) (w 0x5ec3f18a9f0f92 0x443f28013089e 0x1f4c17f87c70f9e 0x24840be40298256)) (q (w 0x4ac3e9802910a6 0x1f1c3e780110d7a 0x1f8415287d48053 0x24843e685db055e) (w 0x1f1c37c844f0b0e 0xd7c3e982ff07e2 0x4c00887e510d2 0x36c0e481848257)))) (q (q (q (w 0x13e403587370eb6 0x18dc3c687b70f7e 0x8ec2f0815502b2 0xd3437d86fd0342) (w 0x22b44d189a11162 0x1efa0bdc2ff0022 0x178408986370ef6 0x268c45886fb057a)) (q (w 0xfc40bd817d85fe 0xd7c3e983630f92 0x4c00887e510d2 0x2484429812a82f7) (w 0x21a41af87d302f6 0x1f9400980290fce 0xa63e387cf0022 0x88c1c380010041))) (q (q (w 0x1cc403d80db00d2 0x22b408987730ef2 0xbfc458828d0516 0x8635680288003) (w 0xa63f287270b51 0x12bc25c859f0071 0x1a8c19440398df2 0x1ee080836308ce)) (q (w 0x15d413583bd0cb9 0x20ca095c601042e 0x21543f0893f105a 0x1be4356803b0972) (w 0xc4c01087d701f6 0x2c34233417b8f8e 0x16f409583f2830f 0x20cc3f0802905b2))))) (q (w 0x1a8c586832b0f9a 0x1f24416846704de 0x5ec3f3807b0ece 0x1ab401d85290972) (w 0x1be43e387d701f6 0x14c3130042 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576118589960289518913667880689682),(1,222653386473476),(8,8523751509),(9,123153826103381),(10,11953940565911115702281),(16,69824693043224),(20,101167217500184),(27,1062977070777671843),(28,977398228403298431),(29,139653010366582),(32,508960089911664669),(43,8892303531561723437201),(46,974901),(47,8523409194030191943830),(48,12080971796),(51,15033426005),(55,7564011834922329342097),(56,8255356950),(58,118211795427476),(60,8744810653112195498132),(67,2804112281281264459785),(68,99516876472360),(69,572022031445778473),(70,8389607525),(72,572019282063188038),(77,9076838541686392299686),(81,9445818464107210014865),(87,1126021967331369107),(89,14362566807),(90,77077913371531361301897382),(92,70730720768154582065520804),(93,117661972979867),(101,5704687635),(106,12080291865),(113,25389360826428660365017092),(114,508966138500882505),(122,118211795656857),(126,508960090381549585),(137,10847257528572945219624),(144,609136322764451670959702220952),(149,4169432590549841739817),(155,128108473950310),(156,827445),(157,92369782481033),(158,70124191552762045392953493),(159,1867829),(164,65288230010875998232559764),(174,2474723869777703116789720767758354),(183,120409141239955),(186,1004422576154566802),(188,314472437459588796488341585944),(190,38387896309804796953976872),(192,8597214155577890512967),(193,69826371051545),(195,7969952807730374058132),(198,9408979023553500029150),(205,436899747295649815),(207,70126147164364328548991125),(209,846777897163399208),(211,67706782581340762669244564),(216,963869834583351381),(222,3394466638984948949012),(224,47834460299289),(227,436896994557108244),(229,314472436869229936285548191773),(232,3579082729845560606737),(245,1148548761561784510),(246,250093207781369743351019282468),(248,9335137994716411666596),(252,3726467505962992566307),(256,11476992167),(257,9224480046622017118371),(261,32039854976023652339064850),(268,68726725288013),(282,1040457421158686884),(306,436897548205604895),(307,57177356394504),(311,138003206545556),(314,92366024007753),(319,8560118009301034123397),(330,35968347304365493458173956),(338,36876037982435670504202290),(354,4706088540011644592320335716614277),(363,21103888037225863834170734520643600400),(365,14811038575400266766671876),(367,3247009785483343634437),(369,846776246754902037),(377,1153060609002528949),(409,311318),(414,62129185759305),(416,76776124629477723892842644),(441,27202085455049552476389380),(445,32040260867454665727688722),(454,8523427204579470934178),(460,8707908163812029923461),(464,954875284611965069),(466,6936804533563976654994),(467,77380587633862829611196548),(476,69823436044574059461075062),(477,9224480046622621261971),(482,4169401056556357066777),(494,737846418409550579635088277533),(503,1474728),(504,9335137992514435276923),(519,3726638666391285768221),(522,99516675170332),(526,9335083928428387672217),(541,4353868500592994476102),(542,4353827965996116385811),(543,544517586435451098012144985773925164531730),(549,1031427681110368419),(553,1139513522411446436),(560,8560320693827207323812),(570,35666780062882019517128729),(580,9335137994716411887785),(583,46732801359901),(608,69823731201487537580859544),(611,62129789796453),(618,9076816020391130185906),(629,71939646596774211337511113),(638,68727060668445),(639,314474552747668678918537551897),(653,1013430326977323167),(659,8449455562006669197458),(662,103365434834968),(664,25389397733427606867582994),(668,216061953884164),(681,3726688208735562776580),(682,117112149655684),(683,3800475185030400983044),(684,279805582039147798201369141266),(695,4169450604950028886052),(696,21103888037225864092335062515854999581),(709,4686036009553746346037),(712,8523364146487770816665),(713,60480119693353),(715,2576158204646489279838279870693392),(717,972894631594500124),(718,968358040913584221),(719,17047404663),(722,1071984270166769830),(724,1153060609606951130),(749,9335137994716411764905),(750,32946992170704072603746308),(760,508965588745101348),(761,8389533803),(763,8389484645),(793,619027450555939876697346908200),(794,5704687645),(796,171520758116787424712685496241919466029072),(807,5704687641),(817,1135038513643356337),(819,1139548160853352636),(830,8449581680390569140357),(836,445906946349367316),(840,38388006990264290267963417),(873,3837251556495415623705),(884,4612172457770585071684),(895,8523726942),(896,4353854988144777797654),(909,1153061708313116862),(910,9999654962),(919,25390246441303525124358148),(920,216056316706820),(921,563003285439717396),(922,1148547113166889158),(923,218255339962372),(924,220454363217924),(925,220459195646028),(926,217706389553168),(928,224852409729028),(929,828761848245592211),(932,3252489),(933,396363498399146006),(935,3350797),(936,213858098855952),(937,215507366297616),(938,3186987),(939,220455168622608),(943,3252501),(944,4169450606597887098897),(946,7932915196147468017815),(947,120411020501140),(948,828761848245551236),(950,62129319518244),(952,155588009607244),(958,216061149134924),(959,3219755),(961,1139532766214004890),(963,3252549),(964,69827176570983),(965,279806488991789448598548226052),(966,33854018603831622046941230),(967,217710416576588),(968,468400752277266437),(969,224307486343244),(970,4353877480300230082564),(971,17946687563788654107643620980898914329),(973,16107167869),(976,125357748953229),(980,51682885672985),(981,986391133604241540),(982,192967377928208),(983,434198),(984,9445818456959444771017),(988,117111143162004),(989,1058449279075770522),(990,141295700803680),(992,7859155233203050152083),(993,4501537037571811065906),(994,14160674900),(1000,46733204037657),(1004,15436791927),(1006,1153061708313092311),(1013,1031443076219551945),(1014,3579078226250094084125),(1015,4169401058205892870173),(1016,434214),(1017,53332220239903),(1018,508963939410526255),(1019,140204713058492),(1020,99517145063570),(1021,123706736386205),(1022,77380144857964064948953233),(1023,8389492795),(1024,3911115109376611991556),(1025,999917878961922166),(1026,12819316881),(1027,10134405170),(1028,434196),(1029,9076798003793328914582),(1030,815249400431583365),(1031,227798800581602881124507484176),(1032,125355601207443),(1033,6912622633),(1035,9445818456959444320401),(1037,6778429481),(1038,15436439719),(1039,631425288764845945698136006820),(1040,3557179433),(1041,7859159751647963676829),(1042,21762362033678585266511876),(1044,68727664713757),(1045,118761551200403),(1046,118761551241363),(1047,9076798002144061595846),(1048,9076798002144061595798),(1049,125906229436562),(1051,10403119255),(1052,99517815996548),(1053,12148170884),(1054,9076870067985375895718),(1055,9224480046622218535059),(1057,436900846807719965),(1058,959370087072440467),(1059,9076770979996407218326),(1060,959382182840967301),(1061,3911115109377417396240),(1062,279807093713012228540479176734),(1063,8449514108801221181593),(1064,119310501748822),(1065,101716973527080),(1066,8523849829),(1067,8389361723),(1068,7859114700806403817619),(1069,69219378967641615043338372),(1070,119310501748820),(1071,119310501748832),(1072,101716168220724),(1073,463926292661215268),(1074,8523368657784919367830),(1075,9335115454175333613716),(1076,139104395993276),(1077,132506788896870),(1078,9408839395470833500310),(1079,9408852906269715611798),(1080,118211795427356),(1081,140754603188460),(1082,574473094970082794893887996036),(1083,1148542164492017842),(1084,1153060609606656197),(1085,77379554463061315670966416),(1086,7919329318),(1088,9224218816401005297707),(1089,77380144857950867521085542),(1090,1031417234474549380),(1091,12819243169),(1092,8560320698775009566884),(1093,1062977070912282820),(1094,9445881521098324631742),(1095,12550824068),(1096,117108257234972),(1097,9408979025751650787518),(1098,8560118009301034098824),(1099,140754468872380),(1100,16980598988),(1101,124809067012244),(1102,140200551866512),(1104,1067470223769706644),(1105,103357582999576),(1106,9335115476716328812708),(1107,8707908163813708046537),(1108,70124745022643749386526856),(1109,8389361715),(1110,8523309078),(1111,8523595827),(1112,69822948196394),(1113,103366241099929),(1115,860289793879400594),(1116,8523849836),(1117,74357719596934553090203814),(1118,508966138500882449),(1119,3959857188),(1120,131403519107230),(1121,972894631594926281),(1122,77380661380308928101400766),(1123,117110136389781),(1124,1085496718383685828),(1125,132503030800542),(1126,1062976521021759651),(1127,120411020501188),(1128,9076811514592278274246),(1129,9445746396066469306576),(1130,8560320698775009304709),(1131,1053968221517553861),(1132,1139548709803720917),(1133,1040457422299799716),(1134,120410819035284),(1135,1031443076219551949),(1136,97318457319582),(1137,122607426191521),(1138,905319193217540233),(1139,218258762801177),(1141,8523726899),(1142,468430989316923428),(1143,463926290177925156),(1144,563009334029361188),(1145,8389533755),(1146,972895731307683997),(1147,4169401049959085973529),(1148,4706086072897311371056559204647076),(1149,3578997139462676422664),(1150,3959857193),(1151,334876235092817338168102696446429160308784),(1152,4612172464368527310884),(1153,8560320698774203957381),(1154,140754468831459),(1156,77380144848943669944123561),(1157,8707903660214080315556),(1158,3246955742287815188500),(1160,887259710033141780),(1161,69219378967641615043338389),(1162,3726679198787327729684),(1165,16980598910),(1166,486445391383535689),(1167,4169401060405654659104),(1168,6912696361),(1169,1085497268072390820),(1171,508962288934920233),(1172,7859164257996504244373),(1173,68727664943205),(1174,5838880793),(1175,1144037464882462773),(1176,1697253590914048327684),(1177,434212),(1179,5838954521),(1180,1024107),(1182,454911396825079828),(1185,139104999669869),(1186,68725986779165),(1187,8265100721706826399892),(1188,1153060609606951117),(1189,1153060609405624525),(1190,9408924972660920434886),(1191,70125113957525223174881433),(1192,69827377938526),(1194,16040419490),(1195,69823915664425224804671636),(1196,1148550411634647238),(1197,12080291869),(1198,1085493419445952713),(1199,9408884439714182324393),(1200,4169450606599229481008),(1201,4353827965997123420182),(1203,563000536862466116),(1204,77379554490087314501664913),(1205,434217),(1207,414379550068875284),(1208,9076798002144061104275),(1209,74357461301979627019452617),(1210,77380661380308376802107568),(1212,8523849820),(1213,8781690636508180324518),(1214,3837377684775725506565),(1215,8781690636508180562086),(1217,77078245480485829981429950),(1218,9076770979996205891679),(1219,9445881516150522306761),(1220,486445941139087396),(1222,468430988847120392),(1224,218256615301124),(1225,8781695141208057897161),(1226,9224480051571094864050),(1227,8523259942),(1228,8191327264458147430550),(1229,1013430327111540883),(1230,999919527893885082),(1233,8523309094),(1234,55530236485640),(1237,70126147164364328548991108),(1239,414379549934166035),(1240,486411302160539665),(1241,12483076149),(1242,508966138500743209),(1243,4685738729641907191812),(1244,46730989215763),(1247,34156065550755547924774942),(1248,846777897163399315),(1249,76473118411316372855619747),(1252,99516675235989),(1256,1126020317460291743),(1258,38387305919409498815537198),(1259,1153045214564450385),(1260,69826572509243),(1261,1837526928593756245),(1263,508963939276300361),(1264,508962289740226601),(1267,486445941139456041),(1268,139104127590618),(1269,3557105684),(1270,1153060609606459549),(1272,139103993372860),(1273,1062976521022054601),(1275,140754468946029),(1276,1376309),(1277,572022031445876783),(1278,69826572509278),(1279,572022030372134943),(1280,572022027821768727),(1282,427890345192398868),(1284,162180246945796),(1287,3579091738698311180320),(1289,468400752277372933),(1290,743151116342337574),(1291,4169401060405654298641),(1292,486445941138989091),(1293,9445818456959444689056),(1294,1153060609606951141),(1297,3837377657284981891077),(1298,125909316288644),(1299,57177826205731),(1300,14647183195277661249554),(1302,9445881507353758081184),(1303,1062976521022021796),(1304,302090316134973524998745194519),(1306,4685909893919765954589),(1307,9445881518900375281886),(1308,64875145715737),(1312,9224480046622621212819),(1313,68727664812117),(1315,8389353557),(1316,382846103252607001),(1318,131402915176610),(1319,563007134804754473),(1320,1022435876964696212),(1321,77078097811945552831226054),(1322,70126147119328882098208916),(1324,26374201348),(1325,62129320009769),(1326,1058448727910678691),(1327,3246811622151735681029),(1328,9445818456959042035872),(1329,633901773896604302375019757768),(1330,8412728725739509743816),(1331,1013427026160492697),(1334,396345906414428165),(1335,9445881521099733590183),(1338,7859258841836089974932),(1339,9335137994716478775460),(1340,534855084482621865785224511511),(1341,8707894651363880632489),(1342,4169401058206430109728),(1343,508967238012543024),(1344,77380587633854032712868005),(1345,38387748641266718558838806),(1346,4686004472810408452118),(1347,53332622893081),(1351,38551182000326106599095697829024440340),(1352,118761685950660),(1353,4353854988144777797702),(1354,68726389702697),(1355,534854781291756143354450206856),(1356,4169401061505166286880),(1357,1022435876964417687),(1359,69827377668125),(1360,887268507200036962),(1362,1148538315932655773),(1363,8560176560494236450949),(1366,29139474292761),(1367,68726725287965),(1368,122609909031058),(1369,69826572509225),(1370,1783494180103602273),(1371,125909316518055),(1373,972894631594729629),(1374,4353827965996116631574),(1375,105014636109986),(1376,4612122919274195623968),(1377,563003286044188697),(1378,4353827965996116525078),(1379,463918595274252313),(1380,1512808670923533189124),(1381,5838905369),(1382,9445881521099398504607),(1383,9408965510005838848215),(1384,9076883580983483097254),(1385,1085496718316462281),(1387,8449545644995675234437),(1388,468429891147571236),(1389,9408852906269715611846),(1390,7969822189595405746312),(1392,139104396091610),(1393,125905424130194),(1394,1013428127954256020),(1395,3246955748884884955141),(1396,959377234703130777),(1397,436889298781020180),(1398,70125113957525223174865049),(1399,508966138433806372),(1401,3210062249192123973652),(1402,7969952822024025161860),(1404,1067478470241067140),(1406,70126146975193350909526149),(1408,69827176489007),(1409,8523849841),(1410,1787958191607398404),(1411,8854874055127880769568),(1412,8560320691625230835845),(1413,563003285641494557),(1414,7859263336088862007444),(1415,17114816716),(1416,59546385810566066260443269),(1417,5152341173534631584959373908279443),(1418,123709488275604),(1420,9076870068535265927331),(1421,572010484828676118),(1422,4612082381929343852569),(1423,117108861280405),(1424,1112518865903722660),(1425,534854781291796676850608128145),(1426,34155954870290006558711876),(1427,8449581680390569533588),(1428,534854781291724614308432330888),(1431,140754468831358),(1432,508963385493471268),(1433,72846488526425624830746772),(1434,8892393618948306313412),(1435,999919527893885085),(1436,8744815141316914987162),(1437,9224227824150015852602),(1438,8523259926),(1440,17114816570),(1441,9334867734200427798569),(1442,132507057823962),(1443,68726255525965),(1445,8080529691580627828893),(1446,8892389116999154548900),(1447,3579064689608527888401),(1448,8449455562006669320340),(1451,9445818464106941358256),(1452,1031441424669900933),(1453,140754468438142),(1454,68725651185684),(1455,8389582956),(1457,140754468438203),(1458,531452246370721811),(1459,6912548886),(1460,1139513522411446420),(1461,1153060608666984605),(1462,9113493306615820222627),(1463,9335137994716478873769),(1464,1031441426817654949),(1465,4169401061505166286873),(1466,68727060791373),(1467,1026932878649893029),(1468,1031443076219478164),(1469,747653619948109896),(1470,99516675203221),(1473,65428525981737),(1474,999919528229429405),(1476,118761551708293),(1477,140754468429981),(1479,609136323244058008026755850418),(1480,125908511531209),(1481,32039854976018154646650896),(1482,77078097884011944036024486),(1483,57177356402696),(1484,57178161750024),(1485,68727463485525),(1486,95668787273893),(1487,959382182841344148),(1488,9408947492308190380210),(1489,311989605208932938246862815236),(1491,1031444725688344777),(1494,9372085537604500193468),(1495,77380587593335931865243849),(1496,1148557009979580645),(1497,15905824890),(1498,8634107670671801335956),(1499,1881752564545586593796),(1502,77380661380311127124738249),(1503,900782051438174233),(1505,9408965510005369086167),(1507,9224480048271284650147),(1508,77379554490086765215948960),(1509,8634107674520427618517),(1510,9224480046622352752787),(1512,32946327961800136819097604),(1514,72846230213461798211363014),(1516,16040058974),(1521,9224444023324234522794),(1522,8254824484),(1523,959355791340642450),(1524,69218973125754597615673497),(1526,116554742833239),(1528,465520165232348025495503577126),(1529,534855084482621865785425838130),(1530,74357498236005667501834405),(1531,9113763556682685284518),(1532,9335038892430503157908),(1534,12483092521),(1535,3407858334352230213257786638942284),(1537,1351733),(1539,1044962120431427623),(1540,109958210052137),(1548,1474601),(1549,1053959424484868244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2488151,get4 s2488151 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2488151 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f410b86010ae9 0x1ee07d846d06ee 0x181432e84070a85 0xb9435689510a02) (w 0x194437c86e10e52 0x170437c86ad0076 0x1f8c07d89570faa 0x11c447f417b9566)) (q (w 0x1bec37e86530472 0x1b242b88335066e 0xd8c3e987c905fe 0x1bd434a837706be) (w 0x119c137846d0fb6 0x1f9c3b38b1513d2 0x255c3ea85c102f6 0x1f8c03d87e10aba))) (q (q (w 0xec07d82e51566 0x1bba03dc6f90d5a 0x1d9c3938ae104de 0x17b4167825282f7) (w 0xd9c0dcc29f14ba 0xcb400586111246 0x1a8c221839f11ae 0x9bc236889b1066)) (q (w 0x1f5c07d882d08ce 0x1ec3f2817b02ee 0xe437c86ad0076 0x1f8a0dfc7d701f6) (w 0x248c3e981c99242 0x235c411861106ba 0x20b423684431066 0x6fc3e4846714ce)))) (q (q (q (w 0x5ec3f388550fc2 0x1ab401d807b0fca 0x3ec19f88530072 0x8401487d70f8e) (w 0x72a010c6f90626 0x235c232402980ba 0xe634d86dd0dbe 0x77c5b58bf915c1)) (q (w 0x1f4c05f80dd0f92 0x1ee39388bf0632 0x840dfc1390f9d 0x1ec3f341cb8fc2) (w 0x79e49987ce80f7 0x84c3e7421d8042 0x162c0fa85dc8477 0x1b9c22880df0d1e))) (q (q (w 0xbdc40480cb1172 0x1f3c02e86bd043a 0x72c2b587d70042 0x443f2807b03eb) (w 0x17437c803b0fae 0x1ee01087cf0f8e 0x81c0f882130f99 0x72c0fa87e700f6)) (q (w 0xec3eb80110fca 0x1f3c02e86f90f8e 0xc4005407b8042 0x9665c783b283eb) (w 0xa761cf80f908d9 0x21a2154c7271439 0x5ee25c817b1252 0xabe2eb88cb1129))))) (q (q (q (q (w 0x5ea159c02107dd 0x30620bdc2a90daa 0x45450442b78042 0x8843f041138226) (w 0x2a169c7cf059f 0x165a14ec29d105a 0x1a140d0840b082e 0x1e2437f865b0b1a)) (q (w 0x17431585b50122 0x2fdc58c4091967a 0x193404887e30b92 0x8e452e82050532) (w 0x81c18682e1132e 0x15843ea8651043a 0x1be401d84b9053a 0x1ec01087cf00ba))) (q (q (w 0xadc3e681cb0f8e 0x22b44fd81128123 0x87410f89d902f2 0xa7404887d303de) (w 0x17437c803b0972 0x1f3c0e582b70f8e 0x2952048c02100f6 0x1754089c8891226)) (q (w 0x1f341678179872a 0x1ec25c80910476 0x1f3c02e86f90076 0x87410387c70042) (w 0x8ee0748be68123 0x2d320a3c125028d 0x17bc45c42b78abe 0x174c14e85610afe)))) (q (q (q (w 0x1ec25c82b30396 0x1f3c02e86f90076 0x87410387c70042 0x72e3f380910fca) (w 0x1f940e5817b05a5 0xec03d821d0122 0x843e787c700ba 0x301c19940218df2)) (q (w 0x1f4a01dc1110306 0x44458d407b86ba 0x5ee5c48af48123 0x22b20e5cabd1259) (w 0x202210ec6c914f2 0x4440e542b3819e 0x23444ca8bca8397 0x18642be42cf8882))) (q (q (w 0xe601c82ce85a7 0x2e5a167c35d1045 0x21543f342e7842e 0x21141d242ef8fc2) (w 0x2a4412c80388647 0x1e4a01cc4ab0882 0x13fa12cc60f0bf6 0x1f8c24f803b0b5a)) (q (w 0x843f387cd158e 0xec1d587e28677 0xee24f86ad0396 0xea167c307059d) (w 0x8458187e50ba6 0x72c0c0803a86e3 0xcea0c0c49f0d5a 0x1f543ed83b106e2)))))) (q (q (q (q (q (w 0x2ffa19dc7e705de 0x157435c85a3006e 0x17142f7860f09ca 0x22e44bc89390fc6) (w 0x44348879b1832 0x843e686fb0c46 0xdc63f386bd0d5a 0xea42e288f70fc9)) (q (w 0x1ae44bf85a30fbe 0x1f8c11c84ab0aba 0x1f54409833517e6 0x188c19d802105de) (w 0x1f9c35e86ad0df6 0x1e3411e826086eb 0x28a439b8275042a 0x24e41fd84cb0f1e))) (q (q (w 0xc0c4558b031172 0x1f5c3e283750602 0xb644a886fb06e2 0x1ab43f382ef0d7a) (w 0x1f34023833b08de 0x1ea130c7d50042 0x2724289832d1472 0x15fc01b87a70d42)) (q (w 0x24e42f7860f0e76 0x8b452389511172 0x1f2435e8a430d5a 0x3542e98021153e) (w 0x1ee01087e70f36 0xdc6248883709b9 0xadc34c83b311ae 0x15fc49185851642)))) (q (q (q (w 0x22e43f285ef0ba6 0x140411681271606 0x1ec3eb87c512a2 0x8419d846f04c2) (w 0xdd63f386ad05de 0xdfe17b86ad17e5 0x34c107874104b1 0xc5c49988b90186)) (q (w 0x12ac3ef89510a0a 0xdd43e782f706fe 0xbbc03d87d70f8a 0x11bc35680210fce) (w 0x2ab203dc2610676 0xc3c00540d38442 0x98610d88be8443 0xc5e4ea837b0781))) (q (q (w 0x1f8419dc0471349 0x1f5401087cd06eb 0xdd61ba87d486f7 0x2fc01d827b0659) (w 0x1f5424f83b1025e 0xee3ed80210222 0xb3c0c881650ff1 0x6ec0e287c90202)) (q (w 0x6c43eb83230076 0xc1c1af88690fca 0x6ee03d837b0042 0x1f4c3ed89370041) (w 0x2a0a0ddc1bb04f7 0x1f7c28480210222 0x127c37c859f0376 0x6ee3ea80210fb6))))) (q (q (q (q (w 0x1f3c0108acb0fb5 0x2dcc3ef41bb8376 0xec48687cc8647 0xcb43e480bf038a) (w 0x5bc4198453059e 0x6c43eb86f513d2 0xc1c1af88690fca 0x1f5401087db093e)) (q (w 0xee03d86d50376 0x1f6c3ea818100c1 0x8406781bb0762 0xd843e481818f9e) (w 0x1d9a0d8c03b00f6 0x140429e88af0e3a 0x110c0c087c9166e 0x1f5c37986f513d2))) (q (q (w 0x6c443487e50022 0x1b540dd803b0f9e 0xa43e4403b80f6 0x1ec1af83610f9e) (w 0x843ea87db093e 0xec5d6803b0fbe 0x6ec37c807b0daa 0xee49b87da8053)) (q (w 0xd02014c02904f5 0x280400041818202 0x1a3433f8439054a 0x344524874b08b6) (w 0x1f543eb84a506fa 0x601087e10d92 0x105c11182950439 0x1804170865d0aea)))) (q (q (q (w 0xa43ea85bb0363 0xd8c3e4835f0fa6 0x19d20ddc1ef00f6 0x150c04f850117b2) (w 0x1f943938a6110f6 0xff41bb84010376 0x29940bd846507d6 0x1f8400084410956)) (q (w 0x1f4c0148021024e 0x1ec1b187c906be 0x1f942ed87cc8003 0x1f5401080111492) (w 0x403d83630f92 0x1a94353821c8377 0x5ec46c831f0ac2 0x1f5c3e284ab162a))) (q (q (w 0xa423780010376 0x603d835f0fa6 0xddc0bd81ef0361 0xfac3ea87e10b76) (w 0x100437a86d50fa6 0x2aec3e4846514ca 0x443e287d70956 0x1ec00088690fca)) (q (w 0x26620d8c02908de 0x235c28b8783106e 0x12ac23281b113e2 0x1f9400887d70f8a) (w 0x84093800110d2 0x603d802908de 0x18c41218109062d 0x22b42d88b010b1e))))))) (q (q (q (q (q (q (w 0x1bf4253817d1346 0x1ab40bec6c90df6 0x1f8419d8a35067a 0x43ef84a703a6) (w 0xd7c3e980210faa 0x6c603d83630f92 0x19e00080670fad 0xb6452f88fb136d)) (q (w 0x6ee25381d3008e 0x12443f2869316dd 0x25ec3f183b313b2 0x8e408385010c46) (w 0x268c45686fd0df6 0x11040dd87cd0d5a 0x1f2436481b100ce 0xa41af83630fa6))) (q (q (w 0x1f5400087df00f6 0x20cc19341b18042 0x9ee1838345108a 0x1f4c0dd81810f91) (w 0x1f34033837b04f6 0x1f5403d81270df2 0x6c400087df0042 0x92c58087e28303)) (q (w 0x1a1c18082811262 0x2c01a803f008a 0x40c09a812f151e 0x5bc044832d017e) (w 0x1bd43338ae10cd6 0x1f7c25381d3112e 0x95c01087d50002 0x6040d880670d5a)))) (q (q (q (w 0x1f94183807b0daa 0x1f5400087df067a 0xcf4282817c8113 0x1f7c3ea80210dfa) (w 0x60435682570002 0x22604487d30d92 0x22920bec6d51759 0x1e0c4f4886708c6)) (q (w 0xd3437e81510a02 0x1f4c36482ff043a 0x2243f0822d02fa 0x60403384410d5a) (w 0x1ec37c80010362 0x84c55640018052 0x1f4a033c3610f92 0x1ec03380898fa2))) (q (q (w 0x43e780210fae 0x122454081f080cf 0xd843e480d30fc2 0x1f9439380210daa) (w 0x1be449787d70022 0x1ec00087cf00ba 0x1f5c04480670f9a 0x19e01080010f9e)) (q (w 0xd843e480cf00c1 0x43e7802100f6 0x22609f87ce80c3 0x27f43f1417d8002) (w 0x266401c85010d72 0x41405687e5061e 0x12ac58a82a91712 0x19c2208001024e))))) (q (q (q (q (w 0x1ec1b086d50052 0xb5a01cc17d0042 0x1fbc395850d13ee 0x1be43288323123e) (w 0x11451a86d500ba 0xe43ef84a7026a 0x71400087cf019e 0x8403d83610f92)) (q (w 0x118c58941818faa 0xe7c1d9800b108e 0x161449186a10ac2 0x174c30b8a771642) (w 0x4bc08381810fca 0x1f7c2538aad040e 0x33c030817d0072 0x1be41b087c9038a))) (q (q (w 0x43e780290faa 0xe603d80670042 0x1f3c030c05d0439 0xe43e984410002) (w 0x19e03380290956 0x60606180a9025d 0xa341b2817706e5 0x1bf457385050302)) (q (w 0x129c1a688b113fe 0xbe403387df03a6 0x1f5401c87d30d92 0x8400087cf00ba) (w 0x19e43487e48073 0x1be43eb892f0022 0x43e7805d00f6 0x2e1408241b18072)))) (q (q (q (w 0x29944f485171336 0x1bd42328b890802 0x1b5422084ab162a 0x1be45d6817c8377) (w 0xe40d881bb0daa 0x49c03d80290002 0x110403040398042 0x43e780390fa6)) (q (w 0xa60d880290956 0xdcc39b84f30f1d 0x1840f988be80c3 0xaec28289d50a76) (w 0x1bf457381810bc2 0xd3445889ff0df6 0xa43ef81d3094e 0xe43e986c905f2))) (q (q (w 0x1f5400087cf00ba 0x15c43d40018042 0xb843e54029884a 0x15e31584c68073) (w 0x1cf43c785ff0ec1 0xc0c39b850f0a22 0x189c5118301115e 0x1860c1808b125a)) (q (w 0x1ee34f856502f5 0x2952030c5bd00c1 0x27402d80250046 0x8e1ca83d707a2) (w 0x2a12012c38f07d1 0x13dc3c7405b8222 0x2d74473893909ca 0x2a045c02101ae)))))) (q (q (q (q (q (w 0x27601b88330732 0xc1c19389c11065 0x2ecc01b40d786ba 0xd14116832d1392) (w 0x49c183835d01ae 0x443f285d10d7a 0x8454f87c90002 0x133427b8a3081af)) (q (w 0x22b41a689791172 0x1af406b87d305fe 0xbbc3f387d7153e 0x35c04587ce81af) (w 0x25ca045c7e70fae 0x167c28087e30f8a 0x1bfc35386a90d56 0x231a06bc6f90df6))) (q (q (w 0x8b42c08a550ac2 0x1faa0bec3950baa 0x22e43f285ef166a 0xe543f384b71606) (w 0x606045800105de 0x11140d8c83311b5 0x6ee5c887eb076a 0x7c625b869f0fd5)) (q (w 0x12dc21281bb17a9 0x7ce53d87cc8377 0xbbc0488b910fb5 0x8404581810fbe) (w 0x14042a1408b8002 0x1f6a0c0c4250e4e 0x12c43a5821d8222 0x234c570427b8926)))) (q (q (q (w 0x7243e642958e4e 0x188c33785d70b96 0x24b43ed82950e06 0x1f4c17f827b0302) (w 0x1c9c1f8886906be 0x1ab400984250116 0x8400887e50002 0xd8c43441818112)) (q (w 0x4c0c087c90112 0x443f2808b0d5a 0x226415441818fae 0x185c393890512ba) (w 0x1f940c086ad0026 0x22c00087d70022 0x1a6c46188988023 0xd844d94013896e))) (q (q (w 0xc945b641818116 0x2c540bd88030916 0x1f6c3e282890a02 0x22c437e81070472) (w 0x113c45689a3125a 0xbfc36486ad0042 0x12dc045835f0fa6 0x122a0e4c0010022)) (q (w 0xa2428082050d26 0x22c437e81070472 0xc9418f88ad1346 0x1f14256846702f6) (w 0x7243ef80910fb6 0x84008844f0002 0x1f4c17f86c90d5a 0x1f22048c08b06be))))) (q (q (q (q (w 0x840c081c98566 0x1df20c0c0910f9e 0x143c3b9877f07ba 0x18ac18088af048e) (w 0x18419986270c5e 0x44449b8183125a 0xa5601082e10d5a 0xee202bc5af00ad)) (q (w 0xaa635687db0f8a 0x8e445d86951575 0xccc31187cd0f92 0x4440c18061052a) (w 0x1f8c03d82a908de 0x8422782e100ae 0x21a43f284b70d5a 0x22c0c080110002))) (q (q (w 0x162406b4057837e 0xcdc199868700c3 0x18c447540d78d5a 0x5fc2798793087e) (w 0x1ce439b876f02be 0x35c084810d0e82 0x74c2b9856d0446 0x17bc23380bf06ee)) (q (w 0x1bcc3958ae10992 0x2a441c788990dea 0x15443e2817b03de 0x23d43e482a90fc6) (w 0x12b437c808b0302 0x15c3ef805b0fb6 0x4422780210d5a 0x1844d140d78002)))) (q (q (q (w 0x15442b680d70d92 0x113c1bb82a90fc6 0xe3c44c86f50bde 0x16c3ed84ad1522) (w 0x8435680570fbe 0x22c00881810002 0x35e40487ce80c3 0x12b423380bf00c2)) (q (w 0x1f7c02d87db0f8a 0x44227800100ae 0x24c202bc6ad0042 0xcd419b82450486) (w 0x1bd422189e880c3 0x4e25b80130fd6 0x86356805b0041 0x1f3c4f489eb03e5))) (q (q (w 0x11b40488443017e 0x12dc0f880130fd6 0x2e443ed80210fbe 0x15c3f083950116) (w 0x19da000c0110002 0x37418c40118bae 0x264410783148027 0x87c18c40218e6e)) (q (w 0x86010805781be 0x81202dc4030741 0x13dc5ba408b8492 0x1afc1fb873a8123) (w 0x291c37386eb12ce 0x13dc30486ea81bb 0x37e52385f71096 0x1fa20c0c4150659)))))))) (q (q (q (q (q (q (q (w 0xd743e441838db6 0x7ce30786ea83e3 0x60c0c086330f91 0x1f6a0c0c30703e2) (w 0x1adc4c14205911a 0x1b2124c7df0fb6 0x6615682ab0032 0xcb2036c4f703e5)) (q (w 0x1bc04142958462 0xa6414f83e90ff6 0xaa61a2832880df 0x1f7c037818104ae) (w 0x5841aa8b4b02ee 0x1be183835d06ae 0x1fea0c0c7fb102d 0x108c38d85490c8a))) (q (q (w 0x1f241f487250a3a 0x1b5c36c87e50fb6 0xb5e277817e855b 0x16f4177c21704c5) (w 0xc7e1b18b5a862f 0xd12191c3630fed 0xca65b4832d0ff2 0x22f21a0c7ad0a29)) (q (w 0x19c3ef43739286 0x2a64022834080cf 0x21e430e888a8683 0xdfe00087e886f7) (w 0x5fe0e280d102fd 0xe063f387330fbd 0x1c643ef85011581 0x1f9c3ed86b7111a)))) (q (q (q (w 0xe3e44687de870b 0xe161c281d30fb6 0x181404180850031 0x9243de82cb05c2) (w 0x66c19b42898512 0x2b0c5cd88ab0a2a 0x1e8c3a7828909da 0x291c49c877d0f26)) (q (w 0xe1400087e700da 0xc1c1ab816106aa 0x1c9402f864a8513 0xb2c2f4888d0a3a) (w 0x1f6c12487df0faa 0x1f2414484a3094a 0x49c1ab8355106e 0x275c32c405f860e))) (q (q (w 0x6043f282e10c0a 0x14743fd87150c46 0x9263ed86b70f92 0x1e9c561810d0a29) (w 0x19ec36080dd066e 0x3762768a430d0e 0x227400082490fbe 0x2e4a124c36b0fce)) (q (w 0xcdc19a8019021a 0x1b943c986870e9e 0x2d7c52380910be6 0x227404282e10c0a) (w 0x6629480010f7a 0x643ef800101b9 0x25a206ec2490fce 0x227428e87fb0032))))) (q (q (q (q (w 0x1f243ed87df0faa 0x124c25184a50fce 0x6602f836b01ba 0x1f4a02fc4a30fbd) (w 0x4ba00ccb410032 0xfec0ae8a31018a 0x1b0c52386e50dce 0xecc40583e8818b)) (q (w 0x57615c833281bb 0x177c27b884b1462 0x1ffc1a58a470dce 0x3140e782ff0d86) (w 0x124c2a340c585fe 0xdbc3fd8199018a 0x1adc28e871505a2 0x3161a387c90fb6))) (q (q (w 0x286c1f4844709b9 0xb441b787fb035e 0x66628e8acf0c7e 0x31600c80c50409) (w 0x31400c88f30559 0x108c4438674839f 0x23cc3f242499436 0x1b942f782490513)) (q (w 0x1c3c38886c307d2 0x31436c86d7039e 0x1b0c52187df0032 0x1ef2062c7e70032) (w 0x290c062800111e6 0x663f380190d86 0xb2c32581810105 0x1c6438d86b50bd2)))) (q (q (q (w 0x1b6c1ab835502c2 0x181440b87e4818b 0x24b20b0c5010dca 0x1fec0b081818d0e) (w 0x1404062836b113a 0x31618387c90f52 0x1b920b0c1811485 0x3143de86050302)) (q (w 0x5843ef80010fa6 0x663f38019126e 0x43de82ad0409 0x3163618a430fbe) (w 0x1f8405a82a50fc5 0x1fec30c87d5059a 0xfa450d82490f62 0x66436c86d70e1e))) (q (q (w 0x1f243ed851d018a 0x23cc3de87e505fe 0x1b0c52187df0002 0x1f4c17f892d0fa6) (w 0x2d63e487cd06ba 0x92430c87b106e9 0x1b6436b870f07d2 0x1f6c062851d0332)) (q (w 0x23cc3de87e50f92 0x1b0c52187df0002 0x1f4c17f892d0fa6 0x1f9c3e480b506ba) (w 0x18642e8866e816b 0x6605a8018818b 0x189431680430c71 0x9a41818301021a)))))) (q (q (q (q (q (w 0x16dc4098b670b26 0x2d61728001047e 0x1fcc1998b4f176d 0x1f3a0b0c111125a) (w 0xdba0c0c7db1596 0x6406a4199959a 0x109428e8bc88033 0x1c944c341cf8e4a)) (q (w 0x92618f87c8840b 0xa9600080190e46 0x65c156c1a906dd 0x26ac4af802b060e) (w 0x157411a832d0e3e 0x270c3f184150d6a 0x19642d685b50c46 0x1bd42f782e112c2))) (q (q (w 0xedc2098a990a02 0xd8c000891b089e 0x1f6a015c22d03a6 0xae62808521150e) (w 0x20042c0800d1449 0x21b4148828d0792 0xbfc4dc83490922 0x1f4c0a8883702ce)) (q (w 0x49c2238aa509ba 0x5bc19442cb8992 0x4bc3e982f5017e 0x49c0888937125a) (w 0x1f6c35b82ca82df 0x1bd44f482b902de 0x8b401587d50baa 0x1f940e98a7d06c6)))) (q (q (q (w 0x64000891b0646 0x2004283873c8057 0x1fd411182110e6e 0x18042a885af15de) (w 0x72e35981ca82df 0x15442d787971099 0xb8c09a42b989be 0x14601a805104f2)) (q (w 0x26bc29a862502dd 0x16bc15c8373098e 0x74c53e80011236 0x13041ea416f85c2) (w 0x9e61ff840107b6 0x72c2f189930fb5 0x187c2f287350752 0x5bc3f185cf04f2))) (q (q (w 0x1f943ef805f024e 0x1442f787e1089e 0x1f8419e87d50dea 0xd8c12b81a30056) (w 0x246c19187e500be 0x643ef81d30002 0x112c1c6402b854a 0x2e0c3ca89e680a3)) (q (w 0x16f41b986010b7a 0x1f8c3ed80510fc2 0xb7c05a87d502c2 0xac3e68345078a) (w 0x17c3ef87e503a6 0x448d81270646 0x1f2400c8363054a 0xae1ff842e8033))))) (q (q (q (q (w 0xdc200cc0190f9d 0xaa028c4470a42 0x20140c685490cc2 0x1adc449851d145a) (w 0x634168836e8057 0x224c28e802b0352 0x21cc0c0802b8d6e 0x663278018816b)) (q (w 0x10cc24881070e95 0x41c13d886c82c3 0x10cc0b0874b0766 0x1820b0c51d0d6e) (w 0x58422c406180d2 0x13ec3f280d11786 0x10d458e41618db6 0x1f6a0b0c1610fb6))) (q (q (w 0x129424c87d5040a 0x5863f2801902c2 0x2d5c38d88870a91 0x5be21186410b9a) (w 0x5843e986c31051 0x1420b0c7e70032 0x16a410281818766 0x1f6a0d1c6b71786)) (q (w 0x246c0d181c18382 0x409387e502c2 0xd4c37941618032 0x224c1f4844709ba) (w 0x252435b851d146e 0x73c0d980dc8347 0x25240d182ad06de 0x6341688a371786)))) (q (q (q (w 0x376449851d0d6e 0x57a015c02b10e5 0x24408681090ee2 0x1b04361833702fe) (w 0x20a4343867b0d7e 0x3520afc7e709f6 0x448d86f306be 0x5840af891b0056)) (q (w 0x640e080010032 0x586068838081ab 0xd4c45b816b06dd 0x148432284dd0e32) (w 0x21cc57087dd088e 0x5dc0b5c6b70de6 0x5840e080011236 0x7e20b0c01901aa))) (q (q (w 0x12c1498241041a 0x29643be87570716 0x1e9c3c387490e6e 0x14540bfc7a50f46) (w 0x1fbc0078109099e 0x4d448f85350336 0xb5c0c2845f0e96 0x11bc0b087e501fa)) (q (w 0x3440e280010382 0x3543ef84ef00be 0x10a448440d58032 0x1c84392838082c3) (w 0x145400d817e831b 0x61448f845f099e 0x74416b80a90342 0x210c3f784ef038e))))))) (q (q (q (q (q (q (w 0x17c3ef874b026a 0x6343f2815f0e46 0x6406881c50002 0x17f4375401981aa) (w 0xcdc343892a80bf 0x400c87e88153 0x65404a81908033 0x1bc3fc889d02ca)) (q (w 0x1b6c1ae8101059e 0x12ac437406f8df2 0x41c08887db0f8a 0x1ebc3e740d18fae) (w 0x1f5c093806f01ab 0x1be00c87df01a2 0x1fe415581651101 0xd7418382cf040e))) (q (q (w 0x1be03787cc82bf 0x24b43ed87c515c9 0x3443d787cf0202 0x643eb87df05fe) (w 0x15fa037c06f0fa6 0x1a6434d86d900f2 0x5fe2558a5280f3 0x636005888f107d)) (q (w 0x1fe40b281a710b1 0x1f341ae8307059e 0x1ac440341a38202 0x157400587e310b2) (w 0x1e441d86a50ac2 0x4042e982b71612 0x18c0494079845a 0x4243ea8737008a)))) (q (q (q (w 0x2e444df878f1096 0x13c42708a39066e 0x181417086eb16be 0x1f143eb80790fca) (w 0xa2c14682910032 0x1b0c1a681510696 0x74c49687db0d6e 0x2343f0404585fe)) (q (w 0x68c3e986c3008a 0x1f5c3e68529024e 0x86440040458032 0x1d0455a86c104b2) (w 0x83c10f80c30e6e 0x18e49988091272 0x1bc3f380450f9e 0x2e2c4f680b4808b))) (q (q (w 0x21da037c6cf0e46 0x2c244f485771076 0x258419e85ad0fc2 0x23d423584ad0faa) (w 0x1f4c49b87db0f8a 0x1f942f782e102be 0x4041b187210dea 0x643eb86cf13da)) (q (w 0x2ec203cc06f0fbe 0x132c5d140938d9e 0x129c48f8b7314da 0x1f5c2378b910faa) (w 0x83c10e81d30032 0x1ebc4998109021a 0x1f8437c80930fca 0x1f7c03c87cf0272))))) (q (q (q (q (w 0x11602287cd00de 0x1be3c786c11569 0x1c65af80710dc9 0x127c03cc3ab0395) (w 0xecc0bf87db0127 0x1f5400c87d70b0e 0x25645e183b0816b 0x30c05a87e28187)) (q (w 0x2d600c87d70376 0x26414082391589 0x191433080830a92 0x1c6a0afc8cb0d62) (w 0x146c0af87fd113a 0x1b0c1a6415f8a32 0x5440af87d305fe 0x127c1d5851909ba))) (q (q (w 0x2c842c087db11ae 0x2d434986950d6e 0xadc06880c30fc6 0x6ec3ea822d0ba6) (w 0x207a05ac0190fae 0x1ef405a40c38d32 0xadc06186f90fbe 0x1f5c11687e50ba6)) (q (w 0x5f43ea40b58032 0x1c2061c493094e 0x1bac27a87df01a2 0x90c39b40718032) (w 0x41c0978339019a 0xd9c3d588ab10b2 0x3bc061878f065a 0x1a8435884c9014a)))) (q (q (q (w 0x1f8c1cf88d70016 0x13d42c280370afe 0x2d42e982b71246 0x18142fd860f0fca) (w 0x1f9c11680710bde 0x643eb87c9038a 0x1c415987ce80e3 0x2b6a038c0450f92)) (q (w 0x1f5c3ed87c50956 0x1f54049c3b30126 0x1f942e685d70fc6 0x24a052c0190fbe) (w 0x161c00c87df076e 0x2d613b87688127 0x12dc10283b50051 0x49c2c380930faa))) (q (q (w 0x1f7c3f280190fae 0xfa2014c6f90f7a 0x14743ee8a3702de 0x662049c6410d6a) (w 0x169444e869914de 0x190435a88c5129a 0x109425b887a8187 0x1ff404980c30762)) (q (w 0x29401487e30c82 0x1be409387df0f7a 0x2abc3f280190fae 0x1f8430580450f92) (w 0x2a2014c7e700e2 0x13d43ef8b5f01a2 0xa430580190dd6 0x1f243f380710fc2)))))) (q (q (q (q (q (w 0x18143754029808a 0x1acc17f833680e3 0x150c25b87d48127 0x1c6c067866115e6) (w 0x1f4c1af83530f9e 0x110c28c84dd0126 0x1bbc06e8ae10fb6 0x1b3c3ef806701a2)) (q (w 0x1c840e280190fae 0x1b3c0b540678fca 0xec3e940938e42 0x1c84379835f0126) (w 0x1f6a052c6cf0fca 0x1f3c0678093038e 0x1f243f28067014a 0x1f4c015803a80cf))) (q (q (w 0x352015c7230d9e 0x344379802b06be 0xae00c86cf0e46 0x18619880610309) (w 0x1a402585390e8d 0x4b4097852f030a 0x2a84234404b838a 0x18a415f4093817e)) (q (w 0x1cdc3be8241051e 0x42428a87a50f46 0x4bc5028341007e 0x129c54c82e1026a) (w 0x15740c083e8807f 0xe7c41d86a5132a 0xfc05f89470736 0x129c48f87ef09c6)))) (q (q (q (w 0x71437c81270faa 0x1f5c220846f0fbe 0x1b3c5c886b70032 0x182052c0190fae) (w 0x21342ca88bd09c6 0x1f8c35885af0aa2 0x43442388650752 0x110417081c5020e)) (q (w 0xcf43ea84ad0c02 0x12a030c0190fae 0x1ac42d7865d117a 0x12e19e860105c2) (w 0x12b435b84410241 0x24c030804a8153 0x2a43f185af0aa2 0x180419e87d5095a))) (q (q (w 0x110435b80a50fc2 0x1f7c00c87d7024e 0x574412404b8056 0xcf415582b100ca) (w 0x81c11687e10c02 0x1f4c1af8307065a 0x1fcc09980bf019a 0x44424e81c7126e)) (q (w 0xb840e2804b0fb6 0xfa025c02b0fbe 0x129c48f87ef09c6 0x1f5201fc1c7038a) (w 0x1f843ed803f1722 0x1f3c06780d3038e 0x19c01587df0096 0x1be400c87d70f92))))) (q (q (q (q (w 0xa63e68029008a 0x1eba015c8d705a5 0x1b6426e403f8342 0xe616c8038808b) (w 0x23c2025cb290295 0x9c16240618c16 0x24e2df8a4e80cf 0x512052c2dd062d)) (q (w 0x2408d823701ce 0xf9c30f40a9800a 0x1ad45ca40c387c6 0xd4416482a0819b) (w 0x34614f8354819f 0x23b2069c0290f8d 0xc240bd40d58426 0x37635c84410d4a))) (q (q (w 0x1b4a073c7870f31 0x11fc1d841098b72 0x4865f286e4821b 0x15d209ac0290fd1) (w 0x54630682b107f2 0x5e42ea88d51109 0x57e27a807082bb 0x5ae224811d0919)) (q (w 0x20020b7c4d702e9 0x1e3a0bac209042a 0x5fe49c806d148e 0xa0a0c0c55d1215) (w 0x1820ccc0590b9e 0x54c1a64061842e 0xc9c350819e82a7 0xb743c8419f865e)))) (q (q (q (w 0x68e30289b48343 0x69e36084e10dc5 0x21ca0ddc5d1114d 0x182c37541c18e42) (w 0xe5425d8112838f 0x73e0268afc8227 0x215a0e8c4bb17d1 0x1adc02841f989da)) (q (w 0x816023898c80a3 0x1f8a106c6110cdd 0x161c1d9421d8b8a 0x9062c383b4846f) (w 0x1f8a13cc55d0fc5 0x161c2b4427b8ac6 0xa3e32087e28503 0x1f8a149c5a10fc5))) (q (q (w 0x168c3f1429f8b4e 0xace2d287e2854b 0x95215cc5ab0fc5 0x161c32542558b0e) (w 0x94e2c38252857f 0x1f8a162c5871039 0x171c3f142c98b96 0xb3e2c385d88597)) (q (w 0x1f8a169c5cf0fc5 0x1ad43f142d78d72 0xb8e2b287e285bf 0x1f8a17ac63d0fc5) (w 0x19243f143018c8e 0xc7e32187e2862f 0x1f8a191c3af0fc5 0x16643f1424b8496))))))))) (q (q (q (q (q (q (q (q (w 0x93612687e2864f 0x1f8a127c24f0fc5 0x23fc3f1432990ca 0xd0646d87e28673) (w 0x1f8a1a3c8cd0fc5 0x1cd43f1435192ea 0xdc651787e286bb 0x1f8a1b9c9f30fc5)) (q (w 0x2b343f1437592b2 0xe1656887e28703 0x1f8a1c6cad30fc5 0x264c3f143999116) (w 0x26e04d87e28743 0x1f8a1d2c5910fc5 0x20f43f143ad977a 0xece2c387d8875f))) (q (q (w 0x1f8a1dacbf50fc5 0x255c3f14235846a 0xef658c87e28773 0x1f8a0dcc5870371) (w 0x1ec3f143bf89d6 0xdee1bd87e280f7 0x1f8a033c58700cd 0x6c43f140cd819a)) (q (w 0x6660cc87e28363 0x1f8a06ec0dd0fc5 0xd7c5b141818302 0xf461608250878b) (w 0xf7622082d70d49 0x22e18682990115 0xa661d586af12c5 0xdba1efc24d0105)))) (q (q (q (w 0x28c0db889d0586 0x28e38b87150ce2 0xca20aec4bb02b9 0xa3c38a4329895a) (w 0xa5607b829487c3 0xee21f5c32302d5 0x11821f7c1b101de 0x1a921f8c4451066)) (q (w 0xa3c38b43f384f2 0x118423543f585be 0x3321fbc39514aa 0x11a21fcc21d04f2) (w 0x904005844101d2 0x5e40e88227045e 0x12ec1dc4179872a 0xfee2ea890283a3))) (q (q (w 0xfb41c480e70835 0xfb62eb8aec81cf 0x291c04885f30415 0x482048c0cb1266) (w 0x216a090c5fd0436 0xeb2105c3950976 0xc8c14f44038842 0x18741b9440585ae)) (q (w 0x102630a88a686e7 0x1f7a205c72106fd 0x1c8c3ef4411896e 0x105e39387de882b) (w 0x1f7a20dc4b90fbd 0x77c3ef41e183c2 0x10fe39287de83bf 0x1f7a20fc41f0fbd))))) (q (q (q (q (w 0x14743ef44238846 0x114628c87de8897 0x1f7a229c51f0fbd 0x109c3ef4425884a) (w 0x116e29f87de884f 0x1f7a215c42b0fbd 0x12cc3ef445d8a82 0x118e25587de88c3)) (q (w 0x1f7a0edc1db0fbd 0x78c3ef41d983b2 0x11c62a687de83c7 0x1f7a239c5430fbd) (w 0x15243ef44778a8e 0x11f62a287de88f3 0x149223fc54b0fbd 0x14a421844858a52))) (q (q (w 0x10b6294842c8863 0x1312244c5290e59 0x14a40f4448d8a52 0x124629484be83d3) (w 0xfaa062c4210189 0x12ec0bc43eb896a 0xae1f1802a82f3 0x4aa102c5b90409)) (q (w 0x1a5438a412b8b76 0x109430b866114c6 0x112c51b442188e6 0x28423944998d6e) (w 0x9e445344a388ee 0x10441f744a58596 0x12ae21184728953 0x1a92258c22d0e85)))) (q (q (q (w 0x1352259c4d909b6 0x448d44b789a6 0xce611c83388973 0x12f600280090465) (w 0x12fe03a882d0095 0x1e3a06ec07b01b9 0x306a260c3890f0e 0xf82262c3950812)) (q (w 0xbd410643e185be 0x2e615b80b8841b 0x17b425e81fd03e9 0xadc46486110dba) (w 0xb6a0fac27905ea 0x424133821505aa 0x42611f8047040a 0x23e2102c42b08fd))) (q (q (w 0x9e41168137109e 0xb5625c8a1c84cf 0x200216dc44b090d 0x12120aac15502b2) (w 0xf820acc3e10702 0xff433742f588a2 0xb0447043818afa 0x73c133814f15ba)) (q (w 0x1604013802f067e 0x9e13c8137045a 0x19720f0c1e10105 0x82073c57501ce) (w 0xcfc25840218196 0x7c00e831887fb 0xa0c1748254803b 0xcfc003804d039e)))))) (q (q (q (q (q (w 0x844400401f845a 0x12c611682b6890f 0x12f623584110745 0x1400480ef02f6) (w 0x5ee2ea888881df 0x2002265c4af0cf9 0x1a244be44cd8706 0x195a267c0db070e)) (q (w 0xc2c5e644d38c76 0xa44145884a89ab 0x16425d814e8517 0x8be11783fa89af) (w 0x11c21fdc4bb0fd5 0x109426144d9884a 0x1012261c47908ee 0x2a202c2e30496))) (q (q (w 0x11ca26dc445072e 0x137e20d83fb085e 0x11c2272c85f085d 0x109c23f44eb884e) (w 0xb44156442783c6 0x13ce38a8719113a 0x20a010c02102fd 0xfda27bc1e303b6)) (q (w 0x1adc16d43f78baa 0x1f5a16dc4630882 0x217c0a6423b8476 0x1a1c1a744ff80b2) (w 0x1a0c1a643498692 0xbc0a7434f8d16 0xc60188b10805f 0x137206ec46301b9)))) (q (q (q (w 0x175414341ad835a 0xe3e21f838e850f 0x10120bdc56102f5 0x136c236440585a6) (w 0xbf400e8bd089b7 0xc5456c898905f6 0xbee21f8350803b 0x1bca17ec4b907e5)) (q (w 0xc0c5b243518972 0x1c5c0db84848607 0x11f4384847087e7 0x158418686a4890b) (w 0x22845bb832c8a0b 0x164143450788d6 0xcfc26b4287867e 0x3ec23644d781f6))) (q (q (w 0x14362088ba68a13 0x119a24cc43f0931 0x11f2287c44108c6 0x492288c4710e1a) (w 0x342092c4450882 0x1232068c6dd061a 0xc36235846d0882 0xbe414886cb0695)) (q (w 0x5ee113817a8697 0x115a0ecc1d903c1 0x28da0f0c43709ce 0x1d4a1f9c63f07e6) (w 0x20ba0e1c1c303aa 0x45c39e41d588c6 0xb1c15244378e6e 0x1d02150c9550542))))) (q (q (q (q (w 0x1c5a163c79303de 0x144e32286770586 0x21d41eb80a1005d 0x227438f402f87b2) (w 0x13c40f940a18db6 0xf6627b847e83e7 0x13c6212843f08e5 0x144228ac89504a9)) (q (w 0x109442f8677110e 0x28404280de8a23 0x1b0c3e98a930a02 0xb7c11e82650d1e) (w 0x1acc1d480cd0a9e 0xc8c3ed8495086a 0x8e42d6828f0566 0x1f9c11f85bf0faa))) (q (q (w 0x1be43de87e50e42 0x258a042c7e10b7a 0x1ef424a80850662 0x1f6c35983a90df2) (w 0x1f5414782b30646 0x1f842de87e50b7e 0x21611f82390b5a 0x140428884951525)) (q (w 0xb7c04287170e2a 0x1acc1d480cd0d32 0xa3c15983230fb6 0x8e42d685bd0fca) (w 0x8fc3f085bf0faa 0x1f5c11d8b9e810b 0x334171869f010a 0x16f43f2828f0566)))) (q (q (q (w 0x16fc3ea82390b5a 0x4ca042c23f0fc2 0x1be43de849d03a6 0x12740e540df8f8e) (w 0x104401284648397 0x643eb81cb08a2 0x1f1c08880df0e2a 0xea419187db010a)) (q (w 0xe1434c869f0566 0x1f943ea80cd051e 0x8e43f085bd0b7e 0x8fc16f825f0b5a) (w 0x4c405f8b9e810b 0x11fc22988e481bf 0x72e520809c8263 0x2cea11dc4ed0dd5))) (q (q (w 0x20ec15584b30522 0x10644df8ac9001a 0x9944b18659022a 0xea412e825b047a) (w 0x2dec3598623053e 0x17bc264870b0ad6 0xfa438281cb0dda 0x9e4152830106e6)) (q (w 0x1f5424485ad05be 0x2141fc87e50b82 0x2fb4006c239047e 0x15ac5bd83ef0fae) (w 0xfe43f285c10faa 0x79c11f8239010a 0x340f3433184b6 0x36198849304b6))))))) (q (q (q (q (q (q (w 0x37a0f3c9370fa5 0x217422187c70222 0xcc4249800d0fae 0x97c244837307d2) (w 0x9e41528301053e 0x15ac5bd85ad05be 0xfe43f285c10faa 0x3611c823f010a)) (q (w 0xc7401680b10209 0xe5437988dd07f6 0x2abc3f340df8886 0x2e7a06fc7c901be) (w 0x1a940ff80df163e 0x4ca06fc6d90886 0x4160e98111093a 0x1f1c5748aaf0f91))) (q (q (w 0x37c4f487e7020a 0x17bc1ca827905be 0x37e13c8889094a 0xac400d801708bd) (w 0x14ac08a84191592 0x17bc54989630cb2 0x188c12d86cf0dde 0x2fb413287d70d66)) (q (w 0xa943ea800d01be 0x17045bd825d04be 0x9e414f83a90ad6 0xfe43f282df0b5a) (w 0x5e11c823f010a 0x37c3eb86050475 0x2dec12f829f0faa 0x15ac1fc87e50b82)))) (q (q (q (w 0xb7c11c8279001a 0x3611f85ad010a 0x3600680170fcd 0x1f1c27b885f08ed) (w 0x143422887d70032 0x1b3c20a837b07d2 0x217c2288476802f 0xf6a06fc0190f8e)) (q (w 0x13dc1c8841f0262 0x37c1f4413190be 0x643e384f70262 0x1f3c31081ca81bf) (w 0x37c38283e30122 0x1f5400680170fce 0xc5c1fc87e50b82 0x21413c82a50602))) (q (q (w 0x16b411f82df0472 0xfa420f847c802f 0x217c06f8709002e 0x3400c87c709ee) (w 0xfe43f285c10faa 0x9e41528301062e 0x8fc2d682df0472 0x4ec2424017810a)) (q (w 0xfa41ff83db16f2 0x104428684a5072a 0x1f5400680170fae 0xa9418087e50b82) (w 0xb7c042827907f2 0x16b411f823904ae 0x12b454d8328801b 0xdfa00bc2e30d3e))))) (q (q (q (q (w 0x2c4188400d801a 0xf0c00a83c0810b 0x24621283d8802b 0x2c6214805507b5) (w 0x240a06fc4f51529 0xf82098c2310596 0xe0209dc43f0896 0x18044da41cb8c32)) (q (w 0x8ee16e8a7e8463 0x195212dc30916a1 0x82a12ec5ef05ba 0x19e2105c69f1092) (w 0x53a12fc4250ba2 0x1fc2056c14d015a 0x2e240054265857a 0xca62578441105a))) (q (q (w 0xcc611683070655 0xafa1bdc4e508f1 0x136c233438185a2 0x10e406484588723) (w 0xade2e982b68783 0xf0e1f386d707e5 0xcda1ecc5150509 0x3040974117822e)) (q (w 0x182c48043e38216 0x1c03343ef842e 0x9ac023801c80cf 0x86c2de801905ca) (w 0xfce16884f6803b 0x1f0a1fcc503141d 0xfac00543fb8d96 0x105437743ff880a)))) (q (q (q (w 0x10a61848bc68833 0x99432a82b50fe1 0x10e62e08960856b 0x30427181bd052d) (w 0x1cbc26087550ea2 0xaf40fb85e10f0a 0x8ec15589b10712 0x288c0a88575014a)) (q (w 0x85c2de8601067a 0x2c92060c2dd0032 0x104c0d141bd8936 0xb7430284388477) (w 0x3a42228a74857b 0x8620aec39502ba 0x2b459142198c06 0x77c3e4405380a6))) (q (q (w 0xe2617a87e883bf 0xcaa17dc42505f5 0x24543e444399066 0x2c9a232c0bf01e6) (w 0x44a23ec441095a 0x44e07d8b2716e2 0x2ac2080c1010f91 0x11fe0a781450902)) (q (w 0x1f1c242c0190fad 0x12ce00c87c68913 0x136e20b861310e5 0x139610388630fc1) (w 0xb3433b82cf04fa 0xab40a181410e26 0x287423c84f3110e 0x1f1c42f87d5113a)))))) (q (q (q (q (q (w 0x1b3c20b83e10032 0x6243c183e88283 0x11e430d81a903ca 0x1f5c37984190836) (w 0x136c36784170282 0x1bcc1a987828283 0x186c1f488050fae 0x504367841709b6)) (q (w 0x78c23c41438382 0x105c0a180190f8e 0x3bc0b841418282 0x2b1c3ea40ef86be) (w 0xf640a1c7cd0fb6 0x1f5c20880ef0686 0xfa432f8019008a 0x252c43987f70f8e))) (q (q (w 0x13dc04f8099143a 0x1a541f084db03b2 0x105c38c871b0c8a 0x1f43678141071e) (w 0x11e2022c41708f2 0x13741f44099882e 0x20c04c81a51296 0x1c6c34a8645008a)) (q (w 0x1b3c20b81410e32 0x27b4077404589b6 0x9fc0a140998de6 0xd941a1818b097a) (w 0x6bc04182cd0132 0x19b4334871b113a 0x10643c184430cc2 0x11741f084c30de6)))) (q (q (q (w 0x1b3c50e84250856 0x108c26d83e9082e 0xfa402887c7008a 0x109411b842309b6) (w 0x1b3c20b83e1008a 0x17bc48e87e080a3 0x1b3c50e83e110e6 0x2663ea87d7082e)) (q (w 0x11421280510836 0x114457081c0808b 0x13c404c4045808a 0x105c57084510842) (w 0x1160e080450d9e 0x81c1098a770f99 0x116022837e80a3 0x26614682911001))) (q (q (w 0x1ef2077c6d905e9 0x34a0a0c6510002 0x34e00087e91036 0x1f820a1c9e90ddd) (w 0xa2a0c4c7d50b7e 0x1ae15882ab00d6 0x1f920c5c2010bd9 0xf720d7c7d50b82)) (q (w 0x8a44444017802e 0xb3415941c18ac2 0x13ec03841d9863e 0x9fe2f786ea8453) (w 0x8a43eb885d0771 0x1f942de87e116fa 0xa3627d86ea8517 0x70401b87d70bde))))) (q (q (q (q (w 0x1f942de87e10516 0x2abc3de428b8b5a 0x2d1458784b707c2 0x16b401b895d0bde) (w 0xb8c32882df0df2 0x259a148c37f0612 0xab627d844f17da 0x1f84159c60b0519)) (q (w 0x71a148c28b0522 0x23940a342cf89ea 0x50427b809108a6 0x70407d87e1059e) (w 0x93c14887d710ba 0x2417180cd0742 0xdfc145828f0b5a 0xe140128a508013))) (q (q (w 0x1d9c1e882df019a 0x1f5c42e8b7d05f6 0x44c3f08257059e 0xa2c004885d0fae) (w 0x1f6a0a3c5ad06fe 0x100c1f587bd055a 0x1be420083930016 0x93e1bb865105be)) (q (w 0x1ef4148cbed08ad 0x13ec22786510df2 0x221c23842cf886a 0xb3c1e183f50cee) (w 0x1b5c1ae87db078e 0xa3c16f83e9071a 0x2fb437442cf86ee 0x1f7405187db0bde)))) (q (q (q (w 0x113c14782df01de 0xa42051c6d909f6 0xefa148c44f086a 0xab43ed82f58a42) (w 0x93c16780a30f7a 0xa3c32886f906ee 0x93e28088428147 0x93c05089450fa5)) (q (w 0xb7c37c87bd17da 0xdfc227828f0ca2 0x140429a424f8fb6 0x3bc1f081cd17da) (w 0x1b6417a87db049e 0x113c1bf828f0b5a 0x1aec37342cf89f6 0x1a64066415982b2))) (q (q (w 0x109417685130582 0x56616f815905f6 0x210a176c3d116ad 0x14040ac87bd17da) (w 0x13ec22786510df2 0x25143de41598fb6 0x2843e986510df2 0x2c416f82cf02b2)) (q (w 0x95c00481470146 0xdfc145828f0b5a 0xfa417680cc8143 0x2841f08a370d32) (w 0xb3c14782df02b2 0xdfc00480a30162 0xa2c0a385ad04ae 0xf5c027800a8143)))))))) (q (q (q (q (q (q (w 0x28c050832307d6 0xa2c1bf82df0b5a 0x2c2a004c1470012 0x13e2d683d5080e) (w 0x1f82050c27f0759 0x19ac146860b0732 0x9fc33940a38b5a 0x13ec14785ad0146)) (q (w 0xf341e480a106fe 0x51c27d837f0516 0x93c0a340a38012 0x2841458009096a) (w 0xddc02783cf00aa 0x214442f80a3055a 0x51c27d80090926 0xe2a004c37f0516))) (q (q (w 0x1e1c22b845901b6 0x13b421a817f00da 0x1560cb87c8809f 0x262d980090311) (w 0x1b6221841b08cd 0x2a9a050c2d90255 0x2b7401783ff07be 0x16419f8851074a)) (q (w 0xc8c16b82d316fa 0x1fa2017c7db080a 0x1a7c46f40a38896 0x174446483e90056) (w 0x2c62868411072a 0xec2095c43f0fd1 0xc5209dc3750276 0x51e02b80cb160a)))) (q (q (q (w 0x44a015c3e50055 0x1882089c44f10ba 0x20ec45084c51742 0x4c42528555118e) (w 0x16dc0e0827905be 0xdfc2d687e5035e 0x231c1ca88dc82b3 0xe54235417f8382)) (q (w 0x9e42b088c71812 0x5fc5a241978d3e 0x1354419417f8376 0xac1f480b90dae) (w 0x7ac2148abe835f 0xec422081af0db2 0x33416f828f06ea 0x5640cb817f1812))) (q (q (w 0x30641bf85ad04ae 0x4a609487ae819b 0x247a0acc4150fd1 0x11443f4417f8936) (w 0x6be05f8808832f 0xb6c0ddcac70fb5 0x1f5409d81eb846e 0x1f9406987e10162)) (q (w 0x2efa127c6db024e 0x1f5c127846d0822 0x43f480290032 0x93e03187d3035e) (w 0x43f488210051 0x3ba127c24f05f2 0x3be05887d503d6 0x1b5c24c81bb0275))))) (q (q (q (q (w 0x2c43ea80ef11ae 0x49c069843f0fc2 0x1fa401480190fae 0x2e62069c24f0002) (w 0xe543ea8047019a 0xa400c87d70fc2 0x1f9409080010fd2 0x93c00087e90052)) (q (w 0x1f9a069c7e701a6 0x2e62031c0d300c6 0x643eb80cd0252 0x1fa401482130632) (w 0x743f040d38002 0x34c00087e90052 0x2e2c13087d2803b 0x743f287e10816))) (q (q (w 0x18c01481c901a6 0x1f9200ec0010fd2 0x82c0ae4029808a 0x2184169894e80c7) (w 0x3be20d850881a7 0x486368861517c5 0x582094c55515e9 0x157c204413b85d6)) (q (w 0x5862e984b082bb 0x109a0ddc21d0419 0x8b414341c990be 0x4c613c813083d7) (w 0x4d2105c6df0775 0x125c14c41358002 0x93e19f8266841b 0x149a00fc5d3003d)))) (q (q (q (w 0x217c04842618d46 0x8c62de82308123 0xfe208bc6b3022d 0x12e40a14267892a) (w 0x7b625081ec8287 0x6e20fac21d03e9 0x16e408441b98ace 0x9fe25688308213)) (q (w 0x1fa2143c6b70fd1 0x1b643f4428b8dae 0xa6616f87e8851b 0x1fa2156c7210fd1) (w 0xa3c3f442cf8e16 0xb6e31f87e8851f 0x1fa216fc6450fd1 0xc5c3f442eb8e0e))) (q (q (w 0xbd629187e885db 0x1fa217cc5210fd1 0xdac3f442fb86da 0xc0618087e8862f) (w 0x1fa218fc4530fd1 0x1c5c3f443438e36 0xd7638c87e886a7 0x1fa21b5c7150fd1)) (q (w 0x5943e4436d8e3e 0x59e0b387c882cb 0x1f220b1c1630f91 0x3cc3e4416982d2) (w 0x3ae07587c881e7 0x1f22076c0ed0f91 0xd843e4436386c6 0x7760ee87c886c3)))))) (q (q (q (q (q (w 0x1f2207fc0ff0f91 0x75c3e440f181e2 0x6460c887c883af 0x1f220cac1950f91) (w 0x64c3e4418f831e 0x5c60bb81708327 0x7920b9c17702e5 0x5dc0f441e582ee)) (q (w 0xd9e0bb836683d3 0xda21b2c17706c9 0x232c008417782ee 0xdac1c0835c8023) (w 0xae405183b086d3 0xdd613d830106d6 0x2ee35280bb06ad 0xda21bfc89108d9))) (q (q (w 0xc5c1284381832e 0xe1620d859a84a3 0x26621c5c4b50481 0x118c14380a304fe) (w 0xb8c101427f8882 0x6b60da81ac8407 0x6d6146828b07d1 0x4ac0da838907d1)) (q (w 0xe2618f836e85c7 0x756051828703a9 0xe3e051828706d5 0xcb21c9c1650321) (w 0x1e8402a43a183e2 0xc24112832c80ab 0xeb61b086f2874b 0x95202ac05506fd)))) (q (q (q (w 0xe3c1d843b98612 0x62c15c43bb8526 0x62e14c83010516 0x1f3a1dfc28f06a5) (w 0xbe424643c3803a 0x178c30f83e9008a 0x1a7434b835d06a6 0x27440b88782878f)) (q (w 0x184c24683e905f2 0xf36351869d008a 0xae40188bfd0f99 0x6dc1b782c3059a) (w 0x187c2f1836b021a 0xd8c18d83c7079a 0x1a8437786f30002 0x2d64183869d0d2e))) (q (q (w 0xe741cb86a31712 0x643eb88c70f72 0xf0c184830b0016 0x16ec3ea42c3824e) (w 0x4d218dc7e50fc2 0x4d21cec7e100c2 0x2d643f3839d0312 0x1f5c46387b9072e)) (q (w 0xc24185800b0032 0x232161c2c30786 0x1f843f3808d8d86 0x277c3f2439d8fa6) (w 0xab43f087d50636 0xb0c000839d02b2 0xc1c3dc8b59072e 0x2c00c87d7118e))))) (q (q (q (q (w 0xb0e1e183090616 0xe5e3f380710fc9 0xd321cec2db0bd9 0xf0e40081550d9a) (w 0x1a941a982db0501 0x56448d83ac8503 0x1e840b7818e875b 0x106c448805482df)) (q (w 0x24618f809080ab 0x20a1e3c2ed09ed 0x21a168c2d105f6 0x21e1358263047a) (w 0x1f94030c5bd00c1 0x6241be8574847b 0x1f3410b860b0faa 0x217c26c41898fc2))) (q (q (w 0x8f40a081df079b 0x11dc0f8816e879f 0x106c02a80ef1056 0x5041e781890fae) (w 0x1f3c07987cd047a 0x1560ef87e1027e 0x50614c828b06e9 0x5640b7c3630de5)) (q (w 0x6263e787e71236 0x6243f383ad1365 0x16f43f2423d8fc2 0x15411e43758fc2) (w 0x8f600e87c680ab 0x4043e382c30551 0xeb602a84b30fae 0x1f6c1d681f103cd)))) (q (q (w 0x1f1c3eb81010a1e 0x15411e87cf0966 0x11dc1f9835c80ab 0x56448d80a3071e) (w 0x2460408090875b 0xe3a1e7c24107a5 0x7921e8c28b05b6 0xa340d684770946)) (w 0x118c25583d107d2 0x6b6051827f0882 0x12403b808f09a5 0x3bc7470f6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,222653386473476),(4,564555367452737661563838996509),(6,7046766631),(8,77380144857950869198807198),(9,46732801245213),(10,6571758233337705072125144948351046),(11,9224340427886139162726),(12,696345),(14,434201),(15,72846230055811618306039911),(16,8389304373),(17,574473397201542202150809305240),(18,1053962173867958469),(19,567041827809198087583638265958),(20,16979460192),(21,8892375604550803562701),(23,564564738398979342783054921814),(24,7268845924141365510277),(27,1062977070777671843),(28,16107503665),(29,14361780249),(31,6375776287),(32,508960089911664669),(34,16980516960),(37,65289890294399977131229320),(39,309515236545900149355470979101),(40,9335137994716477825061),(41,65289890294408774029615249),(42,1026913082473709596),(43,5704687621),(45,116561655931021),(46,974901),(47,68727060865116),(48,68727060865065),(49,1031441426146467993),(51,70124966383568784871956583),(53,267422251493515461807705399312),(54,986405426651365472),(55,1783494179029786700),(56,8389533788),(58,118211795427476),(59,4371117580002466491900441570683960732915146756),(60,463919145969852441),(61,1022435876964573286),(66,837768498751226005),(67,257514499533003873587399196685),(68,1867956),(69,8338770590665645785251),(70,8389435451),(72,77380144691290741729640544),(73,563005485335781417),(76,3320756239277878296580),(77,9076829517442761146470),(78,8707908163812030062738),(80,62129185562665),(81,122609975935072),(82,62129185300518),(84,564556274589981885982011711624),(86,7969822190145161552008),(87,1126021967331369107),(88,1085493418573504608),(89,14362566807),(90,55617266220857677604528260),(92,72846340952480183121256612),(93,5071211535724450982639746474795186),(96,4169419077549788733465),(97,131957302001883),(98,9445818464106740031689),(101,5704687635),(102,125908376428585),(103,105016045428898),(104,1058450378654703779),(105,60755016450748668550365236),(106,468430989652525097),(107,1474580),(110,9224340427884796362848),(111,563006584780038173),(113,25389360826428660365017092),(114,508966138500882505),(115,153825576535827973534757942901564036481028),(117,99515802738716),(118,117107988783132),(119,959374484917395552),(120,84122639835164),(121,99516071190556),(122,118211795656857),(126,508960090381549585),(127,117107988668444),(128,117110136283164),(130,53332152623112),(132,463910896545243159),(134,122610110759111),(137,8560320691627378516121),(139,5838880799),(144,1139541563380900010),(146,117112149622935),(148,972894629648416900),(149,141303418437728),(152,1031434827734229094),(154,327705),(155,128108473950310),(156,827445),(157,9445818463005349060753),(158,70124191552762045392953493),(159,1867829),(160,77379923325862104066211936),(161,140754468774106),(163,218258762801202),(164,65288230010875998232559764),(168,468429891751510052),(169,549471593487917085),(170,32039338390617948640468996),(172,141304223744096),(174,9335110974768183681225),(175,68727060832285),(176,1085496718181965993),(177,120407194820636),(178,102814740275228),(179,120406926319644),(180,120409073868828),(181,9076770979995400216723),(183,1153060609606459420),(184,837756402512576541),(185,981871590588432413),(186,3911115109377081909266),(187,138551150149661),(188,8449568162991865798759),(189,1031441426146468003),(190,8449581680389965389993),(191,4169401060405587550240),(192,1062975417483559014),(193,16845856894),(195,7969952807730374058132),(196,567521729212481564),(197,71335294344900143509127270),(198,75566940541929214843306116),(199,720660612707876892),(200,846764701211852828),(201,846764701211787292),(202,846761402274250780),(203,122610244370528),(204,60755311598653848641806438),(205,436899747295649815),(207,574473397053909695618212077732),(208,508963935249178629),(209,563012082808258601),(211,68726725288027),(214,633898145827805784143204974621),(215,1220661),(216,8449568162992671047782),(218,16845996158),(220,619041354936859380714661240935),(221,9445818462457472614502),(222,4169428084752130842692),(223,1474661),(224,8560320691627378516131),(225,215510788980769),(227,8389435484),(228,9445732875367754113120),(229,77380144857964065217855693),(231,70126146975193350909665413),(232,69218862391235961693569126),(234,968391031161602144),(235,88521357598748),(236,8892375587506024210534),(237,88521357598816),(238,88520954880028),(239,88520954478620),(240,409875950307147805),(241,88520954880096),(243,12482961433),(244,725166411089715229),(245,8449514108801690968217),(246,30528956027997586175893540),(248,103916399665180),(249,8389402701),(250,72846451632923182351319142),(252,68725986992187),(256,11476992167),(257,9224480037823038382182),(258,77380144785897670455730272),(261,1108009767845453971),(262,463918596079820822),(268,68727060832333),(270,132506789388390),(272,102816351010948),(276,68727060733981),(279,1031448572972048517),(280,62129185620009),(282,1031432078150107238),(283,13423403111),(285,4612194982366395572265),(286,1245237),(288,14362927207),(292,1153060604975497244),(293,92919941062758),(294,96218610196582),(295,69218825407669225529745510),(296,7047498501657552240766),(297,95668787273831),(298,95668720124007),(300,224308761567322),(301,1031427680908894356),(302,1067415241476603945),(303,77380144848955214816215136),(304,8449559148646590742674),(306,7449518127),(307,436899197473169440),(311,138003206545556),(314,92366024007753),(316,15369789542),(317,15772442726),(319,968391027940376672),(320,348490687091978783721290525890907181400167),(323,16577650814),(324,16107151419),(325,16846250110),(326,16846119038),(327,132507191197798),(328,436899747228983364),(329,9076870068534930620518),(330,8449455562006669238405),(332,16576921702),(334,1031443076219158681),(335,9076843043636752203878),(336,74357498213465677320437862),(338,9076870068534930358374),(340,6936791021115155873940),(342,141304224686206),(343,72845197051654290124554376),(345,68726255427613),(346,508966138500522031),(347,1085496718181867684),(348,9076870065234516426854),(350,563012082338439209),(351,1080995317913337959),(353,1466393),(354,11476983911),(355,6014115999072938770436),(356,132506789159014),(357,128108474212454),(359,141303284752510),(360,1076465326852538494),(361,128106594902118),(362,140754468872421),(363,16577650790),(365,132507192090750),(367,132507191599230),(369,8892384597999451160672),(371,57181382975496),(373,141303821623422),(374,131403384602726),(375,468429889805295654),(377,1153060609002528949),(378,122609976205438),(380,122610245099646),(381,105015911112830),(382,9335160512713541959782),(384,131407411134566),(385,64873736347667),(390,7859213803088084369505),(395,105015911243902),(397,131956697792617),(399,122606217838688),(401,118210990497894),(403,128106460668006),(404,118211795501209),(408,8449451060056510767252),(409,311318),(412,334875402033254179493035650723655016906791),(413,55530236485657),(414,62129185759305),(416,1031441426146426982),(417,1153052361390276734),(419,1062975417483550822),(420,3959767066),(421,7181131829),(423,6644260890),(424,17181941948),(425,9445859000902036734078),(430,9445859000900962992254),(432,139100906020892),(433,139100905971740),(434,103916332548125),(435,138551150198813),(436,633900867054719691905198702695),(437,9445859000902036996222),(438,9224480053219892379774),(440,1062975419631042662),(441,1139536613565079654),(442,131956697014313),(445,5192891136857074405424652233080928),(447,972894630654976028),(448,5192915902912263716085738505035872),(450,959382179619274780),(452,8228108146669547143264),(453,977391633413906535),(454,1085496717242605670),(455,9445858996502446194784),(456,972894630990594196),(457,6936818032815973228572),(459,16913399900),(460,1062977070777794662),(462,75566756119536571266711678),(464,6899897532967468302364),(466,846776247090700436),(467,77380587633862829611196548),(470,76473634861605287680262240),(471,9076870066881837711462),(473,14362271847),(474,74357498213472274188902502),(476,815249950523056231),(477,42540367076656659825509152104693678176),(478,9076870068531105128550),(479,77380476935391134193008742),(480,414379549934198803),(481,262466260096014295605673345028),(482,140754468430005),(483,8818268830894268399712),(486,9445818443761143980128),(487,65289890402512759688331367),(492,70124486732196820519288935),(494,9224389968582357172326),(497,3247018787734594723859),(502,72845197051658138817953945),(503,563007134804705321),(504,8560320693827207323829),(507,8449568162991865888916),(509,4353913542086423437362),(510,1031423831812808851),(517,17249050865),(519,3726638666391285768221),(520,119311307448416),(525,119311307055200),(526,9335083928428387672217),(527,114912724066400),(530,132505178546272),(532,9224480048271284674723),(534,941364485729419361),(536,1080978823225409633),(539,26295833830207998751014916),(540,8449437547608159715474),(541,4353868500592994476102),(542,4353827965996116385811),(557,122609573568608),(560,119311441272928),(562,54709538712340401603911753),(568,1153040265822601312),(569,1153043564894748768),(570,35666780062882019517128729),(571,1153043564894355552),(572,1153043564357484640),(574,1031442526463664276),(575,67404403565994764556976264),(578,1736729),(579,32040260867456312847515652),(580,1736856),(582,977398780306587745),(583,46732801359901),(584,977398781112287329),(594,1062975420436652134),(596,8449568162992670687328),(601,1245269),(603,1108009768114151602),(604,2072827),(607,7969952807728494837896),(608,32039855012065095822385156),(611,62129789796453),(613,8449577176790941769861),(614,262473817026242664836754456580),(615,31435797966661145585754117),(619,7859218298442515480729),(623,42540164210465825568775194574746419296),(626,1026911431662673993),(629,9445705853770459652192),(635,95668317397088),(638,68727060668445),(639,60755311598650549368701024),(642,9224480048271284723875),(643,4807495641106408451694105835487380),(646,1031444725486919776),(662,103365434834968),(664,25389397733427606867582994),(681,3726688208735562776580),(682,117112149655684),(683,3800475185030400983044),(684,279805582039147798201369141266),(695,4169450604950028886052),(718,968358040913584221),(760,508965588745101348),(761,8389533803),(794,5704687645),(817,1135038513643356337),(830,8449581680390569140357),(896,4353854988144777797654),(920,216056316706820),(923,218255339962372),(928,224852409729028),(929,828761848245592211),(936,213858098855952),(943,3252501),(946,7932915196147468017815),(947,120411020501140),(950,62129319518244),(958,216061149134924),(959,3219755),(961,1139532766214004890),(963,3252549),(965,279806488991789448598548226052),(967,217710416576588),(989,1058449279075770522),(990,141295700803680),(992,7859155233203050152083),(994,14160674900),(1013,1031443076219551945),(1014,3579078226250094084125),(1015,4169401058205892870173),(1018,508963939410526255),(1020,99517145063570),(1023,8389492795),(1024,3911115109376611991556),(1026,12819316881),(1028,434196),(1030,815249400431583365),(1031,227798800581602881124507484176),(1032,125355601207443),(1033,6912622633),(1037,6778429481),(1040,3557179433),(1046,118761551241363),(1049,125906229436562),(1052,99517815996548),(1053,12148170884),(1062,279807093713012228540479176734),(1063,8449514108801221181593),(1064,119310501748822),(1065,101716973527080),(1070,119310501748820),(1071,119310501748832),(1072,101716168220724),(1073,463926292661215268),(1077,132506788896870),(1080,118211795427356),(1084,1153060609606656197),(1086,7919329318),(1089,77380144857950867521085542),(1091,12819243169),(1095,12550824068),(1096,117108257234972),(1099,140754468872380),(1105,103357582999576),(1108,70124745022643749386526856),(1113,103366241099929),(1118,508966138500882449),(1120,131403519107230),(1123,117110136389781),(1125,132503030800542),(1127,120411020501188),(1130,8560320698775009304709),(1131,1053968221517553861),(1134,120410819035284),(1135,1031443076219551949),(1137,122607426191521),(1143,463926290177925156),(1145,8389533755),(1150,3959857193),(1160,887259710033141780),(1165,16980598910),(1167,4169401060405654659104),(1168,6912696361),(1171,508962288934920233),(1174,5838880793),(1177,434212),(1179,5838954521),(1180,1024107),(1182,454911396825079828),(1185,139104999669869),(1194,16040419490),(1197,12080291869),(1200,4169450606599229481008),(1203,563000536862466116),(1205,434217),(1207,414379550068875284),(1208,9076798002144061104275),(1218,9076770979996205891679),(1226,9224480051571094864050),(1230,999919527893885082),(1237,70126147164364328548991108),(1240,486411302160539665),(1261,1837526928593756245),(1264,508962289740226601),(1268,139104127590618),(1272,139103993372860),(1276,1376309),(1289,468400752277372933),(1290,743151116342337574),(1291,4169401060405654298641),(1292,486445941138989091),(1298,125909316288644),(1299,57177826205731),(1312,9224480046622621212819),(1318,131402915176610),(1319,563007134804754473),(1320,1022435876964696212),(1324,26374201348),(1325,62129320009769),(1326,1058448727910678691),(1327,3246811622151735681029),(1342,4169401058206430109728),(1353,4353854988144777797702),(1354,68726389702697),(1355,534854781291756143354450206856),(1367,68726725287965),(1371,125909316518055),(1387,8449545644995675234437),(1390,7969822189595405746312),(1392,139104396091610),(1393,125905424130194),(1397,436889298781020180),(1399,508966138433806372),(1404,1067478470241067140),(1411,8854874055127880769568),(1414,7859263336088862007444),(1431,140754468831358),(1432,508963385493471268),(1433,72846488526425624830746772),(1436,8744815141316914987162),(1441,9334867734200427798569),(1442,132507057823962),(1443,68726255525965),(1451,9445818464106941358256),(1452,1031441424669900933),(1457,140754468438203),(1460,1139513522411446420),(1463,9335137994716478873769),(1468,1031443076219478164),(1470,99516675203221),(1480,125908511531209),(1486,95668787273893),(1495,77380587593335931865243849),(1498,8634107670671801335956),(1526,116554742833239),(1528,465520165232348025495503577126),(1537,1351733),(1540,109958210052137),(1548,1474601),(1549,1053959424484868244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2488151 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c3f0821b0025 0x17a009c7d700aa 0x243f0405f89f6 0x13ec3f083ef0013) (w 0x23e00987d700aa 0x1df4398815709a1 0x15d403b86830706 0x289c26785f10ade)) (q (w 0xb6410b801904d6 0xdac2808a5b0c02 0x1de52d8299086a 0x1bbc238841f0c3d) (w 0x1dc176830109ee 0x249c3ea885f14b6 0x1f8448d80450fca 0x13dc275808280ef))) (q (q (w 0x2aa0abc85f05da 0x115439b8155022a 0x17c42ba878f070e 0xf143e982ff1432) (w 0x10d403b84e709f2 0x1f9430082170fb6 0xeb203bc7e1008a 0x1f5442f8077050e)) (q (w 0x1143f28375124e 0x1f843eb80550fce 0x11ca009c08f0026 0x17c3f34077832e) (w 0x4c0ac812b0fca 0x1f1c3f087d700aa 0xae2009c7d70032 0xec414c841b00f6)))) (q (q (q (w 0xb2403d82a480bf 0xa3c177823900be 0x85c20d88ef0532 0x243f282d901ea) (w 0x1543f08061037e 0x206c3e740098026 0xddc2ba405f8fc2 0x85c30080ef00f7)) (q (w 0x4c3f085bd00be 0x17c01487e680bf 0x8f43e740098012 0x1a2c0068a4e8053) (w 0x1f6c088892d0666 0x1843e387e5035a 0x15400487e10026 0x1563f080610f7a))) (q (q (w 0x10c023803d01cd 0x16f416c821705ce 0x3743ed403d8c02 0xf143e989371242) (w 0x1543e387e71236 0x10e00980090052 0x113c021803d0f79 0x243e380130fc2)) (q (w 0x6cc27f40098f9a 0xe3c168835c8027 0xf605182870306 0x1fe2021c1e30409) (w 0x7c4197819102ca 0x17e3ff87d280ab 0x182c0ef80f300aa 0x2a5c27f40558fc2))))) (q (q (q (q (w 0x152030c05910be 0x4e43e788610566 0x220a02ac7e10012 0x1543f3408f851e) (w 0x1f5c00c87c70fae 0xd4c18f815680ab 0xa640ac891b06ba 0x45406d85528157)) (q (w 0x24f40f0840f0ada 0xdf43598435066e 0x18043ea831b092e 0xbfc37081890fc2) (w 0x228c3e7835f0fa6 0x1143f287db027e 0x1543eb801904ae 0xf3c0cc40dd8012))) (q (q (w 0x52c07b832515f2 0xcd419b8239020e 0xc7c030845b0dde 0x218435981591236) (w 0x1f3c1af87d305fe 0x95c3ed813f1146 0x2406e805910be 0x1f5c00c80550f8e)) (q (w 0x55c0ed801281cf 0x246c14c80ab06d6 0x88c266401382b2 0x2bbc2b68243022a) (w 0x1a3c19a83370d9a 0x1acc21a860107f6 0x39c009855105fe 0xd7c3e988610fc2)))) (q (q (q (w 0x1f6c09f88a30f9e 0x1f1c12b80450fca 0x2402a87d70032 0x221c14240e781ba) (w 0x16416980ab049a 0x3dc025415589ee 0xf3c0aa4005800a 0x217c18f806108b6)) (q (w 0x16bc073404b80b2 0x141d3804b0026 0x218406e885f00b2 0x246c3f0813f0f9e) (w 0x1f1c02287e502b2 0x2402a87d70032 0xa1c23083ac800b 0x1f5c00c87c7000a))) (q (q (w 0x3ec0c3400580aa 0x106c09c87cf10c2 0x1600280090fc2 0x4e12b81350f8d) (w 0x1f6a002c0050012 0x26083811104fe 0x12e07d841b04dd 0xa64145830106a5)) (q (w 0x2bc0b884dc80ab 0x18614684430ece 0x1f9c3eb84ed038d 0xd52057c7e1000a) (w 0x3760c1830703e2 0x153c2a882990d49 0x15cc00d84c081cf 0x2d1c34182b10126)))))) (q (q (q (q (q (w 0xb6449c86e5034e 0x1f84227860b042e 0x1f343f380af000a 0x24e15687e48037) (w 0x2be14782c9175d 0xefa006c00d10f9 0x2e7415c40f78532 0x44614c82cf062e)) (q (w 0x8040fe89550571 0x1134191811101ba 0x20442b7854f01ce 0x85c48d8307065a) (w 0x3cc3f0860106c6 0x37632880c30532 0x21c1a7815b0f15 0x17c41358231001e))) (q (q (w 0xb6415881510ade 0x3e30085bd042e 0x3c3e980dd0de9 0x9243e387d514b6) (w 0xd8c48d87e113c2 0x3e002801b0112 0x1f84043c33d0fa9 0x12ec03d846c81bb)) (q (w 0x3c08087c701ba 0x85c00285bd0c02 0x5ba007c0890fc2 0x3c03dc91b0126) (w 0x54a007c01b0112 0x1d4414b83050d9a 0x1d143bf87310efa 0x1a40fb80490e8e)))) (q (q (q (w 0x29432a82bb0bc2 0x26c415582b102a2 0x85c16c80a104d6 0x1f8400786010b7a) (w 0x85c16c88ee80d3 0xea40ec836e8143 0x12543598a93078a 0x140407b81b70fb6)) (q (w 0xa6448d828f06d6 0xbe41c683e8814b 0x1f5416480af014a 0xa64147836b03da) (w 0x13bc10b891b0142 0x2243f087d70fca 0x1a4049800f000a 0x45c03540a18036))) (q (q (w 0x2b843ed89b10992 0xbfc37780f50bde 0xd7c3e982d91236 0x85c05087e5112e) (w 0x1f1c00780890fc2 0x3e00d80690126 0x49c1b181010551 0x1f5c00e87cf0586)) (q (w 0x6c3f080c10032 0x1f52034c00f000a 0x24843ed833b002e 0xd7c3e982c3126e) (w 0x1a404987e5112e 0x7400c87cf0fae 0x3c00d891b0fc2 0x75c041400f8f9a))))) (q (q (q (q (w 0x142c380401783ba 0x26143ed401b8336 0x5fc29b84930f8a 0x8dc3ea8413123e) (w 0x5fc14387da803b 0xd6a00ec7d5003a 0x2343e9406985f6 0x1f840df88b303e2)) (q (w 0xa8a046c7e7001e 0xd5c1ac83170bd6 0x2860c181650d4a 0xd5c14382fb0245) (w 0x15540b287c10142 0xcb41d2822b0ff2 0x1ffc3e9818303e2 0x1f1c3eb82c30202))) (q (q (w 0x182c0df808d0966 0x23600787e10fce 0x2861b183130a59 0x1a94175835503cd) (w 0x943ed85e70bca 0x4a42358507095a 0xcb4061822b0aaa 0x4040b786f5074a)) (q (w 0x28400c82c30fae 0x2241b1807b0ca2 0x96046891b001e 0x6a405e869506b9) (w 0xc7405481a50356 0xa0c46583250ff2 0xcfc02c85d7050a 0x19941a9408d801e)))) (q (q (q (w 0xa0c0a2827d110e 0xcac34b883b009a 0x24c3f2833f1236 0x934069842c8143) (w 0x232c041808f16ae 0x3dc1b58805036e 0x23e14c886b051e 0xd4a052c8a907b1)) (q (w 0x1a5c32f8255059a 0x8ac40680670062 0x2b8446e83a3000e 0x23c19f8b2f0c36) (w 0x1f9404988b306be 0x1400783131236 0x2fc4b7403181f6 0x5340a2849310a2))) (q (q (w 0x29446588870366 0x175c02c8089067e 0x9400284ef001e 0x1404249853280cf) (w 0x441a180ad080e 0x1fc04082df03d2 0xcfc1f683d90ff2 0x4627785d700b2)) (q (w 0x234141811b0ff1 0x3c2eb8059067e 0xf6c1c583d4811b 0x29433686ee814b) (w 0x23412a8007074e 0x19c00882e91196 0x23c01281cd089e 0x246c04988b306be))))))) (q (q (q (q (q (q (w 0x16400280890626 0x1e00787e50bae 0x2b74570813b03d1 0x217407d84d70ece) (w 0x1402c80070fae 0x1f94044833f004a 0x512003c093001e 0x9f2008c1b30352)) (q (w 0x53c16684910eca 0x440f4836f028a 0x218a033c805067e 0x13441d832b040e) (w 0x23c19f87e100ce 0xc4c48d88b306be 0x94002844f001e 0x9b413b80a080cf))) (q (q (w 0x232c008c1b30022 0x3c3f2833f00ce 0xd72033c7d50126 0x2b74248828705ea) (w 0x83408e87da811b 0x9f2050c1070ff2 0x1fc050832b0772 0xcfc0a7814b03d2)) (q (w 0x89418e82808143 0xcc41c40a59236 0x21e405287430656 0x20c1f48145012a) (w 0xb6c17c847b0902 0xa1c1a9835d05be 0x9404680a10922 0x22cc1af808f067e)))) (q (q (q (w 0x1400783131236 0xb7c23f88e3089e 0x20ec1a9835d009a 0x13943a1832b0d2e) (w 0xcfc3f0846500ce 0x24c459835f011e 0x224189891b0fca 0x1c3ea8005001e)) (q (w 0x232c19f80108067 0x69405e40118fca 0x1fe418e80a90236 0x238c23f4067867e) (w 0x1d0c195869706ba 0x22cc19f891b00ce 0x13405a4067801e 0xba4465801100ce))) (q (q (w 0x1f5c07d8b0d0062 0x1f9404980070066 0x1e044800f067e 0x189440780c90785) (w 0x88c26388bd0706 0x16bc3fa856d0422 0x13bc300855115de 0x1aa008c1cd05fe)) (q (w 0xf041fd8387090e 0xa441338a1714fa 0x1acc5f684350036 0x1f4c17f8011005e) (w 0x113c27788b306be 0xb843f08601039a 0x217407d84be8023 0x9402c80110fae))))) (q (q (q (q (w 0x14044800f067e 0x1f840038087000e 0x1e0078013000a 0x1f9c3058aaf0049) (w 0x1600287e1000e 0xa6413d83010549 0x3e07f800a800f 0x4635282870919)) (q (w 0x3a002c0010009 0x45421b400f81da 0x4a408183908037 0xbe2178478804b) (w 0x12018c0a701c5 0x60c1ee40338ad6 0x19e0028279060e 0xe6c14783010c41))) (q (q (w 0x8b40c085810526 0x1414c8279026e 0xe6c0da83dc80d7 0x1ac2c083410762) (w 0x1413c8137045a 0xa341458bb480d7 0xcac41984450d4a 0xec2043c0050202)) (q (w 0x2abc1ee85ef094a 0xa3c01581b50526 0x9e427a8397043a 0x22600282c30532) (w 0x71419580bf0259 0x22425487d5008e 0x1f3413c8299010e 0x1400082c300d6)))) (q (q (q (w 0x234103826a811b 0x12a400487d5008e 0x33416c80870112 0xb0c03587cd068a) (w 0x9e400087cf0532 0x6c2004c005024e 0xf7435283b1088a 0xa3c01581b50526)) (q (w 0x1414c8279043a 0x2600487e680d7 0x8b41fe88390655 0x9e409b88d5067e) (w 0x2a043c00501f6 0xc2c18483b10996 0x1ac08982930d46 0xa6413c821d051e))) (q (q (w 0x3ec0e8406b800a 0x15e41494089800a 0xec4046c3010316 0x9e41bf80f511ae) (w 0x106c0448299010e 0x23e00280fb00da 0xec4077808d11ad 0xa64043827900ce)) (q (w 0x1407d806d0112 0xd9c12d829c80cf 0xaf420d808f00ce 0x2243ea87cd0fca) (w 0x3ec043800100d6 0x1400487cf0f8e 0x160c0c588d68013 0x1f9a033c00504f2)))))) (q (q (q (q (q (w 0x12ec5bc40098012 0x1754002406b800a 0x23e1ca8004811b 0x1204ac22d0009) (w 0x174c00240a18c2e 0x29e01985c2814b 0x12054c5850009 0x15fc00240ad8b06)) (q (w 0x2d62be8004815f 0x1205ec39f0009 0xe6c00240c18af6 0x3262bb80048187) (w 0x12069c61d0009 0x89c00240dd8ba2 0x39e2bc800481c7 0x12076c5810009))) (q (q (w 0x213c00240ef8c2a 0x3de46a800481eb 0x1207fc7eb0009 0x27a40024103932a) (w 0x44616a8004820f 0x12089c9f10009 0x2b5c002411596de 0x46e5c88004822f)) (q (w 0x1208ec8d70009 0x26ac00241238cfa 0x4d659980048253 0x1201bc0370009) (w 0x107400241399066 0x4fe14e80048277 0x1204ec09d0009 0x5f400240238046)))) (q (q (q (w 0x3160628004829b 0x120a7c1b10009 0x8740024151846a 0x5565bc800482a7) (w 0x120abc3410009 0x26c002415b8596 0x5be1b880048137 0x120bec3470009)) (q (w 0xe64002417f833e 0x66613c80048313 0x120c0c1810009 0x4dc002419b875e) (w 0x67e1b98004826f 0x120d2c2950009 0x73c002417982f2 0x6a61178004834f))) (q (q (w 0x120aec15d0009 0x93c00241ab87e2 0x6de0fa80048363 0x120dfc3fd0009) (w 0xfdc00241c789be 0x5860b08004839f 0x120ddc1bb0009 0x143400240b98172)) (q (w 0x7e00f800483a3 0x120e5c1cb0009 0x12940024027804e 0x76617e800483af) (w 0x120f0c1eb0009 0x984002417b82f6 0x79e282800483cb 0x120f4cae30009))))) (q (q (q (q (w 0xcc400241318262 0x7b612f800483d7 0x1200ac0330029 0x10a400241f5968a) (w 0x7f623e800483ef 0x12031c0630009 0x96c00242058872 0x84615b8004841b)) (q (w 0x13a0e0c1c10009 0x33400240338066 0x3365ac8004809f 0x12090c1210009) (w 0x2c4002405180a2 0x50e0a180048163 0x1210bc8df0009 0x2894002402b8056))) (q (q (w 0x1655b80048437 0x79a10ec1f70015 0x30c31042238dbe 0x6640c080ed0bc6) (w 0xbe426e4225826e 0x1d9c005848d02ce 0x220b3c555051a 0x2943f24227847a)) (q (w 0x89e3708226814b 0x212115c2ad0221 0x76401681ff111e 0x23c083844311ba) (w 0x53a042c15703ae 0x7042aa81d90616 0x2160ad80850262 0x4742218a410439)))) (q (q (q (w 0x2540c0815101de 0x12e40cc813701ee 0x41c0ac86ee829f 0x7643ed8443020a) (w 0x1f3402382c307ba 0x1f3c042814f0faa 0x1f1c00082990332 0x21611387e70972)) (q (w 0x110c2aa810702f9 0x4160cc813701ee 0xfa2042c23d0109 0x6640a9802b036e) (w 0xa7c5268292829f 0x8841ee41b78332 0x7fe0cb847683af 0x82c11181230015))) (q (q (w 0x75c1d8421d8886 0x21403180f7077a 0xdb20ebc1990526 0x87412884bb021a) (w 0x75c0a784430446 0xa3c0a98293054a 0x60c14c80850332 0x894071818c821b)) (q (w 0x66409b80f703ae 0x17b207bc1830532 0xbe405c83e90182 0xc44074897108d2) (w 0x11041ee82030542 0xa940da83b1095e 0xa3c0a9802b0526 0xae14c80850332)))))))) (q (q (q (q (q (q (q (w 0x3dc074c8210f99 0xc4c17b8001021a 0xb411940f78012 0x18c0ab806b03f6) (w 0xa3c0a9802b054a 0xa2414c80850332 0x2418980f70fa6 0x1a004c0010fce)) (q (w 0x66a015c14102b6 0x102c088402d849a 0x57446783e880c7 0x23c25d815b033e) (w 0x6da07bc009010a 0x50a086c29f0406 0x47c0b8411183fe 0x21c441687830916))) (q (q (w 0x110425782f9043a 0x4dc0be82a0823f 0x3e406641418332 0x4360cc810c81f3) (w 0x1bd408980d307d1 0x3bc0c541138972 0x334005414f8332 0x110c52081d903ee)) (q (w 0x21407d84b90332 0x4e4069806682af 0x3ec2358c1b088a 0x53c14c8157023a) (w 0x77a033c085010e 0x65c10e81db00c2 0x1860ac814303fe 0x17404d823910f9)))) (q (q (q (w 0x66408f83b10f9e 0x3e444787d301ee 0x2422181d9010a 0xc62043c0010532) (w 0x26e07388dd017e 0x23741bb833910f9 0x26c37a83651122 0x434027821305ba)) (q (w 0x223c3e980870f9a 0x1f6c1d880f90936 0x664221811f03b2 0x104c02e84b9010a) (w 0x243e780630fca 0x414c80f70faa 0xc040a085ec810f 0x7640f4811d061e))) (q (q (w 0x4dc08281810312 0x41c14c84b90332 0x404380e90012 0x20ea043c7cf05ee) (w 0x12bc22083dd0246 0x2425c80850332 0x26c1d880668137 0x2404280890002)) (q (w 0x414c806080cf 0x66403380870836 0x5ba004c009010a 0x6640ad8323076a) (w 0x2540c0406185ae 0x20c0b1819280cf 0xbb4016408380e6 0x25c09e402d8532))))) (q (q (q (q (w 0x64c0c880e30496 0x66410581690016 0x120c1494085826e 0x3cc00b81450cc6) (w 0x21e0cc80ed0802 0x20340bf830706cd 0x1340d38491010e 0x92c0058131004e)) (q (w 0x2419f81b1037e 0x9e09b809500ce 0xc5c12880070545 0x11240b280bb06b2) (w 0x1f9a026c20d03ca 0x1f3c00487d70042 0xa640168026810f 0x3cc0f8804c804f))) (q (q (w 0x6640c186a50012 0x1254019404d8532 0x2abc2f780610fb6 0x1f1c01387e7009a) (w 0x243eb80190002 0x4c441d815b076e 0x8ec3f24033810e 0x2d2030c5ad02a6)) (q (w 0x2abc2f7896706ee 0x1f542508061009a 0x7e43e983070066 0x1f1c04380270f9a) (w 0x1f9c27680010032 0x9e00487d70332 0x20a019c4b90de9 0x5c0198107010a)))) (q (q (q (w 0x66401681a9047a 0x67c3e780010532 0x9a026c02706c2 0x13407440618066) (w 0x1f5c4ad87cf05ee 0xad4123404d8012 0x1de43d980a710fa 0x5bc3f280030bde)) (q (w 0x15c1038051041e 0x66412b89330196 0x17400480270fae 0x1343e983b70f9e) (w 0xc8c223810c8007 0x23f43e6405182b6 0x1343e987cf0006 0x16c078818e8007))) (q (q (w 0x8f40a88129002e 0x41c0b4820b03d2 0x240cc83610066 0xc3e78299004e) (w 0x5e000802d026e 0xb63e78c030301 0xd2c3db82650c75 0x17bc17081470cb2)) (q (w 0x1f5c00b87d3005a 0x104c17b80090002 0x1f543e780630fca 0x1f5c24780270006) (w 0xe3e782f70012 0x27e200bc36116c5 0x228a001c7cf0006 0xc4c0048257090a)))))) (q (q (q (q (q (w 0x2904083402d8006 0x66409880610016 0x3cc10682990972 0x1f5c00080190f8e) (w 0xc01383630012 0x1364a189608067 0xb9401987d50b82 0x8ac3f2802d0f9a)) (q (w 0x401384b906c6 0x4c4005402d8006 0x6c4020824b0faa 0x41c00c8a410f8e) (w 0x66408a80670fca 0x9c25c80090fae 0xb400180010532 0x2fc24a89108067))) (q (q (w 0x4e40f287db01da 0x6640898a4100a2 0xcc3eb84ef0972 0x4c441d81d902b6) (w 0x9c00082990006 0x52a02dc009005a 0xc8405b83cb0792 0x62404e8325076a)) (q (w 0x643e3819902de 0x56c00487d70066 0xc098883b03b2 0x16c0008299004e) (w 0x188c006825c80c3 0x1f943ed836b0d66 0x2843768051096e 0xd7c3e98061020e)))) (q (q (q (w 0x664098883b00b6 0x43e682990972 0xe0198003004e 0x1f5411584a1160d) (w 0xb427781cd0006 0x243eb80270002 0xa3c09583ba8007 0x6d2006c2990332)) (q (w 0x664147812b0396 0x6ec171400d801a 0x4ac0068425018a 0xe4a006c28f02a6) (w 0xc1c0d2800b01d6 0x7c4079820d03be 0x1540cb83e8804f 0x56414c84b906ba))) (q (q (w 0x12e406986ee805b 0x1c10081208067 0xf1c1b540078602 0xa6425c819708ee) (w 0xc9c003405182b2 0xae0ac814f0056 0x21c302802700bd 0xc000800d0fca)) (q (w 0x1f5c00c87c70fce 0x1f5c3f282290012 0xc000800d0012 0x65c1bd40278fce) (w 0x41c402805103be 0x5c377802d0912 0xcc25c800d0012 0xc013800102b2))))) (q (q (q (q (w 0x38c0678120805b 0x1bc40b78301000e 0x2ac028810707d2 0xcc25c815b10be) (w 0xc013800102b2 0x2431a87d6800f 0x11e2016c7cf005a 0x2014176842f09ee)) (q (w 0xa640cb835d06d6 0x56401984b9001a 0xfa4033802a801b 0x1f1c003800d020e) (w 0xcc01683c50032 0x1f5c000802702b2 0x7a2001c0090006 0x23c0e7846b088a))) (q (q (w 0x792003c17b001e 0x22440aa4009888a 0x4040aa400d8976 0xeac00a400f8822) (w 0x7d408e80a88033 0xae4098002804f 0x442016c0e30171 0xf9c1c040518836)) (q (w 0x4041d040558006 0x24060846a80b7 0x12e4080832d0dea 0x59c08e400986c6) (w 0x401b80a9017a 0xc1c02d405f8202 0x186208814c80b7 0x18e047808d0151)))) (q (q (q (w 0x1d9a033c43d0a61 0xfa406484430022 0x254052816100be 0x30c0da80290202) (w 0x6d408140118002 0xa1c220821707d2 0x6ac235405f8002 0x90400380238046)) (q (w 0x40404781fd01ba 0xc32041c0030052 0x194401481010022 0xc457540118106) (w 0x9ac0998209042a 0x1f3413a82d9008e 0xc4c04187d50022 0xb0c01481d3089e))) (q (q (w 0x14ac23a40118006 0x11ac0d1884d0866 0x1f34027807109c2 0x7f41d987db000e) (w 0x18141708101011e 0x243f380110fca 0x1e00182c30052 0x1f5430285b501c9)) (q (w 0x4400387e70fca 0xc16180290012 0x9040098022800f 0x3740e088c703fa) (w 0x26001808f0052 0x5ec08388c711b9 0x23c014809500c6 0x24845b487d28023))))))) (q (q (q (q (q (q (w 0xc01487cd068a 0x20042fa884c8047 0x231c09781ef021e 0x13c52f8023017e) (w 0xf8c3f680110f9a 0x57c3f787db0fce 0x243f282e10236 0xc00381d30052)) (q (w 0x74c0848132800f 0x4c3e68003008e 0x1f6a003c0070faa 0x127425387d50236) (w 0x1e24487c7000e 0x189401284e9058d 0x195427e86eb14be 0x18143ed804f07c6))) (q (q (w 0x71402f87cd0072 0x74420880610fca 0x1c01480b1001e 0x1f6a004c0030586) (w 0x1c11b81d500f2 0xc00487d50002 0x5543ea40098f8e 0x1d9c02f87db093e)) (q (w 0x3e16180090926 0x1f54008c49f0fb5 0x1f943de80b1035a 0x4b2009c0070002) (w 0xf4c40080350216 0x68c32a84070c4a 0x1f142d682410342 0x3fc0e0811b0f9a)))) (q (q (q (w 0x124c227808f00c2 0x13f446381ef017e 0x1c427480070c0a 0x2400982e1038a) (w 0xc014800f0202 0x1f540ea8010801f 0x1c000800f046e 0x263e380030012)) (q (w 0x41c02a82870075 0x1141e286ef0fa6 0x43f384b902b2 0x1c00487c70052) (w 0x2609380078912 0x1d9c10d802d0015 0x1104257812302d6 0x1c0068237050e))) (q (q (w 0x10f4070400f8006 0x1d7c4998809043e 0x2449c805d00de 0x19c404401183e6) (w 0x1f6c1d580108027 0x1f343ea80a5001e 0x1f94227800d0f9e 0x3600380030002)) (q (w 0x9c2648259155d 0x81c10782110e82 0x202418a80d9018e 0x1f3c3e680a505ee) (w 0x1f6a006c7e5001a 0x1f5424d800f80ea 0x1c00687cd02f2 0x3c003400d8006))))) (q (q (q (q (w 0x3660c800c801f 0x34008c0bf01ad 0xc2098018801b 0x1e3c3c380148033) (w 0x104c2da85f30432 0xeac02e843b0006 0x1c200ac49b0006 0x1f5400a87db0b3a)) (q (w 0x3422787cd02f2 0x25ac00180070f9e 0x20e4102400d8f9e 0x1f940df801f067e) (w 0x20ea00ac003000e 0x214c04a832b019a 0x1c011c0fb0f9a 0x1f4c50a805a804b))) (q (q (w 0xb64027823f1242 0x1fb2013c003004a 0xc0c00781750936 0xa9c09a81850faa) (w 0x1f942f785fb0c1e 0x7340af8aaf04c6 0x1ac411f802709ea 0x3ec012804f05b2)) (q (w 0x360038003001a 0x1f92007c06b000d 0x1f9c00080298456 0x4c18a402d801a) (w 0x1f3c00482f700ba 0x21c43ed83ab0936 0x113c448800f0faa 0x79a007c0070006)))) (q (q (q (w 0x1f6c3e28329050e 0x4e0038001089e 0x1e1c009849b0031 0x138c37a878f06ca) (w 0x7431285ef0c0e 0x16d4209865b12c2 0x113c3e681790faa 0x343f384b90002)) (q (w 0x3c0e6802d05c2 0x1db2007c0070006 0x1f3c016800f0426 0x343f3400f8006) (w 0x4e19f8186801b 0x660038023001d 0x3400c804f1685 0x1c001800f01f6))) (q (q (w 0x2e408e8a50801b 0x34036841b0422 0x78c0e3400f800e 0x5640a18051032e) (w 0x110c003800d008a 0x660ac81430066 0x3ec006841b0025 0x5cc59c4013800e)) (q (w 0x297412982cd0102 0x3c41681e8803b 0x343f2841b014a 0xb6406a400f800e) (w 0x1f5400787cd04ea 0x343e787e50162 0xbec0b9400f8006 0xfa400587bb01a2)))))) (q (q (q (q (q (w 0xe1410b812302ee 0x1c000800d0836 0x9c413984be8047 0x2bc056811d14ba) (w 0x1a7c006806d0836 0x474236402d800e 0x1c006806d0836 0x4940d98b388063)) (q (w 0xc452e81490166 0x106c04584f7005a 0x340bc823703aa 0x1c351869f0002) (w 0x7a4011813f0006 0x23cc3e9806d0836 0x1f9c007896b0f9a 0x20b4003800d0f9e))) (q (q (w 0x44003800d0836 0x40068018801f 0x6e41b3832c8023 0x48c1f4883b0016) (w 0x12c20d8385042e 0x3ec009800d00da 0xc008800f0272 0xa6c1c44019800e)) (q (w 0xe740dc835306d6 0x2b409f811d05b6 0x4e400c869f0d2a 0x1ef4009804b0836) (w 0x1b43f281f50002 0x34008800f01f6 0x106c41680070006 0x2a011c007001a)))) (q (q (q (w 0x48c00c8621003a 0x34036841b042e 0x1f4c18380270ca2 0x4c01280231242) (w 0x44007813901f6 0x4fa005c0070006 0x66003800d0836 0x12c05681b90239)) (q (w 0x24843e9800d00da 0x4e407d8013004a 0x6434f8011001e 0x2e00380030016) (w 0x64005801d0061 0x9c006806d0272 0x9449087d3060e 0x4400780fb0026))) (q (q (w 0x106c41680070006 0x1f5c005c007001a 0xbe4223899c801b 0x10c408b8072801f) (w 0x1c0c8819503ba 0x4e35880028023 0x46200cc4fb0019 0x16d4001401d8012)) (q (w 0x961d580028047 0xa013c23f0005 0x1654001402d8b6e 0xd622b800c8063) (w 0x3201cc4590019 0x36c006403b88be 0x260048048808f 0x32024c059000d))))) (q (q (q (q (w 0x1284006404b892e 0x146276800c809f 0xa02cc4950019 0x914001405b8486) (w 0x18621a800c80bf 0x32031c4ef0019 0x2484001406786f2 0x1b6429800680d7)) (q (w 0xa037c0f5000d 0xa039c00d0ab2 0x276c00640758aae 0x206598800280f3) (w 0xa041cb7d000d 0x22cc00340858eda 0x226065800c810f 0x32045c13b000d))) (q (q (w 0xafc00140418082 0x25e1208002811f 0xa04dc2c50005 0x95400140a19812) (w 0x2a642f8006814f 0x32055c1db000d 0x118400340af8c6a 0x2ce0df80068163)) (q (w 0xa05ac1c9000d 0x3200fc007003e 0x784003405780ae 0x2e606f8002816f) (w 0xa05dc1bd0005 0x123c00640bd952a 0x30e1e0800c8183 0x32062c1f90019)))) (q (q (q (w 0x77c003400d8042 0xe1b480028043 0x1a063c0f3000d 0x14c00340438086) (w 0x3261e6800680a7 0x1a005c00b0251 0x10c01e40078122 0x64038403d8146)) (q (w 0x7c10d81148087 0x343e740718166 0xbe4001400d8fce 0x414381b507d2) (w 0x4014800c8007 0x41c0b4800e8053 0x41b084b90dea 0x10343668098801f))) (q (q (w 0x67429b834d0692 0x70c03c801d007e 0x1d04398834b0ec6 0x22402b805b00be) (w 0xbdc02e887d066e 0x1f4a00ec0290f9e 0x34237801d001e 0x3e3e782f70182)) (q (w 0x34c0b481af0021 0x194425c86f5020e 0x3c04b896b0f9a 0xbdc060800d06c2) (w 0x3f2008c0290f9e 0x6c1a5874100f2 0x22402b805b00be 0x443e9887d066e))))))))) (q (q (q (q (q (w 0x17400787db00b2 0x3e01487cf05ee 0xd8401184b90099 0xbdc17080c1001a) (w 0x3c3ea80290f9e 0x22403980ba8023 0x1f4c00e80250876 0x3c3ea804f0022)) (q (w 0x3e01487cf00ba 0x3c0ac80af002d 0x4600087cf001a 0x1fc402808f0685) (w 0x7fc23c80a9085e 0x1bbc08380ef032e 0xcc00883650042 0x1944007815906a2))) (q (q (w 0x400684b90052 0x21c05e87cc801b 0x1f32007c00d03e2 0x1ac008c00d002a) (w 0x1f9c028800f0fa6 0x400680c700f6 0x1f341038084801f 0xc1c0f88087065a)) (q (w 0x3e006800f018e 0x21c1b180c50fcd 0x3400787d30f9a 0x3e00787d300d6) (w 0xabc04d816d00d1 0x2c0fa806f0092 0x7c041821b006e 0x440598095014a)))) (q (q (q (w 0xc1c3f287cd00da 0x2e00680010306 0xbca00ac0b9001d 0x2c00a87e70126) (w 0x5e000800d0fca 0x1c400dc367010d 0x5c3e9806b0f9a 0x5e00687e5001e)) (q (w 0x1b4045815f0fcd 0x760068017001e 0x243a38a590055 0xcb405f818500ca) (w 0x284c1348041040e 0x543f3835f0102 0xc1c00e802d004e 0xb840078063039a))) (q (q (w 0xea004c00d002e 0x8141bb8493017e 0xc24076809f00a6 0x29c00282f10006) (w 0xb0407780d30dda 0x1bc05b8367013a 0x2cc04a8087011a 0x1043e6806d0faa)) (q (w 0x18c00487d300d6 0x3400b8651001e 0xc1c0f88bf08007 0x1600682d9018e) (w 0x14004c06b0fa5 0x9c06480a1000b 0x1ef406380210022 0x400680030fca))))) (q (q (q (q (w 0x1f34005801a801f 0x3400787e5008a 0x1dc0fa400b8006 0x2a43f284250f7a) (w 0x322008c0010006 0x440f6866f1182 0x1ef406e8425000e 0x1e00080030fca)) (q (w 0x1ef43f280b10079 0xc2008c0010006 0x9c00980ad0a9e 0x1d40184015804a) (w 0x9c00981f50992 0x4c50a80148027 0xd4023837700ce 0x12c01280c30072))) (q (q (w 0x6400887db00c2 0xb643f280450fce 0x1c05087d5004e 0x3c00580090006) (w 0x1f4c47987e6800f 0x1b404381eb06c6 0x3406380070f9a 0xb401380048017)) (q (w 0x1f9a002c0070016 0x14003808b0086 0x2d2005c00d00da 0xb041788107032e) (w 0x23403780b7013a 0x400181590166 0x12e4377400f801a 0x14005836702b2)))) (q (q (w 0xc00087cd010e 0x2ac0174011801a 0x1a5426e817100fa 0x440838055032e) (w 0x12e40ac8033001e 0x2cc043800b06ce 0x1400386510f9a 0x2e00680010006)) (q (w 0x1600380430009 0x3400181590789 0x143f380090002 0x16) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h28 h30 h31 h32 h33 h58 h60 h64 h91 h110 h122 h124 h160
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2488151 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u65 Z849 65),(R u101 Z1937 101),(R u22 Z2766 22)⟩,⟨(R u71 Z330 71),Z1019,Z2203,(R u57 Z2922 57)⟩,⟨Z485,(R u57 (R u27 Z1250 27) 57),Z2382,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),Z1728,(R Z2591 u122 122),Z3524⟩⟩,⟨⟨(R Z61 u130 130),(R u22 Z882 22),Z2049,(R Z2803 u86 86)⟩,⟨(R u71 Z369 71),(R (R Z1070 u69 69) u86 86),Z2234,(R u121 Z2943 121)⟩,⟨(R (R Z540 u67 67) u91 91),Z1325,Z2420,Z3292⟩,⟨(R u7 Z723 7),(R Z1760 u97 97),Z2641,Z3743⟩⟩,⟨⟨Z157,(R u27 Z928 27),(R u121 Z2093 121),Z2837⟩,⟨Z441,(R u71 Z1161 71),(R Z2272 u124 124),(R u57 Z3111 57)⟩,⟨Z590,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2479,Z3327⟩,⟨(R u32 Z764 32),(R Z1839 u164 164),Z2666,Z3854⟩⟩,⟨⟨Z258,(R (R Z991 u28 28) u148 148),Z2145,Z2888⟩,⟨Z462,(R u32 (R u22 Z1197 22) 32),Z2332,Z3158⟩,⟨Z628,Z1536,(R u121 Z2523 121),Z3417⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2716 37),(R (R Z4155 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u22 Z865 22),Z2022,Z2770⟩,⟨(R u7 Z338 7),Z1023,Z2218,(R u57 Z2926 57)⟩,⟨(R u27 Z496 27),(R u121 Z1270 121),Z2388,Z3245⟩,⟨Z681,(R Z1734 u33 33),Z2601,Z3645⟩⟩,⟨⟨(R u65 Z67 65),Z899,Z2056,Z2810⟩,⟨(R u1 Z398 1),(R (R (R u22 Z1097 22) u30 30) u150 150),(R Z2248 u60 60),(R u57 Z3010 57)⟩,⟨Z548,(R Z1337 u122 122),Z2435,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u71 Z739 71),Z1765,Z2645,Z3755⟩⟩,⟨⟨(R Z163 u3 3),Z944,(R u121 Z2106 121),Z2850⟩,⟨Z447,(R u71 Z1169 71),Z2276,(R u57 Z3118 57)⟩,⟨Z595,(R (R (R Z1468 u30 30) u31 31) u157 157),(R Z2485 u110 110),Z3353⟩,⟨(R u32 Z772 32),Z1846,Z2677,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z995 u28 28) u148 148),(R Z2167 u122 122),Z2897⟩,⟨Z470,Z1215,Z2339,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z635,(R (R Z1552 u86 86) u96 96),(R Z2537 u97 97),Z3430⟩,⟨(R Z808 u96 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101),(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u22 Z871 22),Z2027,Z2780⟩,⟨(R u7 Z344 7),(R u22 Z1032 22),Z2222,(R u121 Z2935 121)⟩,⟨(R u27 Z503 27),(R Z1282 u91 91),Z2401,Z3253⟩,⟨(R Z701 u110 110),Z1750,(R Z2615 u179 179),Z3666⟩⟩,⟨⟨(R u65 Z71 65),Z910,(R Z2061 u103 103),Z2817⟩,⟨(R u65 Z421 65),(R (R (R u22 Z1102 22) u30 30) u150 150),Z2254,(R u57 (R u27 Z3014 27) 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R u27 Z1355 27),(R (R Z2456 u64 64) u176 176),Z3319⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2650,Z3774⟩⟩,⟨⟨Z183,(R (R Z964 u67 67) u91 91),Z2124,Z2859⟩,⟨Z453,(R u71 Z1175 71),(R Z2299 u173 173),(R u121 Z3136 121)⟩,⟨Z599,Z1475,(R u57 Z2490 57),Z3382⟩,⟨Z776,Z1865,Z2685,Z4053⟩⟩,⟨⟨Z291,Z1005,Z2177,Z2907⟩,⟨Z477,(R (R Z1232 u86 86) u96 96),Z2343,(R Z3206 u122 122)⟩,⟨(R Z646 u69 69),(R (R Z1601 u91 91) u96 96),(R (R Z2565 u58 58) u178 178),Z3449⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),Z2754,(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z878,Z2031,Z2791⟩,⟨(R u71 Z365 71),Z1060,Z2227,(R u121 Z2939 121)⟩,⟨(R Z515 u3 3),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2411,Z3260⟩,⟨Z705,Z1754,Z2630,Z3691⟩⟩,⟨⟨Z153,Z917,(R u57 Z2074 57),(R Z2830 u39 39)⟩,⟨(R u65 Z430 65),(R u7 Z1141 7),Z2262,(R u121 Z3039 121)⟩,⟨Z582,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R Z2460 u64 64) u176 176),Z3323⟩,⟨Z754,Z1825,Z2657,Z3822⟩⟩,⟨⟨Z187,Z973,(R (R Z2140 u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨Z457,(R u32 (R u22 Z1193 22) 32),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨Z609,Z1498,(R u57 Z2503 57),Z3388⟩,⟨Z788,Z1869,(R Z2697 u124 124),Z4142⟩⟩,⟨⟨(R u7 Z314 7),Z1010,(R Z2195 u171 171),Z2911⟩,⟨Z481,(R u57 Z1242 57),Z2347,Z3211⟩,⟨Z653,Z1723,Z2579,Z3505⟩,⟨(R Z833 u145 145),(R u37 Z1912 37),(R u22 Z2760 22),(R Z833 u145 145)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u65 Z851 65),(R u101 Z1938 101),Z2767⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1020,Z2205,(R u57 Z2923 57)⟩,⟨Z486,(R u57 (R u27 Z1251 27) 57),Z2383,(R (R Z3237 u31 31) u191 191)⟩,⟨(R (R Z677 u30 30) u142 142),Z1729,(R Z2592 u122 122),Z3613⟩⟩,⟨⟨(R u65 Z63 65),(R u22 Z883 22),Z2051,Z2806⟩,⟨(R u71 Z370 71),(R (R Z1072 u69 69) u86 86),Z2236,(R u121 Z2944 121)⟩,⟨(R (R Z544 u67 67) u91 91),Z1328,Z2427,Z3293⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1761 u97 97),Z2642,Z3752⟩⟩,⟨⟨Z158,(R u27 Z932 27),(R u121 Z2096 121),Z2839⟩,⟨Z443,(R u71 Z1163 71),(R Z2273 u124 124),(R u57 Z3112 57)⟩,⟨Z591,(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z2482 u110 110),Z3328⟩,⟨(R u32 Z768 32),(R Z1843 u164 164),(R Z2671 u60 60),Z3866⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z992 u28 28) u148 148),Z2158,Z2889⟩,⟨Z465,(R u32 Z1199 32),Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z629,Z1545,(R u121 Z2525 121),Z3424⟩,⟨Z802,(R u101 Z1891 101),(R u101 Z2729 101),(R (R Z4159 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z866,Z2023,(R u22 Z2771 22)⟩,⟨(R u7 Z339 7),(R u22 Z1025 22),Z2219,(R u57 Z2927 57)⟩,⟨Z497,(R u121 Z1271 121),Z2389,Z3246⟩,⟨Z684,(R Z1735 u33 33),Z2607,Z3661⟩⟩,⟨⟨(R u65 Z68 65),Z904,Z2057,Z2811⟩,⟨(R Z410 u137 137),(R (R (R u22 Z1098 22) u30 30) u150 150),Z2250,(R u57 Z3011 57)⟩,⟨Z555,(R Z1338 u122 122),Z2437,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u71 Z740 71),Z1773,Z2646,Z3756⟩⟩,⟨⟨(R Z164 u3 3),Z947,(R u121 Z2109 121),(R Z2855 u103 103)⟩,⟨Z450,(R u71 Z1171 71),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨Z596,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2486,Z3359⟩,⟨Z773,Z1848,Z2679,Z3995⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z996 u28 28) u148 148),(R (R Z2168 u110 110) u122 122),Z2900⟩,⟨Z472,Z1227,Z2340,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z638,Z1594,Z2541,Z3443⟩,⟨(R Z809 u96 96),Z1905,(R u101 Z2745 101),(R Z809 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u22 Z875 22),Z2028,Z2781⟩,⟨(R Z360 u136 136),Z1036,Z2223,(R u121 Z2936 121)⟩,⟨(R u27 Z505 27),Z1288,(R Z2404 u39 39),Z3255⟩,⟨(R Z702 u110 110),Z1751,(R Z2616 u179 179),Z3670⟩⟩,⟨⟨Z87,(R Z911 u86 86),Z2064,Z2821⟩,⟨(R u65 Z424 65),Z1129,Z2256,(R u57 (R u27 Z3015 27) 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R u27 Z1362 27) u28 28) u31 31) u155 155),(R Z2457 u176 176),Z3320⟩,⟨(R u71 Z748 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2651,Z3799⟩⟩,⟨⟨Z184,(R (R Z968 u67 67) u91 91),Z2126,Z2862⟩,⟨Z454,Z1177,(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨Z602,Z1476,(R u57 Z2493 57),Z3384⟩,⟨(R u32 Z777 32),Z1866,Z2686,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1006,(R Z2191 u171 171),Z2908⟩,⟨Z478,(R (R Z1234 u86 86) u96 96),Z2344,(R (R Z3207 u110 110) u122 122)⟩,⟨(R Z647 u69 69),(R (R Z1602 u91 91) u96 96),(R (R Z2566 u58 58) u178 178),Z3500⟩,⟨(R u1 Z817 1),(R u37 Z1909 37),Z2755,(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z879,(R Z2033 u39 39),Z2793⟩,⟨(R u71 Z366 71),Z1062,Z2228,(R u121 Z2940 121)⟩,⟨Z520,Z1315,Z2412,Z3261⟩,⟨(R u7 Z710 7),Z1755,Z2632,Z3696⟩⟩,⟨⟨Z154,(R u27 Z919 27),(R u57 Z2076 57),(R Z2832 u39 39)⟩,⟨(R u65 Z431 65),(R u7 Z1145 7),Z2264,Z3105⟩,⟨Z583,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u155 155),(R (R Z2461 u64 64) u176 176),Z3324⟩,⟨Z758,Z1830,Z2659,Z3823⟩⟩,⟨⟨(R Z188 u67 67),Z974,(R (R Z2141 u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨Z458,(R u22 Z1194 22),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨Z615,Z1499,(R Z2511 u33 33),Z3390⟩,⟨Z791,Z1870,(R u37 Z2703 37),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1011,Z2197,(R u57 Z2919 57)⟩,⟨Z482,(R u57 Z1244 57),Z2348,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z657,Z1724,Z2586,Z3506⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R u22 Z2762 22),(R u65 Z840 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z859,(R u101 Z1941 101),(R u22 Z2768 22)⟩,⟨Z334,Z1021,Z2207,(R u57 Z2924 57)⟩,⟨Z487,(R u57 Z1254 57),Z2385,Z3239⟩,⟨(R (R Z678 u30 30) u142 142),Z1730,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨(R u65 Z64 65),Z892,Z2054,Z2807⟩,⟨Z387,(R u22 Z1083 22),Z2238,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z545 u67 67) u91 91),Z1331,(R Z2430 u103 103),Z3298⟩,⟨(R u71 Z733 71),(R Z1762 u97 97),Z2643,Z3753⟩⟩,⟨⟨Z159,(R u27 Z935 27),(R u121 Z2100 121),Z2841⟩,⟨Z444,(R u71 Z1165 71),(R Z2274 u124 124),(R u57 Z3116 57)⟩,⟨Z593,(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z2483 u110 110),Z3351⟩,⟨(R u32 Z770 32),(R Z1844 u164 164),Z2674,Z3868⟩⟩,⟨⟨(R u22 Z261 22),(R Z993 u148 148),(R (R Z2164 u110 110) u122 122),Z2892⟩,⟨Z467,(R u32 Z1200 32),Z2335,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z631,(R (R Z1547 u86 86) u96 96),(R u121 Z2529 121),Z3427⟩,⟨(R Z805 u96 96),(R u101 Z1892 101),(R u101 Z2732 101),(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z868,Z2025,(R u22 Z2772 22)⟩,⟨(R u7 Z340 7),(R u22 Z1028 22),Z2220,(R u57 Z2928 57)⟩,⟨(R u27 Z499 27),(R u121 Z1279 121),Z2392,Z3247⟩,⟨Z690,(R Z1737 u33 33),Z2610,Z3663⟩⟩,⟨⟨(R u65 Z69 65),Z905,(R Z2059 u103 103),Z2813⟩,⟨(R u65 Z415 65),(R (R (R u22 Z1100 22) u30 30) u150 150),Z2251,(R u57 (R u27 Z3012 27) 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1339 u122 122),Z2440,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u71 Z742 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2647,Z3757⟩⟩,⟨⟨Z181,Z950,(R Z2112 u97 97),(R Z2856 u103 103)⟩,⟨Z451,(R u71 Z1172 71),(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨Z597,(R (R (R Z1470 u30 30) u31 31) u157 157),(R Z2487 u110 110),Z3372⟩,⟨(R u32 Z774 32),Z1849,Z2680,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R Z269 u5 5),Z1002,(R (R Z2169 u110 110) u122 122),Z2901⟩,⟨Z473,(R (R Z1229 u86 86) u96 96),Z2341,Z3199⟩,⟨Z641,Z1595,(R (R Z2562 u58 58) u178 178),Z3445⟩,⟨(R Z810 u96 96),(R u37 Z1906 37),Z2748,(R Z810 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u22 Z876 22),Z2029,Z2784⟩,⟨(R u71 Z362 71),Z1038,Z2224,(R u121 Z2937 121)⟩,⟨(R u27 Z509 27),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2408 u39 39),Z3258⟩,⟨(R Z703 u110 110),Z1752,(R Z2618 u179 179),Z3689⟩⟩,⟨⟨Z141,(R Z913 u86 86),(R u57 Z2067 57),Z2824⟩,⟨(R u65 Z427 65),(R u7 Z1135 7),Z2258,(R u121 Z3036 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u155 155),(R (R Z2458 u64 64) u176 176),Z3321⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2653,Z3820⟩⟩,⟨⟨Z185,(R (R Z969 u67 67) u91 91),Z2135,(R (R Z2881 u64 64) u184 184)⟩,⟨Z455,(R u22 Z1183 22),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨Z605,Z1495,(R u57 Z2497 57),Z3385⟩,⟨(R u32 Z778 32),Z1867,Z2689,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),Z1007,(R Z2193 u171 171),Z2909⟩,⟨Z479,Z1235,Z2345,(R (R Z3209 u110 110) u122 122)⟩,⟨(R Z651 u69 69),(R (R Z1604 u91 91) u96 96),(R (R Z2567 u58 58) u178 178),Z3501⟩,⟨(R u1 Z821 1),(R u37 Z1910 37),(R u22 Z2757 22),(R u1 Z821 1)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z880,(R Z2034 u39 39),Z2796⟩,⟨(R u71 Z367 71),Z1064,Z2230,(R u121 Z2941 121)⟩,⟨Z523,Z1319,Z2414,Z3262⟩,⟨(R u7 Z716 7),Z1756,Z2636,Z3703⟩⟩,⟨⟨Z155,(R u27 Z922 27),(R u57 Z2080 57),Z2833⟩,⟨Z436,(R u7 Z1148 7),Z2267,(R u57 Z3106 57)⟩,⟨Z586,(R (R (R u27 Z1367 27) u31 31) u155 155),Z2467,Z3325⟩,⟨Z759,Z1831,Z2660,Z3824⟩⟩,⟨⟨(R Z189 u67 67),Z977,(R (R Z2142 u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨Z459,(R u22 Z1195 22),(R Z2325 u110 110),(R u121 Z3149 121)⟩,⟨(R Z621 u5 5),Z1532,(R u121 Z2516 121),Z3412⟩,⟨Z795,(R u37 Z1876 37),(R u37 Z2706 37),Z4146⟩⟩,⟨⟨(R u71 Z320 71),Z1017,Z2198,(R u57 Z2920 57)⟩,⟨Z483,(R u57 Z1245 57),Z2349,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R (R Z673 u30 30) u142 142),Z1726,(R Z2588 u122 122),Z3517⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z2764,(R u65 Z843 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z864,Z2011,(R u22 Z2769 22)⟩,⟨(R u7 Z335 7),Z1022,Z2217,(R u57 Z2925 57)⟩,⟨Z493,(R u121 Z1268 121),Z2386,Z3244⟩,⟨Z679,Z1732,Z2594,Z3635⟩⟩,⟨⟨(R u65 Z65 65),Z894,Z2055,Z2808⟩,⟨(R u1 Z389 1),(R u22 Z1095 22),Z2241,Z2999⟩,⟨Z546,(R Z1336 u122 122),(R Z2432 u103 103),Z3304⟩,⟨(R u71 Z736 71),(R Z1763 u97 97),Z2644,Z3754⟩⟩,⟨⟨Z161,(R Z940 u3 3),(R u121 Z2102 121),Z2843⟩,⟨Z446,(R u71 Z1167 71),(R Z2275 u124 124),(R u57 Z3117 57)⟩,⟨Z594,Z1447,(R Z2484 u110 110),Z3352⟩,⟨Z771,Z1845,Z2676,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨Z262,(R (R Z994 u28 28) u148 148),(R (R Z2166 u110 110) u122 122),Z2896⟩,⟨Z469,(R u32 Z1202 32),Z2336,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z632,(R (R Z1550 u86 86) u96 96),(R u121 Z2532 121),Z3428⟩,⟨(R Z807 u96 96),(R u101 Z1901 101),(R u101 Z2736 101),(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u22 Z869 22),Z2026,(R u22 Z2773 22)⟩,⟨(R u7 Z341 7),(R u22 Z1030 22),Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z500,(R u121 Z1280 121),Z2394,Z3252⟩,⟨(R Z700 u110 110),Z1749,Z2613,Z3665⟩⟩,⟨⟨(R u65 Z70 65),Z906,(R Z2060 u103 103),Z2815⟩,⟨(R u65 Z418 65),(R (R (R u22 Z1101 22) u30 30) u150 150),Z2253,(R u57 Z3013 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1340 u122 122),Z2446,Z3317⟩,⟨(R u71 Z745 71),Z1799,Z2648,Z3769⟩⟩,⟨⟨Z182,Z956,Z2117,(R Z2858 u103 103)⟩,⟨Z452,(R u71 Z1174 71),(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨Z598,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2488,Z3380⟩,⟨(R u32 Z775 32),Z1862,Z2683,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z288,Z1004,Z2170,Z2906⟩,⟨Z476,(R (R Z1230 u86 86) u96 96),Z2342,(R (R Z3205 u110 110) u122 122)⟩,⟨Z644,(R (R Z1600 u91 91) u96 96),(R (R Z2563 u58 58) u178 178),Z3446⟩,⟨Z811,(R u37 Z1907 37),Z2753,Z811⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u22 Z877 22),Z2030,Z2790⟩,⟨(R u71 Z363 71),(R Z1049 u5 5),Z2225,(R u121 Z2938 121)⟩,⟨(R u27 Z512 27),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2409,Z3259⟩,⟨(R Z704 u110 110),Z1753,Z2626,Z3690⟩⟩,⟨⟨Z152,(R Z915 u86 86),(R u57 Z2070 57),(R Z2829 u39 39)⟩,⟨(R u65 Z428 65),(R u7 Z1139 7),Z2260,(R u121 Z3037 121)⟩,⟨Z581,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u155 155),(R (R Z2459 u64 64) u176 176),Z3322⟩,⟨(R u71 Z751 71),Z1818,Z2654,Z3821⟩⟩,⟨⟨Z186,Z970,(R (R Z2138 u58 58) u170 170),(R Z2882 u184 184)⟩,⟨Z456,(R u32 Z1191 32),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨Z606,Z1496,(R u57 Z2499 57),Z3386⟩,⟨Z785,Z1868,Z2692,(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z1008,(R Z2194 u171 171),Z2910⟩,⟨Z480,(R u57 (R u27 Z1239 27) 57),Z2346,(R (R Z3210 u110 110) u122 122)⟩,⟨Z652,Z1712,Z2573,Z3503⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z2758,(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u22 Z881 22),Z2048,(R Z2802 u86 86)⟩,⟨(R u71 Z368 71),Z1067,Z2232,(R u121 Z2942 121)⟩,⟨Z526,Z1320,Z2418,Z3263⟩,⟨(R u7 Z720 7),Z1758,Z2639,Z3727⟩⟩,⟨⟨Z156,(R u27 Z926 27),(R Z2086 u33 33),Z2834⟩,⟨Z440,(R (R Z1151 u31 31) u151 151),(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨Z588,Z1434,Z2470,Z3326⟩,⟨(R u32 Z761 32),Z1837,Z2663,Z3825⟩⟩,⟨⟨Z247,Z980,(R (R Z2143 u58 58) u170 170),Z2886⟩,⟨Z460,(R u32 (R u22 Z1196 22) 32),Z2330,(R u121 Z3150 121)⟩,⟨(R Z625 u5 5),Z1533,(R u121 Z2519 121),Z3415⟩,⟨Z797,(R u37 Z1885 37),(R u37 Z2710 37),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z1018,Z2201,(R u57 Z2921 57)⟩,⟨Z484,(R u57 (R u27 Z1248 27) 57),Z2353,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R (R Z675 u30 30) u142 142),Z1727,(R Z2589 u122 122),Z3519⟩,⟨(R u65 Z845 65),(R u101 Z1934 101),Z2765,(R u65 Z845 65)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
