import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 999917328870719638) (lf 3195139)) (node (lf 1433745) (lf 12013838485) (lf 123710025195735) (lf 3522881)) (node (lf 118209782145171) (lf 105015575691422) (lf 66527500509225) (lf 3416479)) (node (lf 794657) (lf 5436448837) (lf 13577312605488242360368) (lf 12214362166))) (node (node (node (lf 2483200005) (lf 131956831289446) (lf 2483200005) (lf 2483200005)) (lf 3288637453) (lf 66526426865689) (lf 3162383)) (node (lf 14026940553) (lf 101717107859607) (lf 1013431976714698912) (lf 3375445)) (node (lf 88520954912905) (lf 46734412128261) (lf 16712016041) (lf 1597575)) (node (lf 12013838499) (lf 1712209) (lf 1728691) (lf 13893058618))) (node (node (lf 1122313) (lf 8781505959783715651750) (lf 14698569883) (lf 3424537)) (node (lf 7748434236364146507923) (lf 16711622809) (lf 15235326117) (lf 3440993)) (node (lf 1812111373) (lf 8486430125394151096454) (lf 7584194667) (lf 16912449543)) (node (lf 1368103) (lf 8855378520966094717072) (lf 16846250171) (lf 15033172035))) (node (node (lf 92919001391241) (lf 131953275027624) (lf 139103053766869) (lf 3391789)) (node (lf 954846693886673028) (lf 4228309023) (lf 128108608413863) (lf 3441009)) (node (lf 10671579287) (lf 1044945627757707400) (lf 7584211047) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 120960574963908) (lf 1153060609606779068) (lf 131954818023496)))) (node (node (node (node (lf 1597573) (lf 131955623329876) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 48934106603545) (lf 3293443)) (node (lf 1433759) (lf 12684927125) (lf 1843297) (lf 3342663)) (node (lf 7896026205551422750854) (lf 175926021586976) (lf 15638257865) (lf 3383707)) (node (lf 6509830161) (lf 14027432133) (lf 132507057660081) (lf 13893025846))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 1351139265060569100) (lf 66526426767385) (lf 3293455)) (node (lf 7674638256168252833928) (lf 855785096552530070) (lf 1153045214430625952) (lf 3424599)) (node (lf 828750302635278484) (lf 117111478853765) (lf 136904835670185) (lf 1695879)) (node (lf 15235113123) (lf 62128917192781) (lf 1024085) (lf 126456320278586))) (node (node (lf 22541666164741) (lf 401449) (lf 68725987057755) (lf 3391773)) (node (lf 5704425491) (lf 172627486793770) (lf 15906414757) (lf 3539297)) (node (lf 1279072873855795220) (lf 57729796874249) (lf 8389501005) (lf 102264782405656)) (node (lf 56628540153895) (lf 14295916691) (lf 208915598770268) (lf 16107044931))) (node (node (lf 7379382255801213173892) (lf 1532083) (lf 139103053717709) (lf 3473719)) (node (lf 30238650343447) (lf 34638576148527) (lf 1071984270166769830) (lf 3539313)) (node (lf 14966579351) (lf 12175328519692063703106) (lf 7449960495) (lf 13087604776)) (node (lf 22542605918217) (lf 120960574849172) (lf 25636487262) (lf 14228774996)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 7181131819) (lf 66526426882121) (lf 3416479)) (node (lf 1187857) (lf 103366039732372) (lf 12986944728738600452128) (lf 3539273)) (node (lf 10330573015638421454868) (lf 581699) (lf 132506789404841) (lf 3539327)) (node (lf 123156108132504) (lf 663631) (lf 9445818464107209818288) (lf 126456051843126))) (node (node (lf 73735) (lf 12819243183) (lf 1558297154291458074) (lf 3490065)) (node (lf 1234000593027235859) (lf 12416639145) (lf 15772475619) (lf 3359067)) (node (lf 1269787) (lf 7822338331541218279556) (lf 7449960491) (lf 14362402902)) (node (lf 2751766533) (lf 53331750363153) (lf 17181909224) (lf 13422362691))) (node (node (lf 40133852274697) (lf 925745) (lf 6510321749) (lf 3211559)) (node (lf 5704425477) (lf 9224227824150620029082) (lf 129757540286628) (lf 3506535)) (node (lf 1302559) (lf 99135754527527676485861384) (lf 16980517101) (lf 10201194520)) (node (lf 88859811120685952352403462) (lf 8043744303020015894674) (lf 139105067180221) (lf 16912449603))) (node (node (lf 5167521805) (lf 12282388643) (lf 53332690034775) (lf 3391803)) (node (lf 47832447049751) (lf 4228341791) (lf 62129454243913) (lf 3449251)) (node (lf 2214846489) (lf 1925325) (lf 132507192090799) (lf 116559507521576)) (node (lf 10920940892388331929636) (lf 1540282755513507910) (lf 141304224751857) (lf 15034081376)))) (node (node (node (node (lf 872488965) (lf 126458870415456) (lf 872488965) (lf 872488965)) (lf 128654538793122) (lf 66526963769429) (lf 3547567)) (node (lf 5435957257) (lf 170428463505446) (lf 123710025212065) (lf 3342667)) (node (lf 88520954929301) (lf 1859779) (lf 16712081641) (lf 11275395112)) (node (lf 2617548835) (lf 1712335) (lf 2056403) (lf 12482797626))) (node (node (lf 1122439) (lf 16040452267) (lf 14832853147) (lf 3277079)) (node (lf 14161191059) (lf 136901614297257) (lf 15638225093) (lf 3318163)) (node (lf 120409073868947) (lf 98531217785703672605851654) (lf 16040943787) (lf 15436144742)) (node (lf 11342749829) (lf 132506252353741) (lf 140754200363192) (lf 14227767363))) (node (node (lf 92918464454789) (lf 7583703057) (lf 8389369941) (lf 3424553)) (node (lf 10268876933) (lf 16912982202) (lf 1612349146718330950) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 128106595147913) (lf 1135039063399416012) (lf 123155503644696)) (node (lf 127005875314855) (lf 121510330785989) (lf 141304224522429) (lf 116561655005256))) (node (node (lf 13691363460) (lf 12685090995) (lf 6510338079) (lf 3408193)) (node (lf 100615582834835) (lf 105015911309471) (lf 57731273269289) (lf 3187075)) (node (lf 270361) (lf 1925315) (lf 1974385) (lf 131952670539816)) (node (lf 10920940892388331913224) (lf 122060220809414) (lf 141304157634800) (lf 16107823216))))) (node (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 53332287348821) (lf 3227907)) (node (lf 1695889) (lf 12685090981) (lf 123710025162911) (lf 3547567)) (node (lf 118209782210711) (lf 175926021586976) (lf 13282196226605860044872) (lf 3473789)) (node (lf 2214797329) (lf 6241787981) (lf 13577312604388730732592) (lf 13087719478))) (node (node (node (lf 78582687194285503361908741) (lf 136354877866086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351106279309082636) (lf 66526963769417) (lf 3211535)) (node (lf 11879587985) (lf 105015642841255) (lf 1153045214564941984) (lf 3391829)) (node (lf 101715094446217) (lf 117111747322053) (lf 15638012073) (lf 13422362631)) (node (lf 15235063971) (lf 53331750395977) (lf 137454121795762) (lf 116560715481146))) (node (node (lf 13745036271621) (lf 1450033) (lf 9224371956933029675162) (lf 3473689)) (node (lf 1220629) (lf 136901614182553) (lf 15906709701) (lf 3473761)) (node (lf 6241345557) (lf 8486466157489704943750) (lf 8389501035) (lf 16912539772)) (node (lf 30239321546787) (lf 8855446076609906966672) (lf 16846119099) (lf 15033983072))) (node (node (lf 110511187435657) (lf 131953275027600) (lf 123709890928845) (lf 3457325)) (node (lf 1237015) (lf 516151) (lf 1071984270166999238) (lf 3457393)) (node (lf 12819095707) (lf 1044949476249747592) (lf 62129856897071) (lf 100066832859176)) (node (lf 8486322024707362447494) (lf 120960574963860) (lf 1139548160517701820) (lf 136352864600136)))) (node (node (node (node (lf 1204359) (lf 136353669906516) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 53332287348809) (lf 3326211)) (node (lf 1695903) (lf 103366442500260) (lf 53332690018337) (lf 3424585)) (node (lf 1253401) (lf 175926021586976) (lf 15638257833) (lf 3441023)) (node (lf 123705863954585) (lf 14832738501) (lf 9445818464107210014928) (lf 116560447045686))) (node (node (node (lf 11074183301) (lf 138555109113976) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 1794139) (lf 3326223)) (node (lf 1204243) (lf 828762948696850582) (lf 1892579) (lf 3473751)) (node (lf 828746454143238280) (lf 13490495621) (lf 9150666052579047833768) (lf 14227767303)) (node (lf 8338730055520019054755) (lf 53331750395921) (lf 2039929) (lf 131953878499386))) (node (node (lf 40133852209157) (lf 3288670225) (lf 6510321755) (lf 3440925)) (node (lf 1677893637) (lf 172627486793754) (lf 129757943185604) (lf 3359079)) (node (lf 1279072873855795212) (lf 99135754527527676485877828) (lf 16175177963) (lf 10201096216)) (node (lf 30239724199971) (lf 14698602707) (lf 141304224768237) (lf 16107724912))) (node (node (lf 7379454313395251101828) (lf 1466531) (lf 1008927827197329612) (lf 3506487)) (node (lf 47830836387863) (lf 34638576148511) (lf 1071983720075411622) (lf 3252619)) (node (lf 14966841503) (lf 1695949) (lf 7449927727) (lf 109962437656616)) (node (lf 26940786663433) (lf 1761367) (lf 25636487230) (lf 14362001487)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 48934106505241) (lf 3449251)) (node (lf 5435957261) (lf 103366442385556) (lf 12986944728738332016672) (lf 3195211)) (node (lf 10330573011789929414664) (lf 1614019) (lf 136904835915977) (lf 10200743943)) (node (lf 123156108132496) (lf 647239) (lf 9445818464106941382832) (lf 131953610063926))) (node (node (lf 188423) (lf 16040468655) (lf 14967087323) (lf 3424531)) (node (lf 10134659219) (lf 12416639129) (lf 15504007331) (lf 3211615)) (node (lf 3959676955) (lf 1630279) (lf 16040960235) (lf 15033171975)) (node (lf 11342749859) (lf 62127843385361) (lf 140754200363192) (lf 13423370312))) (node (node (lf 40134926016521) (lf 3288670225) (lf 6510321741) (lf 3227943)) (node (lf 10268876947) (lf 9224218816401005428890) (lf 129757942939812) (lf 3211625)) (node (lf 2080595991) (lf 114912455614661) (lf 16175177933) (lf 13892780056)) (node (lf 100616656707747) (lf 1744981) (lf 139105067049149) (lf 16913031292))) (node (node (lf 5167521805) (lf 12282388627) (lf 6510338139) (lf 3522875)) (node (lf 84022336846697872777953286) (lf 4228309039) (lf 62129454243881) (lf 3473785)) (node (lf 270367) (lf 1794255) (lf 132507192058031) (lf 117659019165736)) (node (lf 89464347790445215167578120) (lf 1540282755513507862) (lf 141304224751841) (lf 15435874383)))) (node (node (node (node (lf 1409359877) (lf 131956428636256) (lf 1409359877) (lf 1409359877)) (lf 128655344124075) (lf 53332287332377) (lf 3383707)) (node (lf 82209907429036952849055752) (lf 170428463505430) (lf 141302345474257) (lf 3178833)) (node (lf 84122774184073) (lf 1613893) (lf 16175145161) (lf 12214255623)) (node (lf 2886000675) (lf 1695943) (lf 2056371) (lf 13087752250))) (node (node (lf 1237127) (lf 12819226791) (lf 14967070931) (lf 3326231)) (node (lf 10403111059) (lf 136901614297241) (lf 15638225061) (lf 3342687)) (node (lf 119857371898002) (lf 98531217821735768159698950) (lf 15772442795) (lf 16107233392)) (node (lf 1384613) (lf 132506252353737) (lf 16980599019) (lf 14228676692))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 8389369933) (lf 3457321)) (node (lf 117108257235077) (lf 1564735) (lf 1612349146718330918) (lf 3342703)) (node (lf 10805829783) (lf 128106595131529) (lf 1957999) (lf 126454038577176)) (node (lf 127005875298467) (lf 121510330785941) (lf 139104127525053) (lf 117661166649416))) (node (node (lf 9961593105864873607174) (lf 12416606373) (lf 6376087639) (lf 3440961)) (node (lf 118207768879251) (lf 105015844192430) (lf 66528037642313) (lf 3219847)) (node (lf 6509830169) (lf 1925339) (lf 62129856946257) (lf 136350717116456)) (node (lf 97318121824421) (lf 122060220809366) (lf 141304157634784) (lf 16643981391))))) (node (node (node (node (node (lf 1204357) (lf 123159530176596) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 48934106603593) (lf 3252619)) (node (lf 1302663) (lf 12685090965) (lf 1008928926708908190) (lf 3211591)) (node (lf 6715326495144419672198) (lf 21475344432) (lf 16175145191) (lf 3506557)) (node (lf 53328528744465) (lf 7315529805) (lf 141303419363565) (lf 109963377180726))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 1351139265060618276) (lf 53332287234073) (lf 3244303)) (node (lf 14027071633) (lf 7010591510958326464662) (lf 9445746397716005126304) (lf 3424597)) (node (lf 6789122479188201341064) (lf 13758963909) (lf 136905372803273) (lf 13422878792)) (node (lf 11476983971) (lf 62127843418185) (lf 1024121) (lf 117660227125306))) (node (node (lf 22541129293829) (lf 401455) (lf 1810525) (lf 3490073)) (node (lf 1677893651) (lf 1116994424628641944) (lf 15906709669) (lf 3490145)) (node (lf 6241296397) (lf 1646665) (lf 8389533805) (lf 92369177608216)) (node (lf 30239724216359) (lf 14430150867) (lf 1135045110511911098) (lf 15435874371))) (node (node (lf 110512261243017) (lf 131953274978448) (lf 139103322218709) (lf 3359031)) (node (lf 30238247673875) (lf 516143) (lf 1071984270166999206) (lf 3482023)) (node (lf 14966579355) (lf 1044949476249731208) (lf 7584210991) (lf 102265856147496)) (node (lf 8486322024707295297670) (lf 117112082825364) (lf 1153060608667254972) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 138552693194836) (lf 1335431) (lf 1335431)) (lf 3959808043) (lf 66526963769431) (lf 3350935)) (node (lf 1695919) (lf 103366442500244) (lf 12986944728738600517712) (lf 3457353)) (node (lf 48929945346057) (lf 21475229728) (lf 136905372803303) (lf 3473791)) (node (lf 123705863905425) (lf 15906480325) (lf 9445818464107210014896) (lf 117659958689846))) (node (node (lf 13221666949) (lf 7449468967) (lf 6376104027) (lf 3440913)) (node (lf 1543675923) (lf 855785096552431766) (lf 1925347) (lf 3490135)) (node (lf 828750302635278472) (lf 14295867589) (lf 1925227) (lf 14228185172)) (node (lf 1351717) (lf 62127843418129) (lf 206716307046488) (lf 136351925076026))) (node (node (lf 40134925950981) (lf 7583703081) (lf 6241869909) (lf 3473693)) (node (lf 5704458261) (lf 105016045559979) (lf 129757943185572) (lf 3424615)) (node (lf 1279072873453092876) (lf 99135754527523827993837576) (lf 139104396091627) (lf 13087473688)) (node (lf 56628540203047) (lf 14430134419) (lf 141304224768221) (lf 16643981379))) (node (node (lf 1155085) (lf 1466515) (lf 1135030266232520908) (lf 3522871)) (node (lf 47832447000599) (lf 4228341815) (lf 1908841) (lf 3375481)) (node (lf 8191210140627843104918) (lf 1679555) (lf 110620845065368920025317422) (lf 11274936360)) (node (lf 57727649128487) (lf 52232775720983) (lf 25636356158) (lf 14362992726)))) (node (node (node (node (lf 873787397950718084) (lf 136353804124246) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 66526426882073) (lf 3482023)) (node (lf 2214731785) (lf 1499191) (lf 12986944727638820388896) (lf 3244363)) (node (lf 10330573015638421454856) (lf 1630403) (lf 136904835915945) (lf 10201653272)) (node (lf 123156108083344) (lf 778319) (lf 9445818463007429755056) (lf 136351656640566))) (node (node (lf 319495) (lf 11745452199) (lf 14832853203) (lf 3211543)) (node (lf 10403094675) (lf 16711622839) (lf 15772442787) (lf 3277151)) (node (lf 3959644179) (lf 56630687899719) (lf 16846266603) (lf 15033491552)) (node (lf 11342749859) (lf 62128917192721) (lf 17181909176) (lf 1597519))) (node (node (lf 40134926082057) (lf 7583703081) (lf 8389402717) (lf 3309863)) (node (lf 117108257235091) (lf 9224227823600260169882) (lf 1892455) (lf 3211631)) (node (lf 6375596059) (lf 128106595147973) (lf 139104396091597) (lf 116558433779736)) (node (lf 127004935774371) (lf 51132995510293) (lf 141304224653533) (lf 13422420040))) (node (node (lf 106501) (lf 12550824099) (lf 6510338135) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 4228309023) (lf 66527500755017) (lf 3506553)) (node (lf 2214846489) (lf 1925327) (lf 1080995317913600174) (lf 123156577386536)) (node (lf 10920940888539839889416) (lf 1540279456911376406) (lf 141304224686305) (lf 15436734566)))) (node (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (lf 128655344099490) (lf 66526426865737) (lf 3178761)) (node (lf 10805715081) (lf 170427993604118) (lf 141302345474209) (lf 3211601)) (node (lf 101715094462613) (lf 46734412161093) (lf 16175145129) (lf 12214919222)) (node (lf 11208532131) (lf 1827023) (lf 1859795) (lf 109963645616186))) (node (node (lf 1368199) (lf 16040452263) (lf 16846151899) (lf 3375385)) (node (lf 14161207443) (lf 12416524441) (lf 15906660549) (lf 3375457)) (node (lf 119859250970779) (lf 127008023060679) (lf 9224444023324234498218) (lf 16643981319)) (node (lf 11342749829) (lf 132505178546321) (lf 16980599003) (lf 14362001475))) (node (node (lf 110511187370117) (lf 132503030800529) (lf 123709890978005) (lf 3522857)) (node (lf 14295441557) (lf 4228341815) (lf 1612345848116068390) (lf 3375473)) (node (lf 12819112095) (lf 1044949476249747652) (lf 62129856929895) (lf 131951596797976)) (node (lf 127005875364007) (lf 117112149942421) (lf 1153060609606910172) (lf 123158724870216))) (node (node (lf 1187975) (lf 12416606357) (lf 6376054815) (lf 3473729)) (node (lf 100615985504407) (lf 105015844192414) (lf 66528037642281) (lf 3375485)) (node (lf 270353) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 138549740404776)) (node (lf 128104447402121) (lf 118211594469526) (lf 141304157569248) (lf 16644694136))))) (node (node (node (node (node (lf 1335429) (lf 126458065109076) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 66526426882133) (lf 3285391)) (node (lf 1433735) (lf 12416491669) (lf 1004422578034032798) (lf 3227975)) (node (lf 7895918115861830975622) (lf 21475344416) (lf 16712016103) (lf 3359103)) (node (lf 6509830169) (lf 5167947789) (lf 141303419347153) (lf 12214460470))) (node (node (node (lf 11074084997) (lf 136355548954736) (lf 11074084997) (lf 11074084997)) (lf 1351139265060618252) (lf 66526963769369) (lf 3260687)) (node (lf 14027202705) (lf 855785096552530086) (lf 1153045214564843680) (lf 3359063)) (node (lf 720660063086346376) (lf 14295834821) (lf 136905372803241) (lf 1105999)) (node (lf 15235080355) (lf 44535388905489) (lf 991317) (lf 123157785346106))) (node (node (lf 40133315338245) (lf 3288719401) (lf 53332555817045) (lf 3522841)) (node (lf 46730922074131) (lf 1531963) (lf 15637979301) (lf 3514795)) (node (lf 1279039888104259596) (lf 44535120437257) (lf 7584194637) (lf 100065759117336)) (node (lf 56628003282983) (lf 14698586323) (lf 2072701) (lf 15436636262))) (node (node (lf 6198790635083801870468) (lf 1499315) (lf 139103322218701) (lf 3424567)) (node (lf 47830433718291) (lf 516127) (lf 1044962122311188646) (lf 3506545)) (node (lf 12819095703) (lf 876621) (lf 7449960551) (lf 11274838056)) (node (lf 1384489) (lf 990909030104334484) (lf 7449862207) (lf 14227767375)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 3959775267) (lf 53332287348761) (lf 3391749)) (node (lf 927837191354318982) (lf 101167016476820) (lf 12986944728738600517664) (lf 3490121)) (node (lf 10330320810210796666888) (lf 565315) (lf 132506789404873) (lf 3506559)) (node (lf 88521290481808) (lf 15906611405) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (lf 13221798021) (lf 11879702695) (lf 6376087579) (lf 3457297)) (node (lf 1812127763) (lf 855784546461073558) (lf 1859747) (lf 3539287)) (node (lf 828750302635262088) (lf 14295801989) (lf 7449976939) (lf 14362001415)) (node (lf 2751766563) (lf 62128917192777) (lf 141303956185273) (lf 138550948364346))) (node (node (lf 22541666230281) (lf 401425) (lf 53332555767885) (lf 3359007)) (node (lf 46730922074117) (lf 9224227824150620029098) (lf 127558517031076) (lf 3457383)) (node (lf 1279072873855746060) (lf 99135754527527676485877768) (lf 16980484331) (lf 109961363914776)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 141304224768189) (lf 16644595832))) (node (node (lf 139277) (lf 12550856883) (lf 1826911) (lf 3359035)) (node (lf 30238650327059) (lf 4228341807) (lf 66528037642343) (lf 3424633)) (node (lf 1318945) (lf 1794253) (lf 132507192090855) (lf 13892911144)) (node (lf 10920688686960707141640) (lf 52232641372183) (lf 210014103650366) (lf 15033172047)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 53332287332425) (lf 3514795)) (node (lf 3288473609) (lf 34638307581975) (lf 141302345490653) (lf 3260747)) (node (lf 10330573015638421438472) (lf 1728707) (lf 128108608430249) (lf 11274616839)) (node (lf 1335331) (lf 909391) (lf 2056419) (lf 138550679928886))) (node (node (lf 581639) (lf 12819226795) (lf 16846135515) (lf 3227927)) (node (lf 12013707411) (lf 101717107875993) (lf 15906709731) (lf 3293535)) (node (lf 6107389979) (lf 98530627489893313900199942) (lf 15906726059) (lf 15435874311)) (node (lf 1351843) (lf 101553901283135817486237712) (lf 16712007864) (lf 1695939))) (node (node (lf 79791760605864921497911300) (lf 62125695639569) (lf 6241820749) (lf 3375401)) (node (lf 14295408787) (lf 16980091067) (lf 61029942616103) (lf 3244399)) (node (lf 6375596055) (lf 110514274869385) (lf 16980484301) (lf 117657945423896)) (node (lf 100617059377319) (lf 12544200349672429617172) (lf 141304224653501) (lf 13893173320))) (node (node (lf 630797) (lf 12550824083) (lf 53332690001951) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 105015911309487) (lf 66527500754985) (lf 3539321)) (node (lf 6509830175) (lf 1794243) (lf 1076488969238724782) (lf 126455112319016)) (node (lf 10920940892388331929608) (lf 12617996333166656798742) (lf 141303956250849) (lf 16107044943)))) (node (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 2885984269) (lf 48933972287513) (lf 3326217)) (node (lf 11879456905) (lf 1396149973036613654) (lf 1153045214564942032) (lf 3342673)) (node (lf 88520954929289) (lf 46734143692805) (lf 16712016073) (lf 12483354682)) (node (lf 11476967587) (lf 1958095) (lf 1859763) (lf 12482895930))) (node (node (lf 1630343) (lf 16040583343) (lf 14967070875) (lf 3408153)) (node (lf 14161240211) (lf 16711622825) (lf 15906660517) (lf 3408225)) (node (lf 2214813717) (lf 7896134315035445444742) (lf 1941613) (lf 16644104312)) (node (lf 1351813) (lf 8265082710607389065360) (lf 16980598971) (lf 14362894422))) (node (node (lf 110512261111941) (lf 97318457376912) (lf 139103322218715) (lf 3309867)) (node (lf 14295408773) (lf 516155) (lf 13208364209916567142438) (lf 3408241)) (node (lf 14966595743) (lf 936859236700815496) (lf 7584211051) (lf 136349643374616)) (node (lf 6715398561535624495238) (lf 121510330671253) (lf 1153060609606910140) (lf 126457259802696))) (node (node (lf 1302673) (lf 12685041829) (lf 105784551419033653416149022) (lf 3506497)) (node (lf 118209782161559) (lf 105015844126878) (lf 62129453998121) (lf 3391869)) (node (lf 6509830161) (lf 1679437) (lf 13577312605488510992432) (lf 102266795671606)) (node (lf 6789194545579406164104) (lf 122060220711062) (lf 141303889133792) (lf 16912449615))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b72433c5a104da09ac00a832f01be0f9225ec26d01ae0a3213cc2790e4a1ecc25e87e30b4e1f6443388c110e622942cf85d70515230625e87e30b4e1f6439287b31136035c46348a590e6134c2cf84af065e0a3c06b801490cf23043a784bd0fc609e443384ed114a1f842fa87dd030e109c42b85ac914b23043a7817904f2219c452850b11b922e645c8706914b12f43f185a70fb215e42ff846509da23043a7827910ce1dac295825509560c2c33b867b0c36184c37785ad082a1f6c1e2884f07c21e142638267114a173c14544bd84f2219c460874f0be217cc25e87e10fba061c46a486790ce235a25ec8c10e9e17cc3ee81870be21f8413c87250f66221c3c284bd0ed606ec439859f11bd12f617184bc91bf09e446b88c10e9e17cc3ee81870be21f8439287b310e612ac46ec7df11b70944469c56111a5236643e85ea91af1c943d982db05be1e742df82d7051a0a2c16880b51135222e23a888a91ab141c29087df0ed6158412a88d38bd6230e185887d90fa1c1a44bc4750d031a0444b85ec9183230413c87250f66219c46980d31136230c14548d390ce0a34461c2d705be1e72433c26704d2219c3c248c1918623043ee48c78b4e1f6413c87250f66226c13683c9051a23162ec83e2918709e439287b30be61f8c2d387d901ba11941f185a107922312460c2790e4a1ecc46188c10fc6169c3ec80dd078a231a460c2790be21f842db85070fbe15842f587070c3619dc460466d8c3219b2468c2510611232629084cc91871f6c46184750bda1c1c30d86bd04f21c943d988c90fb2233e20188cd88a2232e0c0848e91930374463c3e30bb20a34149826d1135230e13c87250f66168446187e30b4e1f641e480dd118b226c14748c388ea17b4383861b0cee17c43f088c184a222fe0c08308917b1c2438348bb805e0a4a45cc61b116f19dc18348b385160a3406b88448d9b1b34378870a9163099c15448798b7e168a427c7070cca0b8c14d85ed01c603b423783fb0fb512e625c830c897f0c1425cc8550b5909f637886ee84f31ecc3eb88790fc6169c3ec84bf04fa12e43c2872511620af43b582790bc6213c45984ad04f6226c1e485a284f31c943d982d704f20a0c3ce824905ba0c1433b861b0cca19bc14c82c90382072410587df095613442d181ab065e0f2400a48b190f21f8c13e84b90f0a1d3c45887e10bea1f741628427030e0b8c28e81bb099a12ac3ef8307116b19dc33d861b0c26199438386ef053217ac26b85ac9167213c25684d1065e0f6445785a291631d3c43c84b90f0a0b14171825102f20c0c33b861b0cca1c1c14c85eb0382156c2b087df115b12ac28584e490f312e43c285f10be616bc16082bf10f21f8213ec4b90f0a15443f0827d0fb2169c3f185f30b5e0b0415f88798fba1d3c3b582e3030e12f6128830b10fa224a13ec7d70f66155c2a7837d0bae175439283c704fa12f406b83e709920a4225ec7b30e4a17543eb85570a9e0df41e3827d0b9612f42a887e10bae12e444d829101ba21e4456427d84fa09b413583e7065e005243cc8790f0922be136826b002922ae0b080bb020921e63f08251078e22ac07185ff09020fea25ec3c70b5e0f841f184c9097a0cbc13e8878915b1d3c3c287db01da0944455c2e30536225433248a98c361a9c1f944b98fae1ecc15a87e30b4e1f6425f84b8914f15842bf488388ea123a25fc5970b3216ec2de85cb0b9a0df419684d1050e0f9a25cc88309da0ad43f185a70fb20ac43b582b30e9e099c3eb87b3097e22942ce84ad0972213c1f382850bc522962d387d90b460f143ed8415114716b4450c6ef0c2619ec44fc249113b05e4186489b836e06fc00a4883856a1f8c2d387d904ce1f5c3d98883097e226c42784ad09960f642d1489b856a1f8c2d387d90bc60a1414184cd113316741f148818c261bbc2d644bf8b4e1f6413387250f66153c44085d7095e12fc14880d701be005244bc6190e21220e2cb85bb0b7a220a44ac61b0cee0c12449c6650e0e0a642f581c10392156c3ef889189561392447c3c507f521ce26784cd0bae0a2c149826d04d621ca446c2bf0b6d222e17180ed0bda0a6c444c70b0ccf1bc433348838b96220c1be4887856a16da442c70b0de21aa2441c32d099522063eb87b30b4a1f942ab826706fa21fe1e385a290fb1c2433b487b882a1f6a43cc5a3099e0f1c1984877878a0fe243ac0d507920f8a439c02d002921c60c6808e8c3b01ec02b86210df21872315c6890c1b01ec306862a90df1154247486d830e0c1a431c52710c521ae38086788dff1c0437f4869857616d2433c2dd0f39219615a85b290c70afc2d946cb8e121b2a430c24910bf0724181885d8532216e33b88598e12199242bc30710ab1bbc429c6f10cf51816000807b0c021bec31146038002181430148518c321a02427c46108d20df2426c0e305351a8e38086a29097117c233837c9093030c148469580020da430186eb0d29211e23285dc908b06cc0dc80149087067c10c837986f20052420c1c909b507360e6856309b511de078847707e5114e1d48453092920fe41f840d08461f6a41fc80f08221f7241ec40d084e1d5a41dc803081a201241cc40d08461f6c4018837864e0f8241ac78d081a1e3a419c7ad104e20c616e882f84a20c12416c28b051a034c06c81b30029) (q (ReplayFast.packedGroup 6 0x2746471849490c717c443149cf83f20c2c429c8530cb127362cd85b30b9e0a324e5c8530d1527261d78494938f11141eb49c582020aaa4e1c25500aa07e408b89c18cb61b9432149bf8b3226f607f83fc9377106c4dcc187022126de07f82a8936305ec4d849b58a3e16c24d9c41f1363015408b49af8a1613324d6c1d3054d26ae19684d08d2f06c40fc460786d2181c34b42e9838a0ba414c46458b5a044437a86c70c89212e2cb84ad109617724d4c32b099d269e15582a701c60b6c4d2c11113470c0c4d0c8530c81267e2c0834b0ab60ccc27549718956142c4b8499d92fa06f410284cd099e0e34014833090e3062c438499b884616b24ccc4ff075e0d3a4cbc0ff0555265621485ac932712ac19e850909cd2646289895c931f072414c498d859a0b6216ac5a305aa0f1c0b0813a915f072427c81f483f707ec2ef838b115d26062308980931711941f446a78e121a9a4c4c0b5087204ea4c3c521130b06f41024983865a0f824c0c3c707cd25fe25583270a12133a4bec1bd065e133a4bdc54d0b1525e62b784b109c525de24083cb07f125d6171830492e70f1c1f04971836a13324b7c8590df925b612d808e92d7152c4b4c4ad0995259e06d83e492cb0c8c1f049638df618024b0c3430a2e0cfa4afc5330aea08fc11c82ce83f717942f0854d0aaa07ea4aec33d105a167427341958ac213cc4204191832201fc0ca495b87320e7c2c7495982ca10fc2424957869a02641a54955901217d440246a58de21a924a9c2ed05351c1e19384ca8c37165c2f14589895e133204bc69306d102560dd828e803b11d42f6401b8c361c1c2f64019803a025c04a801b003216240a349218a4a16c2457c5bb03f716f41be4047917a1bf2022c207033a0822021c1b50409007600b804501c607ec023876b00861d1400e89210262254c3b888af127f16943be48af8ed21c6445780dd1246005449f8327036e13441f485db0521254e02281fb008e1dac00e85a71243147c3bd489b8956132a308c32707d1007600b8019003a011404a809701c604c40fd80430e8a1c643b488af11361dc406e89230c21226e02281fb00861d142d389208cc3169c3b846118e321da418686790c221984114853f127e226c26646498e0219224a1c32706c1248648e85b70ef507ee023804303f61d3c291804303f6011c3a78097012a007400c8921061a19e43088661045214fc0dd8938925715442664921808607ec446875f0b4e1d52422c38d07161772326c1d904091626435830c83f7011c020864d03f604c40718047002e162442248b38c2a1bca2c4c52303f6038c0208589057a247c2d3872c8b1307ec09880e3008e005c2c488458f6622bc49082bd01ba22cc422828e9243169c3ec482d867a0ff22c4c2bd0b11198e06a83c907c9162609880e30122010400b89510376250c457828f01a604b448d822f04c606ec457893f002a20b426784cd034a0c942c485510a960d8c16c839b011e0df40ae85c305a907ee0238921008e01040fd864d807a246c39241fb808e255402089530c9a07ec48d464d802e010400c801b01220254071813112a60af404b801d040a08bc13185b70f9e24ac49f84cd0a7e1544114882b0cc6116430a864d029d255646a87e292a70af44a8c1bb0411211642282891245253e19384ce929b074c13882aa92970054189831506c10a960e9827105492526118894782ba023a416c2bd105925160d9828a92870c4c18c84ce928309ac145493f8b3a167c257801501a6030249ec4950c27184c36049258b3a12bc49283e4927721541854939864e134a49bc7010cc124d606b8922926709b4069828c92630354095492f8b36178a496c59f099921ae43586489257247c40545b98be216e23ddc7bb00292486291892092531cb43f4808e924f0eec254492581aa0052491c3c901811e6e3cd871f0029248629087e2923f0374095491d85820af43bd491b8a460af40dd8204923323641824917857e245629085b892270b7c469491185ba2182487c8bd0d79185e33586170d5a243623a83f291cb12bc26748d591ca0b043a78179056a1e1413c85b10a321f8417188d4921719dc484c179060d241e076817905c623c2482c2ed0bd9199633287090c79240e16f890188ea23fe2f688fd8e22158e428886c8abb158c2ae88fb80f60da431186fb0d2511b61bd846c91f30ad42da48f7854e0aac0b3810691eb03b447848f38a0e16c2477c8ef060523c618388ef90b60a6a476c2e3060523ae28c85b091d311941f148e78a0e16ca472c2790b69219e0e4885d8492213e171885d060909e613c87e50b521f6443387b30e4a226c06b83c911c2213a471c67f0d8b1b1c36248e1898e0f92427c2790fca16943f18895109e1d3a44ac2c10b6d213e13c87e50b521f643d9872510ce226c1e481bb0ed616943f185b7056a1e14124884f05c6225246fc3c507f9224e29984e290cf09e43f285a50fc6219c15a8785057e1dac160874f0b5e0b8c449861b0cee0c141838255030e1f842fb87dc90cf09e43f285a50fc6219c2db48dd82f20b8c183486784f21f943d985a90fb21c942d287e310ce0a3c06e874f0a4214643b587e104aa05e4186867d0c2a1b8c2a282790fca16943f185190fc2141c3ef88d789da229a463c67d1183185437188a6914b15fc2f48873917a) (ReplayFast.packedGroup 6 0x1e741248055061a268408b4a4f860e19dc33d88590c82044408b804900aa013c3d887d5149b21ec4f38a4b83860a62524c7490e9e092416e83050cee19fc42c86c5131e1d6c4b0875908a2291c0c08495075e1d72523c5f10a1a16c249ec7a3101a202c49e878a948b01bc1d88620927b1dc43aa893d142f0b744848179049219dc43089eb10b2201c4018a170fb2290e4a982991453038c0e08990942f109440289618be623ca49ec7710eaa24f416e890902f2092433b867b0cfe21844f588590c821964403880310f60f344b087d9105a27ee071895292c301543e981c3035e07ba49ec7550de2065c16e890902f2092433b867b0cfe21844f588590c82201c40184b310f61f4c3ec8513067a28b427347d38fce1ee402a8117022a1f4c06589e690f7071414c47d380de18841d083b3076220144aa84a8840716641f141238406048c10047cf8f821fbc39986048f971fc421387528f6b1ed43f847c78fae108c3f847c38d8e105435847bf8dc6109c36347bb907a203c20a87588f6f170c22147b5881a1fb23d9c7b310f61d3a3d9c41108521d5a3c1c7830eb210a43ee4783884e108c3a74769895a168a3a6c38f071a0f9a384c5c30e120b4202cc05901511c8621c85c30e4209d4169472d8b320f92393c5a107cd1c862e183770e1209dc169470982720dda380c0110de11bee18983e68df3108c49e40158e760052371c7350dc51b3e3a186ce8d8f1c5436346b98e7e1ae235bc71d0d6d1bc639687ba8d631cc435846ad8e721ab2347c7190d1d1a36392868c8dd716f44fd46e5873625821bec72906f919d63938674862b00fc18a434387360d0a19fc39b067d0d061cd83408d171ca4345433b87260cea19cc39306710cde1c9833686770c4419d433986220ce219bc311066d0df6390837c8027004c1be400980120df2008c01106f900563e580148dc71f0c00a46cf8fa60052363c74d00291ae63e780148d6f1e0c00a46b18f7e0052356c7c700291a3e3b480148d1b1ecc00a468b8f6e005233ac7b500290dde1bb8014862b0c5400a4317862e00521b6c36d00290c4e189801486330c6400a460b8cea182a31dc6750c75187e33a861e80f71ae403d40018d720002343c6b90d6d194e37586528c6f1bac31b46838dd61a1a04bc6fb012d180637d86008c1f1be4307465d8d061972058c6f1016119c6378868a80471c04011464f8e0219c2310c6c70c4118ce36386ac8c631b1c34746258dca1892317c6e50dc518b637286ce8c531b9434644318e1210c20acc70902b110c6358843082b3193c0ac40b18c6602c204dc62d01351896317809a8c4318c404d407b8c5201ea307c62100f51826312807a8047183c01140018c120002305c60b0001164e50b859293cf00cc4f349c389fe270a4cec00913390da61cb836893ab105c4ea493d89f624f20fdc31303f5257e1cf895e924b0c64492461d8062187241cc4191071212e18c884a93f70f1c4fd4961862a258248dc0651235074601a81d081e700cc07941cf806a073a1dbc391076d15b61cb856c88ff0e5423f40578062015a19dc03706750ce601b8338866f00dc19b40f7806603da07ac03301e9282e1cf8a0a86630c4c198406b807201aa033c03900cd01a601c806887830e641e043bf87320efa1e1c3990785041e01d8106821300ec0844105807604120f1c03d03c5078601e81e083bf00f40ef41e5807a079241dca29107512161ce848487a30c5c1e84575873e15d2243c39d090d0d0e18a8342867f0c5419f4577873e15da1a0c3150681048601c812092b30e744ac48ab807622aa520c7a909ea1e7251fc33d09c528f607683f28c4f189c03d496381ea00044b186348c03180400049498a0a138a339c6830ce519be384866e8dab028c4a44693895e06aa17ec1010551006e237801a85f70bf404482fa86d30da42b686930df61b5251dc8bd0dd928e608182a8946f03fc1ff4a118f42284251ac47d08f623ea519c4ab09d528c62ad84ea945f0e741cc84a6945b070414c46d9867a0ffa313c6d90c4d28ae20c84210eb128a620c8407101d28763d384750f49164e50e8592944f01040954a2581f60fea2c9c5930b2a0e3c299837c944713bc27d87de944310d421983f8943f038c1f94a1b9436140427a8776943b0c4c18a835c94371dac27b87de94331c642808724942f0e7c1cc8592942b12ac27149858a36132a02fc05f1309284e07183fa94231c7c0474a0f81c6283623783fa941712ac256857688e311c41f846ef8dde1bc437046a9891e184e30986a894130ff41ff83cb0909048604e80250242019a503c2bf0525281633281148b73149c2dc46998d320da2501c5b70b6a14942fe48b1856a22c2500c11513ff268418649fd878a0f8a4fdc461088527e61d8834e928f0aac154823b128d27de1f285a1052127d62ce84ea93e7092425c49f1851e16841f2493d875e16b449e86ee93df1b0424a49ed8a5201941b049eb85ba0c0c4f4c85b1361279e07480e50c0927960e081f691ef074c47b49b181da0a6a323c4251361190637886408c33186432349e384a212e2311c62300f52786213825113b5277e19a84d89167144c2d8465b9166196a4eec41913b5185630a865a934f07644d349db830212e24ecc85303f11966378865893af141426649d5819a26c24e9c2db0551))) (q (ReplayFast.packedGroup 6 0x44a558c2a70556059c557c0b3020d2ab612a8aab82f20334186867b0c8226d44d9878494d31e24009800900221ada3e9c255030e29a418543d5839629ec2f985f107aa1eac3e98792955321443e747d385be1f4c3f08a9b856a29f23e9c81b0dd3061c183867b0c8227521eac1cb14f60f543bf85f30f4e061c15a825515361ea427985610dce29f43ce46e7875e160437486e10dce18643e94a9b8f4e061c15a825514f21e74534830c87ab072c1ea4103820612141fc43d594f62a6c1ea4aa784760782552c4ab0a0e1332551c5070b6d2a8616f8a9f88ea2a7634087ce95372a5c15a8a9d14fa2a6a54ec2df0be61f3c33b8a69117a29dc40c4a9b8fbe2a662b082df0bd621f43e74a698cfe1b1433d86710c8229a254bc507110d2a5615a826705152a4616f87ce87ab09542f9878f030e0b7c18586770cf619fc45e86410ce21b1453b83d50f221e145488a93803a1e32548c5130be22a32547c4e309ce08f42ba4a8d867a12ac4c984e3047a15d40ef8533033a1332545c5e9151322141f84a8783020c32542c53f0ab615fa541c2df15030c1443e8a7694f71d1c53d88f894ff0ec41d18a7094f71d1c3a482df0be217cc53d875d04aa1d6415a856109e629dc386862f0b020ebc3a78a7d8a3e16da53dc5f10eba09542f98759056a1d6c53c874f075e105c228818113a327441844a798a2616da53bc5610bd529d63048683067129ce33886e0948700245214a4b8956292a530c00914c129c6239847911f529be0278185022d29b602a84ff03f1292e27684ff09c60cf43f149f593ea1002524c24b00de08a2327c55f0d2918760e28565053222242f541cb83961eb416e875f10161f3c33b867b10b222f432089b1131e20544118179019a18745278111067a038c52b83fe8397072c40687610f5e05e4066861d0c9d285e13586ce93330ea447d496187fe0fec01f83cb079a004c18b47d38ce21b141ea41cb83961e8c3a48179019a2584327ca4b149d072e0e5801705ba285c2f985f10fa61d543a587130ea21d643ae87cf12c2060433b867f0c9e216433786c5026a04dc14c82c908a6070c10886948fa70b742f987cf0cee21644c789b10cde0b244a98299041e038c0e089990fa6200c4c88806942f0b7450b87550f9e2584524867710b2263c459875a942f0b743e78677117a19bc16485ed041e11bc25185b10a3e1f4e0bc82dd0f9e19dc42c887b0cf6190433f8a6d0fa6106c52847d384921f6450b87d294db201430e8a5094d717c428685b294d3061c1ea4a67867a138c2ce83f8945326c414c829b14521e921eac41b00aa13fc1d789b306a20f5424a4a658a7e160a327c249060a0b2c3278678927b21644c74849835a21223e7c2490609072e14a893d03961c7c38a82dd0c3a1f3c52849ef82f6114420d89ef13a929361768a4d12a5298e00980110d8d290e00980110f352666066817905ba242433d8641136619dc42c89b1131e19fc36286790d4617cc13c89990836203c52188189333033408b81110092013c4cc8451092a0f5c1c8830f149926663e087ef14991c0602a842513310c7e00987008047034403a831f009a06c40114a5d838a297235ac6b508fd298600980110d71297e106860494bb070c4f3466b8cd618cc1fa49ef875e19044f74a53838606bc0fa49fb872618ac19d41cb927a072c3ca87970ec61d1c3bf89fb083e106c3c28a5f0f1d27ee1248179061a19fc362867b0c8219e43248677117a03340888117009201543c289fb14ba0b7c5294a5d8be61e3c228888294a717b4237847509461e3a4fdc0e30e361e043c689b50be61e3c228848f029211bc23c80af07f603dc1e683170c6a065c30041cb839625843a2877d0ef6107c20d8a610ed5258612489fb0ec21d243af82dd060a19dc42c898f0eb625843ac841708061d3c521875693f7107c20d861d0f5a1ebc3ce8a5f0f4d18761248179061a19dc45e88590836102420f82dd12221874529881510460cf452b89fb07fd295e23785ec94a71024529881714862092529c4090836254c071851f0b6217cc4078819145a257230ec7e30fca1f744b087de8397294c1a28a5d0eca1db43b387450efa1dec16e8909019a05e433b86790cf6216433786490c82044408b80e914ca298c52b861d03960a62531c07514c529960378a63829e1144530c77514bf17cc4da4a5d94ba1d843a4874b0e261d443af824905ba0c1433b867f10b219bc45e86c5131e21ec3ad8961148e1d643ae84510302114c24a848f059211e423985eb076a14c447d4a5d82f20334124830d0cee19ec3378641022e0444024804f01c603b452587cd0ff61eb440a82dd1222295c4118197105a0f3435c4a4b85c605e40668249061a19ec3208117009e012408886770cde216452e87d10ffe1ebc5258a5694bb03340bc8249061a19ec3208111022e013c024867710b21f3c525879f0f3221ec4f347cf82f20334124830d0cf6190408b804f0092044433f86c50cf21a8c33b8859122221ec52580e901ca29743e785f30b62144c3f987c513cd29760668451092a0f5c1c8830f13cd296e26784cd071a0cc2529ca530eca1db43b3876b0e8a0b7448480cd02f219dc33d866f0c82044408b804b00a2295c52cc20f0591295e4f38a55841a0b22529ca510ec229243af4a51819a05e4527ca4f05ba) (q (ReplayFast.packedGroup 6 0x18ae26d84d9038e18ac19b436587760d92065c0490196045a593c26705660aaa592c0ff11bd2c8e10b81aa964309c41398312963f0c9c2678b1d8b3a0f9258dc02d0f3515f62f488730af92c6623a85e8962f099c15a8115022e038c06182ab162207040d681ee962b08f40ef49278bee249a564c0cd159119ae335829c962704041e6882c96230ad4133828e82e304cc0b881488abb160c2bf83b50752157235dc01d111226c231dc3cf04da168a218c1370861186e07a847f0c761aea175c7e11026264c41040e981d20baa17ac09705ea186c47d4b0f8966076c27245698ad217aa586c4290fb12c2e2af85ea891b0e441ca848c961309b435b4b07895614242664093914219840494b058b9616f42ab86e8960705e44f1469780921a5a580c1af038607c257fc29914ba0a6a0c1c1830c112aee55d811495fb12bc18c4afb895e134257cc51b0661228604988a115eb169c406419983f206640fb41d183a207da568c093114220343d7876108422bca55dcabb03ed0bae175829a94af2004009800900221b3a450c09315a21e8c3aa8af51142140427b84fd0fb2201c4048ac30aa212ac2dd85bd13aa0c7a450c75514ae202445085ad132a109c3ec89271009295e16f8a9113c219dc40288bd14ae128a57ac7a315ea13b428084f709fa1f64403895509560b7c0c383070cee22f455985eb10062bde2ad8a3e95eb1e8c57a8955084e16b416f818710ad2bd612682df15062a440bc88070cee24ec45e8429082a17ac25587d91006156c2848a3e95e72b942d6431f8fd20c7a531c5bd0b761d4c0048a628497092c0fc4af18aa2155c577c7f900260024008801495db070426d4623830e12e217ac2f505e6188a531c7530b7616f45314aeb82fe1252574c1ad03e12b9e0c0830695cb1bdc4288a90888f111c2474ae3806600c408a4ae185220a4c13382c495bf0e441cb858087030e0c1c083d6927713f412a893b0b592b7618b83190b452b6e1c8839509252b66300865095af0b6c53b4a8d8a122a3256ac7ef0bea1fda569c04f0306045a568c5a701252b364288abe830b06145664431888e11cc218443b82ae10ea567c397072a17a2566c04f04ae0ed43104a3188f210ea468c2ef0c3715942f540bd8c361342049c0bd0eca1dc43be877b11a21d8c16e8a310e8a1d9c38b876d121219dc45e85ed08de128c2d88775012614643bc46e98ede1ba2518c7450ece1c5c3b685f30be21dd4049877888a7156c272422d838228c2049c18708360b740668451121219dc33c867f10b219bc45e86490d8a0a6416485ed0bd6053c2298495045a14c40498a7091a30ad44688779158f17c456548d18eca0ad43a28ac70b6605e44684ac7856a1d942f98775030e16dc468c2df0a0e1ddc0e5871110a22342374c0090026004434741cb85be29da05ec1cb017a1e5c40687610f5e20ac5638829056a1ba4565c5190b651ba615a8acb0fca17dc40f82df0dd12b2e29285b6917322e45594ac982f226ca563c7970f5e203412682b50ec20b7c1828a830cf62094320865914f21f9402a841f09fe044a1eac65303a102f60e583d5017917462b085e888770bc42f640bd8ffa1d7c40580bd0876209c560824902f20334186867b0c8226cc3f18ac30b2e16ec2de85d114c226161928984958715442ee4ac18ffa17942f0854d0aaa16f4530443b817a1eb43fe875f101610ec2cb85bb0b7a298456085d104aa0b7c5418179019a2424411867b0c8226cc4ea87e295831d7c3d680bd087616ec3fe85bd14c2155c2f2443b8f2a099c12a81790bba1ff42ab854f14c22b0412a830d0cee22f425585a3079610ec40a8ab3094620724eac3250a12132a452c4f30ac2229205ec7ad0ebe202c05e88270bea207454886770cf219ec33f88bd0c9219043628ab30836061c066845113aa26ec5378149029e1254099813500ee0edc07b863b0d3d02f605e8794957b21cc2bf40bd84aa1d7c3d6880b152219ec32080bd02f203344d98abd0fc5172e2dd854f0bc502f6405875f017a06b412a85cb0bae2b0c26645cb90161d7c05e81ad04aa2b0413382910956133c266802d0b96168c05c80e0958b082c11340bd84aa2a4433d865914da1f8c05e8abd8a122b0205ec255152219ec32c8a6d0fc6190433c86a30cee19bc1338abd0b9e175c0bc8a99104612ac06682670ffa1fec39e87cd099a132c2d18283037e06dc18d83250d720f3405e83cf102a0aa4530840905b614b4088811707ae0b24075804f089a115c10688fa957b0954548867b0cb229b43f187fd157a178c2cb85bb0b7a132c1928a60957b0954548867b0c8219e449b87fd0a7e172c2ab854f04520894530820d04222af42d18ac389562b065418822957b10ac3fd873d0f9a0f2c40a840902f20334524807702221a64075860c87ab072c1ea8abd0f150c7e004831e957f0b7c4844abd8f461d5447c82b50be617c44028809030e0b7c12a830b0cee19ec45e86410cb229dc4038a790fb2015427f842502252aee0e080e3055d040e08183fc957319dc45e85ee956f13b428f85070f3a1ea4373c5610dcd29ee17282e70c110f560e583d514f52aae33b88bd156529ee53d88f904922aaa556c3d503962ab244ec25511392ab653d88f915592ad616f85ec95670b7c00e411384ce07e40fb81ad03820a3c15580c301c6) (ReplayFast.packedGroup 6 0x1dfc2d885f10bee1ebc3d385a9030e1e8c5aa8a4e948329043ce8b4d0f5a2b5c5a54b55969a1eb409e85b7050e12bc4a74b4d8b4e2d2e3d18b43895e06dc4a74893839a1d94171889295af16a420d87af16961e9a520c1cd0eca10a420f842508261eb43d187a70f4a16c41e285f30bee1eac12a81b704d6221c25785a30efe133429a82e312ea171433b848110b21e6642683fa839b04f458d87ad0b4a169c3d787a30376037406b80df0e921e6c25789cd0f5605e40e684cf064e09443ce8a411699073658d87ad037616943d7813d0b4e1e8c06b80df0f3612bc4e687ab01ba1d240bc819701861e643cf84ed0a46142c3ce87a9085219142d680e30dda1bdc36588bd0c32045c028804b039a1dfc1588ad7054907360e689e693571e842de85bb04f626ac5214b1b8a4222324ecc7a108c22d0a4e1c56104a20b8c48c47d3827a167c05b826b1636133a09ec13d0f4616a42d387af0f5a1f4c3b2892d857e06ec2908917140e0a3c2eb892c8fa704f43d185a70f5a2d5444a8b55027a1e8c2d487af0b4e1eb44e187a70f421d240c387d30f5617c4432877f16ba07ec5af88e713b107ee2a885df03f6165c2654b5f827a1e8c2d487af0b4e1eb44e18b550fa61eac5ae85f110ca1dfc2a887a70e92061c1418aa513b12d762f8886505c61dfa514c38b09a51f4e3a48b55027a1e8c2d487af0b4e1eb44e18b5d0efe0b8c5af87a9027a1e8c2d387ad04aa270c3d381870fa60c2c3ce867710b228a25afc9c30f4e061c596c4f304aa15845964b5d83ce099c15a8865051a17645adc19111412d6631986d08dcf13cc12a81870dcd2d5609e87a30b4e1eb44e187a70a321eac5aa874904aa061c55b4b55827a1e8c2d387ad0a0e079c5aa877f162206fc0db879b01f22c9c5abcaa711612d5609e87a30b4e1eb428387a90a321eac5a9c2e31653263c4448a76938704f43d185a70f5a16a43d785f3138628f43a449c3827a1e8c2d387ad0b521ebc2f989170eca1e643cf80cd02f22d3c27685070a32147c3d487ab0f3a107c56489c3035a06c40d78b1116521dfa5a7c5a90f5e169c3d68b4b8be616c25a2c85905c626c259fc17913ff09244ff8ac8947b0b042da4a1d8f4228742de85bb04f6290c23385e4943b17842ef845f04f527c623285f30bc1276643087a892df099c15a828d0bb216d2449c255061619dc42c88bd112629dc3d448938a2628a4443877e8d8718a4361471f84aa29b213fc3c708c20f8a13dc7a10a9e155c521413d84fe04f44ec829104f6262c16c427b84f61eb438f827f027a23b41608749057e1d944ec829116221dfc3d08327065a1e744b7859d078a0f1c3d2833f148603b420989f10f52141c4498aa493e30724335c3350cd525be47482d8853b214c0fb413d84f61eb413f8b110efe1c7c3d388ed057e0b043b28749030e276414e8327065e1e74212805512de1e6c1e483e313e20f2407180ed12461e9421c83fb02ca04f24b7c27b0f5a1c7c13f87a711da0b043a482bf0eca0a74193879d00aa109419689d90522061c588877f0f4212bc4b783e313e2038c07687a507fa0fec2d183410866174c4798aa50026152c2fe49f1822a18f442c8b3092df0f143d280ed022a18f43538a1c853b09fc4ec829104f61eb438f88ed05821d2415f876516221dfc1f483e5163a11141e28435099e13443d28b4b0a0e14fc07687af0f5207242e4896f053927662d0826d04d60f94197879a91db0a3c4f8826d04d62cfa457c4ab09cd09fe13d87ad037606fc0db87650f360f2413f8a3d056a0b043bf8749049222bc3d38187061a19dc33d867f0d4e190436287a707ca0f8c19384450f3a109402a8115091e283c50e48af835a0f94193879d02f222bc32c867b11d922be02a8a6d115e1eac3d485638bee23ca25dc9d9061909fe16c827b0f5a12ec0df81b70f360f2413687a104fe11842348a430b761da213fc7a1168909ee2d287af0f4209ec2b18981169e09fc0df81b70f360f241f385d308d21da45214b4f93020fa45a5c7a10bb611a426884ad1485158e193832d0f3a2d2c3b281bb148206ec3d08b4f04a21eac4e685970b3e12b41478a43057a0ac423087490efe2b0c21485f50b5a1e9c37b82e30ac52d3e5a78b470f4d2d3e0dd846516a62d3a520c79d09f629043d584ab13992d4e15e828f16a316841f14b4b864e1e74124850116962d3e3a48179169b10a425c4b4b864e1e742808b470f4e1194197871f07c6080c2d083c507921e9456e8411036e0a3c15985ad0efe2d2637b885112e92d1e21189da84f71e8451e8b47037e06dc13d879b07920f941f1832d0982118452185bb0b452d1e3d0871f05222d04136826b0a9e155c3cd8a43065e26025a2c5cb09920f9c2de832d14852d0e2348a42947b0a3414984bd034206fc3cd4a1d8f4a287451e44c987ce13242f149cd8a3a24aa25dc1b7037e1e6c1e4828304fe0b644e685a3097613042d985d907cd273614189cd0ba6131c1f34b418522167c136826b09a22cfe1978312967b05dc1834b3b8a52223259cc62f0cf92cde3208116966b08d40d2821892db09744b64b338bee16c4286852506812cc6171829a965b07241718b2c965f099c45882ab05b60704596c30b09b618b433e4b2b9592190433d889c965309540e4863d0c8621643658615039a07dc02789e70539)))) (q (q (ReplayFast.packedGroup 6 0x2ee63658aed054d2ede2d083f8976b13c42b081cc91ef003c47b4bb38d4e0fc25d8c31b099d2ebe0b182fe95d70ec45754bad8762124a5d5c47507e1059e1558167054d2ea61e48ba70b420a3a5d3c1b303720c5a5d2c6ff088a1722131c03b007a0aaa100c201013e098a47bc27111ed26b613889ac820f16741f340bb8176041a2b5c2e50ad617aa0dec1bd041125161358944974716fc13482d705a124ae0dd892a9743207c2f8881a973f20342f88808973b0f8c1f080d706252e6e11b8218808b01140f24b9988a2243a5cbc88900391eb63d68b97100a103c4014b978836102440747ad8eaa1d64201875682c30b5c16f87ac820f05840834b9584e2076c1554b93825200940964b9184e20c5204fc201013e08124e2c27313892e3e25581bd036a0c542734b8d8a2a16da0e6c335081611d40e64b8b8ffa153c2ab8a608aab1ff42aa854d14c12e2602a8425022d2e1e2df85c314ad25060db894088870f3c05a84428897112c239848e8c9b0adc3264b85856e03f40964b83825e056c0954b818a0a226a5bfc56f096213925bec4ab13262c5451f4b7b8ace23ea302c1c5038618125bcc1ad099d19ae07684130cd5249e568849707c5164e2fb83bb06ba0d8c0148067013a027c49384a70866164a5bbc187003a045430c8710921f17b4487848e96eb0f1443b88df15a205a41f18b738866121255ecabd0bd5031e06380cf0c012dc6061810e96df29dc2b08abc808f011c53b4b6d8a4216da5b5c5f71595245615c891492e711ec2b0897296d30b9417388fa96cf15942af88fa96cb0c1c4d0811496c70094015820496c305ec4374b5f8a5216da5aec31d069529ce1e288368d9b014c1d98b5d14e616020e3c56105ca071c53b86cd09bd2d762788335069d184e30983f096b70fec155823b02d60bfa5aac50d0b6d2d3e2b084d8969b08ec17f48858bda22141fb48e58a3223925a5c27103b60aba59bc3310aae0e2c2f1859709992cbe25784cf099a155c1984b2d875e124a568c3fd07f205a40598104956f22f453b4a0987fe0ff450485a102d628e2556caa50f371e6c2654a8b85c60a62528c3c507c1293e0c4830a917f1c4442888be9483010412181fe943b0cd45444a0b8962168a4f7c0db07ca00a409549d98652259a4ccc3b5133115de2ca858b046615da4d5c249061923be2ca858b0466282a3e9c87d04f51e6e01783308b6714542d946e781da0b8c47746d191c60c2a321c3af09fe160226dc3af0983105c24a44b790a22a1a1eec187061909ee0c3830a839b1364368863307e106562dd85de827b07343b286430f5a27643a483dd0f4616a43d7813d0be626d459f879c827b12dc3d3813d032a0f743d185a90f5e26ac3d589d90e92190c3d681cd0eca064455689ef08d61e741c5851f099504f61ee87a30b521ebc4ec86430f5a07343b2827b027a17cc2ea8b5a827b0f743d185a90f5e04f432187ad096e287414285b4896f27643a481cd0eca0f743d185a90f5e16f40ca813d0c861eb44d587ab0f4e064455689ef086a1e742d1851f05021f4a0cac3dd0f46190c3d689d90e9226ac3d581cd0eca12ac3d48195096e2d3c3d3817b09822194596877e89830f743d189d913561eac2d487af032a12dc5a781cd0eca12ac3d484f30baa0644568419587ba1e8c25587a90b521ebc4d587ab13b21d2432187ad039a1d9426d85f3032a1e9c0c884c102f62ab459685d9152a1dfa26dc3dd0f4612ac3d485970b521ebc32187ad13b21d244d587ab039a1d9409e87a11096177c3d382850b661b9c26d4195839a1d944d587ab09e60f743d185a90f5e04f40ca86430f5a27643a485f30f4e060412a8561156e2cb4269877f050e00ac59780b30f3526ae32187ad13561e74292813d0f420f743d185a90f5e17c452049ab93b226ac3a44a4183f60a142d949d9832a04f406c80d30f3526ae1a286430f5a07343b283dd0f4616a420f87af0be214644328a510efd224e197802b09a50f760ca83dd0279190e0ca813d0b4e1e8c1eec0d701be1e6a0cac1950f5a12bc13585a50f5e169c3d181b71356168c0ca87ad036e12bc2d387a30b4a1ebc09e83c707ba09ec2684195912613b40ca87af0a0e146428f87a90f561e740e687650b521e8c09e80dd0e9201542b085a90f4604f406e8749039a1d94061825502f22274596867b0efe190415a8b2f01c6043a0cac893032a136e28f879c87b7227459c857e832b0f6c2f987a70be21eac44985af075e065428387a8898710943214195839a1d9412a889309da15842c086dd0d9622f40ca84db0bd61dfc0e082db04e20a9a1edc3db000e003c09e8a3d01c10f6e449813d095e27642618a4107b60f7c2e984d10342168a520c5dd0b3226ac26383e092e70cd454544c39126176c261897304f5276652084c50a9e26ac4ec85e09483177c2f285bb13b1224e4498749148222543d64a41827a169c06e87a2912707343b28a4111261eb42d28b4d0f5e1e7425781b70a0213342a88b030f55224e52081cd0eca04f40618a4f0f56224c3d785a90f4616dc14384af099e05e4193889d0f3a19ec56bc055166d224e52787ab148207343b2813d018616c42f987a7030e190c3ce888711261dfa321c18704aa01541d784ff022e190c320862f0cf61b042c0830b0bce124a527ca41039a1d9409e80c3110e) (q (ReplayFast.packedGroup 6 0x1dbc15885a516da1ff21b9c2ff0559099628582648243171c16c408381061ff42d2812086bf10841af412190021c0c3c483730241101e06e8c1a86e70dd41b9836b05b60b7c52185bf04de101c16782d106ea0dcc046808b0276003c10c440786ea0dcc1b582df05ae290a090c8010e061e2404187fd0d1604843a98c0b06bf05e449d412181061ff4345825509fa12fc3da80830ffa079c1cd8399073a11643f68411080e1f5c3f4846509420c9c1f4812106bd1f1e12a84fd097d1ed604187fd0d1613f460287f104aa276a381c8010e061fc417180830ffa1a2c3da87e90832060449d47b58fe2020c3fe868b030224ec3e387b50f961ca619383c501ba0f92381c68b04aa2d2417180830ffa1a2c12a84fd07320e742d685a70fd21194250816f061619dc42c88bd053627d42f683ed0fd911661cd839d146d020e041868b04aa28543fc87f508b220042f982d70fe21e840c0891288b31a2c3fc87f509e609543948545118e22743a988e10fd211642e488c10e05238606e88e0918f231c34548e18582225447688e1145f06dc0df83c9062d28560f3808d0ff228bc15a8267152a250414681bf142928be34587f90fea2d4c3c44a1583c22fea082c0d90525020e47c878905c61a2c12a80830fe204143f6895b147a1d4a041c08b010628f40c78a2e92b727a413d43f990b226c2082c39b073a16d41fc82b505820412462c1a503bd04161cd808b073a0412446cb390b011fe62838a14820b0ffc1e681048d17020c60187f907320e7c34585190b1e023412f87f90d161464446468b98061fe4046808307320e7c345858b18221642345cc030ffa1fe4572868b13ae1fd42d2880105ae1e842d387e90bea1fc416f8ae70cf609f4462851d09a60c9c60487d709ea16b2462cc030ffa1fe4572868b13ae1fd404680830ede097c12484f71846256a345c7fd0b4a20042d387e918061fe4046808307320e7c14481bb036e06fc12f868b0b220f244624ae58ffa169440085a70fd2300c3fc8729011a020c57285df0bc617d43f88b410ede097c124895b09da308e28d8b470fad2d0628e81bb16820f7c2694ae58ffa169440087f90b2e2b94610c1bb13992b9660187f9011a020c1cc839f0ede2b9412f858e95cb1ff42d288010b7e1e843fc84ed0a361f5c61085f50fe22b944cd4c218ffa1fe428d87d709da169440085a70fd2300c1cc839f0b2217941218465168e1fc260fc26705660a3a604c7f107360e743da84191811307607c82aa9837099c159828c98330b74573498984d202340458375059e0b4410c8989033e0a4260bc24913b5305616b828c980b30143e5418983121832609c1c9053d304628e825e981f0e6c1ce887693eb0e6c1ce839f131e0a6414d87f50382038c4fa4c0b87360e7420a8421181530161cd839d181d300e6028c030ff9303e51b87b4980b30143fc8519142a1fd460688670f11303628c888698171fb4604c8770fd13016602876e98070dcc1ba85a51805301e06e88ec980b1fe458d87fd06e60dd457885a517ad300e5788800942b0e6c1cf8a1498030b6c1824bff864e0d725fec17913d52fee15580b30d152fe62d287fc919312bc0da88c8821f26840874b4b83b62d2c08e82a697ef216445e8b3117eb283c2f64bf38576265a1eac3d514f52fc63ba8255103522163ba876b0ee61d8c3bb874508ea0cd4076888497db1dd43b5877317da1dda549ca930f1d16ce15f85b297df177c1c785e0925f24bc14849f980a627e25f6cbb50ef12fae176829888db0dc42364be988c211a45344be78a460cc232dc4fd132a196c5364727865e1c9a5f2c1b705212c261358b0897c712b44a74af989a213341c58af897c3152c2664bdf84ee1ada512c3cd144903de313863901ed2f764048b9f12412f6e22a818108ea102c487498d856a0a2406e80d901a6099c4c64bd982ce0a9c0d5823705fd171656e837906ee17124c6c98d0d9e16a4378498d83b612cc153898d03552f5e2a9854b14ad199608a8665053d114e0e0845297ab16742654bd3963a132a5e8c707064e2c72366c4610bb9095e12b86cc8273002c09c4bbb878a23a2591c4b5164509961cd839f09d10986130808104c90bd656782f48abb2b7c2ae46cd89fe1b3253fc39514fd2d9e1cb8b6693330e444cc4605806a181251ac395146929c61ca8a70965f16745dd4a45800e2cba450c1e7114126760bf8a44928f098c4a3405f80be26725c7c50b171d23de00688f696fb14245be45938a4a164a599c03f166504e62e18138979f0ae45c649d78956275a591c2751645275625589d4930b154c4c249fb806e27ea5c0c55117012f362a78af094871e845214a618ffa29825c3c5c1170d1b9601f86e4868700fc1a14341807e0d025e5c4f304aa07c24e0c115138207ba4c3c05b130e082411781e493df03640dc828e821327bc5c18108979302740354bc78142019a5e2c32707c926e6076840f137119ae0e4866a9787117423180129737202c1e288148e13109420584170ebe2054592880a827304e413b800f000a0dec3848b9b05a52f0613986b8977f0764457405f8a46017a4b4c3270a4625a2457c50b115d2c162f28b050bc12ab62a785de867f12ac2718a8f06e214cc556409f807e0cfa034c09f00d208125dec26f03ae0bdc1534bbb87c20f8c01680b30631) (ReplayFast.packedGroup 6 0x1dc24eec9dd0eca1dcc16f8c6c93bb13dc4ee4c8584de3052100c4750401320e02e8ae4990303fc095809d825202743e54c7f827a0b7c4058ae70cee22f45598c7d1029102e42889aa82ff06044d58677117a1744413855117a21f8c205817e97a3146c5e84c7d81fe31f251dc40d156628ec2d64c7d91be0f141a083fb07c60f942198357090a057c0934c7b888a316a223c473088d26f62d08ae513792d3e2788b4e97f705745fd82fe98f32ed400a4c77836606e43784a8995122aca100c2010de931d606c828e95131c3c100c6c5119905fe23a8335151211d419a83f1030211d435786a710a21af41838b3d089605fc10082e511f6159c58c46fb862e1bea639c5a5104929c62f5856b0ace29c2638c2d901f23172553caa7164d31be3b282d7127d31b623a8b9983022e62635c5a5102d31a62d2880c98cf0374632c80718c713dc60b4c618b4e30ea62fc81b17e22a0a62ec26f02322a9c1544c5b8bc617842a885fe93bb09244ee40638072018a62cc5ad0b4e13dc4034c578aa2146c2664c558dee314e4288c428dcb076459380f901fe099c1598167054e098c60d828f05ae06cc0dc82ff063208fc3724c518dee21446238c4f8b4a207a623cc1b05ae311a486c90d102d31362d3880495eb169457a4c4b8566099c13182d70b7e306c624c0d301b22b72623ca910f4d2eb62d2828f036e06fc367417f82fe2eb2304c17302fa182259ec2e7167929d61c98a74988b1a9c1888bab0f79310e1248a8694f709245a342478c1229ec123830a987b0e2c61e4c41902e2acc3d74c3f82ee123a61ecb810aa20cc401789d69863123c35e86a7117a0fcc0718c309187058416b813d0492230c5594c3b8b5220aa013c07f02ba0494013806a9873034c06c86b8986f20742288181104e095461ac6d1139130ce617880498630aa416d801c985f16a440f433f8a0e0cfa616caab15cd30ae33b8ae6985306cc0dc86b8984f0ad444385b50a1a17f23c4c273079a04043c480c0984b0ac40ec8267096606cc5ec4c0b928a0a34605828a941716ec5054bc18992172c5e04bff89662ffa611c0d701be2b72608c4690c8700240098642981f00b4268499b8a02266a4b3c32f12cd302e01586b8918f231c35c81db054d190e00886c68c2b095427f86150c5e07c422986429813156c3214c058b16300e053858c9803118c5304bff83b6139a021c1d300852fee040819297f31da44c44bd597aa100c20b87da97ab200c20587d880c7018c047464384aa190a36ac05b172604ac36a802b03fd2f0e28a852906812f062de89889723262444d42fd918e0bf435c4b0d88422c32372c4eb0dca1392041c45d01052d262a784d0915f142c255897d115e168a5a0c46913e922be0ec8ae5115d282625583270e0e26042a7855714112ce64c484ce965f0f342d14ae584e62e42041c46301060024008831510ed28564c48a509413002400880130d610e6623283c50b460e6452849f58022002400986e293130cbc196896d86fa0044009831292c3004400980090d5921c619384ab0a122e043838813179a0f144384947895e168a464c46514e5223612a888c918f09c45e048a78a0213f43f0488d89fa12e2438c461106d212e01d803f07f9200601d803d05591ff612883dc8feb1f7c209881087b316741ec84d08fe30c9c5ea88368107020c5e147ed810628220fdc08303f51fa6041896c8013020c0044011810600423ebc08312c1004e04180128dab020c36a47cb8106251a3dac08310951e860418870811f020c047478992b20fea3a9c4ab065a168c2e085c314c1017e285805e8d170f2c5c544a187c200b41f144598956168a1cfc46108d2298202fc4ab171e017c03442078142029c1034239847215d205bc0b704ea1ada1cec5bb0b7a2982150c99305421b621cdc5f711d5022e41188150f2a2e6c40587e3105a0cf4045803b10ee040c21e84330b460f841ccc3e3005a2c821c1c823102a264c3f14201891e0e0c249411984de0aaa045c4b30b3a0cf44168877020600ec2198b2e8107020c3fe808b0b4e1fa2045c08b08b21f5a045c20110020e6c23280830ffa1a2c1cc839d09f6022c214841109421d4c3f687b502322eea045c0830ffa022c2d6439b8736303c3f6439b81061ff434587f10116103422c87d7011b13ec2d64083810602321bac2b90b6d0dae1618b6c84cb22341854083857e020a045c08b0ffa1bb442c808307360e7413282b905861e243a98b3105c626c407183ff0fd90c062f985b484cb022c3fe808d8b6e1484041408b8dee214434587cb073e1e2404588310f41022e1cf820110020dac5c382d70bc614fc100880105ae09a4379862f0d160944100836b170e0234045837506020b3c59a82650fea13bc453426584ca020a1cfc2011002020c1588267073e1e8416b88c183760a2a1cfc08305621bb445e82c7073d1f2e34586f710a21bb445e80830f961e8412887f90f120ac41cfc7a10d16023404581cb05fe0e7c3fa47f985ba0c123e5c6f710a21a2c128820110020b5c1b58b87180226223dac39b073a0ffa3b7c851105d1c0e0dc8104873f020c1cd839f03b20a9c2cf84ea88b3020c1cd83990a462ffa100c5c701062fe422c81bb057e1fe404185210d1615e4046837506d6156410088c903c9020e041876e897f07045f544598106))) (q (q (ReplayFast.packedGroup 6 0x11d44874a2d945a1392064c0d10192181414c4aa1806600d414f4a6b95521bda51dc0430805282649f877a915306dc45449f398b6172c2cc89df8b7a26241f3496f94d60cfa4a8c269182911b6405846d100d252e50d882309f21f8a498c4e709c6067458a4923898a177a467c26910f123360e084e882ff0b8c0bf48c38f2a16943cb48bf837e06dc34748a9837e1ada314c2e305be1dfa236c17f18b1100e3ca85a70f1505fe49e86ec808705fc15b8b6d00850d5e13382b70235010e133817f056e010c08dc0dd0129010e0bf804300c2099c15b811b01a603e43e58128823705fc08d804283fb18a4379411b80ca016c01c8267056e06ec147828b02361fa4593831903fa296a021c26702fe0adc384825d00860adc384846c84bb0374095828f13de00ec0d98ba706260f920d3c475119d010e12e817f056e1c2415d81a700850b5620684031015069e15b80ff034e0d5c4a682d484bb0974326cc4d103909760bf82b706820d5c15d870904ba099c15b81bb051e0a2c06c864d0fd3074c4d684af059b2f6416681aa84bb0adc133851d04ba2542384c0d301f204aa12ec2b70fd2097407e87cb17091c1615b8b6c8cc322a435e464d8d621a3463c86ac8bf724c406d831488db07642858b8f0c990d6603283270a460d82021c34300ca0adc291804306c60d84195894b164203e409680a50f950aee01d803d010a021c400811905fd05fe0bf82bb06b217ec443435b8e1216d21acc35902fe0aec2e385b50b6e2e841ad86610f4e2a8c276881903961c34316851f103215843ee834108da277c407435982fe0aec44385b5118605fc1ac835b8576099c131888701ba25bc60a828f07d20f8c01783c9062e06740b382a705fe2fec040812f06b601aa1acc17f057616d42f885c7110e198409e82df117e144c1ac870508ea0074388870f10a21b140c08309119e1dc412a8b9e8e0b1c143b94359910e0aec07f846d11620d645fd812c917f05fc330813d057616d42f885c715460b7c1a0846d17da2f543828475003a1c3c3628181119a124c5cf83af0fb11c1616f88111026072c12a88be8cc3099c15d870518960b5c2df8c6d001e2a540d1819f0cc1230e28c85fc8fdb204454c88128e132d542fe45fb8a3217f42da446d85760d5e07f87ec82ff05fc40e8c4d189e0acc13380dd051e1dd46238c150cee1e9c33782df059604c40db81bf0dc603e449142d581b20c520bfc17f06ae208c3bd8267056627cc40a8a0901ba0a3c14688c30bf60b5409e82df003a1c44428870885ab27cc40a82b304ce037414688c310560a3c23a818108aa092451d830905b60aa415380f903ba076c35c802f07d22c74396846d04320b5251dc6770cf219fc45e86ff0d8a17a42e484910ab614fc2a283a1104e14142c54a0993e6205423a82b304ce202c0c08451080630c24f9c2b304ce03fc6408b9518711c16159826718960b5c2df828b001e001c259819f141219862d182d307a311041e8435786ae1c1406e86608e0b0d5c0bf80d301b2037457a82b313e6169c4038705141303fc3f68b95062927ce15982d70b4e250437849dd88ea2042340c55b0bdd0fce3408ae686af05fc1ab877704ce0acc6408773081a24fc13382b319021dcc23a8263182a1d9414782df15660604387890f0c661114228877107d20f8c01783c906260fcc0718b948dfb21f4573435782fe1bf462a899b04ce0acc64083571336169c382813d05be2b9c33b88bd156620ee40887db0f4b142450447058f462a8440146fd84de0acc60a8c5513360d5e57a85a5175a1f941e48bc48403102c37b417f82fe207410080dd189908063ba84f704021bf43d38c5f18a216b42d2883b107e0d5c40f46fd84de0acc60a8c4e8403135415981a781fe1fb4640812b19060d020bfc2b3034e05fc100813d05be1c1406d86fd185a2052384c249061205bc0df81b7025203e435c470589aa0f4c63f4201834e037410046fd81fe0f144de8b5b055108060bf81a709aa080463e893f09ee31ac51d813c840305fc0d384d518fa08043b2877305be2acc23a840d0302243c50e84450c221daa100c4f70302080420689f2840313dc3d28249168e2a0c3ed8357102505fe0d380dd04de069c15984d519020d0c100881508ea05fc415818108aa277438487e30dfa172429f854517a2209a37ec6fd0e0a22f436285d10922209c1d08a89864e146c1ae49dd88aa11d443786bd0d7e1a9c45e86ff07e217442e48335104e14fc5e887e282ff0acc1378c810402205423a877b0e7a1f343fd817f034d0d5e19385510a362f4a100c2b3040224fc1378c8118c610346354201856632120d3cc6704020acc1ab880b027a069c40a847508062a220d3cc67056608041ab84d501fe1fb41a0826718722c9c0d382a886af0d5c41d89dd19150d5e26a80ff0fda0d042d3826701a6036459382a90de2069e0d3819d17f604b41ac8357099d319e6338c8715ea319e10082b318ce30e416b894098cf13541598c6d040220ec2d38c670ee131b613780ff18ba04640ce8c6585ae0a2a100c2b318da08046328c8699171dc440187a309ee28ea100cc8704de320441d8c69040232262d4877c840309bc64084d518b208046354c879876202a636c2b3190a31943bd826719020a3440a88c38302230a632c4d504ce320441d89dd18ca) (ReplayFast.packedGroup 6 0x1dc1d58019049e189251dc2bd0b4e2662504c479187d041615e894512661bc463b81049333251461c8293051a09b461448cb84a230d2427c397072a17ba35bc0b700861e2c51d82c30d0604f431485b90f2609442288181061219dc45e843114623162341c2bd05ae09a44a28c1513de034c35b4201836606e435b40b7808602dc3c787750402207c2d2881d05820d6c4338818840302dc3ba80430f1e232c05b884f10322074341877500861e3c171824909561f3c33b867b1232216445e827d0ab60a6414d85ed03822664100881a933311bc071877509fa16b41f6888f101d213e05b87750086219c3c742f585c6213c48c81c105e91a0e05b8805185e02dc341877500861e3c465c2c105c62a8c40c81c917422ca45cf4683816e19321fec9fd07ca0c9c1a0887707fa05a45b9417f813e13a20bbc5a1079222fc14740b78086232c05b817f02ee010c4cc82e30d062fec33b8859117a0074160898f15462042341c04313320b8c1e2868293331e5c160818108aa092418686790dfe17242a288950f2502de02180b711971d8c0bb8a47048f091c3b9470b985a04f2123c66d0ec502de05b817f02ee010c123813d0c521c2c41d8c2d102221361608aa29077263c42c867715211c2e616878c848f03745aa4163859e058c16941ed84d60c4a05bc17702fe0f14021884d078a259c05b813d0c522a2c33b866f117a0b2c2f585ed0262156c237887707f6289437586b7095e07b43c88aa30a0e23cc08e84e513fa06742ea84cc83db135453b8341179a147c38340b78b7e0f144b381ed17d227f406a80b7128e1ada0f6c5bf095a1da45ef827510f105fe021824702fe28240f68795102a19b6171818883db230c17185a50e8207b440b417f848e232c171817f0ef61dcc23a840d030230b43b285bf05ae31ec487417f9196091c0bf8a9f102911de4cc856d06d21b6c1d5860c82ff232c123817f02ed07b623a840d003a1c44387870b10a219b4319827d0532263c23b83f1133616b40e28a7503da293a0bfc2e301ba05fc57386770cf622f413e801d133620ea0bfc2e3131e2e5c0bf48cb848e010c3ca87630f1a20d423a8b1d15661dfc2df82d71886316c33f84450d8a232a58ecc530e21091e1238a09048e05dc1e2804311862136171868397ee2ae2333c84d1059091e0bb83c512ce03741f183e508c226242dd884b0ed209b4135837882ff0b8c0e484f702fe263c4cd866910b2199c0c0862d0cee1c2c26e8b5b159e17b401b833708f21a0c1234af588c22622545c62915cd291e17183c5030227ee183889797ee19da448c507095624c4547854f1549215e19584d28dfb31540078bd487e7185c14d42f58ab6141c448417782ee010c1f987630ee23224160877108a2060438b876718ce1de437e846f08e611e423a8773144a16dc2768857027a0bd453e876a85eb0b8c20b83af09b61af436486c10cde22f44288671059229dc2f588d1061214c412c82f513f62d7242bc269182a315406c800d0d1d1bf63b88c670ef20b041718b99082e1dac53c87770ac21bf42f746d996ce17aa1f9c1770302225c17183f30db20c1c33b82c110b2263c42d46d985c616a458e8b2915e90fce1f9846f08ea215c36c880290b72a8c40346d985c62b9c33e862f0cee2164598898f1516038c40381c10db2291c28384ab0fb2202460484e490af0fcc61b885b0582215c551882090af0604171845104aa0c2c33f86c509b60b0455188570fbd216e23a846f05c6072459488130582289461583ff007e315409e885b15cd30ae0718c1310b230aa633c5f114792ae633b87ce87e70b8c1f9489782ee010c3c58ab908de11cc23c84750f1a289444b84510e3a06041608a3d0be21e4c12a8c55027a18a462cc7810e360c2433b867f117a1b1453b85eb11a21e442af8a79133213043c24c558b7e09a416b8bd50516068c0cf85a3059e0b4c1e5816382c604ea315c56104aa11d423c830b04ca19dc1d783b50d9618aa55cc043112e0b0455c82db0c5216fc13482d7182a0b3c14580d301b231460cf86b695730b0455c8aa30f212ae61608ab9158e1e4a55cc18104aa158455c830a986f17c44754b1d904a0b041ad488997d622242f64af590520b0444ac5190b6d215e1608a7c88db144c44a41fb8be207ea0d3c1c917d505de58e8a3b05c605dc40587cf0cee19fc42c88bd0d8a069c2f58299131e156c0e08823070612ac20b8c3704031414272417795ea28ec02185a704021f9c39582e3100605dc00e420183020fac2368c470fb208044cd433983020b8c42b4177881a11d417187110e1e1c2c428866d0c6609f462c899b0b5a13541f88299067207140f6868902ee0c2a627c24f061531360db81bf0d71122e42c8c4c88db1f9c39582e3100e072427b817f08da266c14c866910b2199c31686770e1613742f6833708f2122c341830b04a6091a3ccc5a10f31313642686d8989706dc0df86ac845b11bc2ce85ef045a0a62624c0990929311e19e850909562a344988c5698631bdc4288bfb85c61f3a5a0c46116812a7e1718a9e8da309543688b2c97ab09a42df8c4918292e8617182d70f4e1f3c42dc85b17d52e7e2e3881b174207ee28c81fa970b169c40e4b5b84a605f41854b558582254258ec771162b169c3bd48978b521e5a0c4c89715cd05de0bb81889553)) (q (ReplayFast.packedGroup 6 0xc0c0bc80cd0cf619044d9867710b21f043f7810d15a6032c57f410d821a1eb20f6c775019a05e412483030cf619044d987dd02e307b416b87a702f21dd412483030cf2192433b88bd0e661f042e380930bd611142ec834702e2053c432813700de01dc2928b67103507b615a82670b8e185454a802b01c2003c05980b911620aac28f823b03c2219425588cf0b461734049410d8fba19dc33d865903da038c08681ef0382072434ec99110311a6e00f8b84837306e40d98014861f114406682df061d192e133828f037206cc61482fd02020f344e2860f818208ec5d74569876a0b7c09e430f830e106c187401f8656061c20d83b505b60b7c09e8ba302620334228834702920944124864b0c92190435286bf022e007c1eb44798c2a02d42b443b5830e106c0668451061f2b9c1da867f0d8a061c20d830f08f10ea64278afe84b3106c0c3830b0cfe1b141d484470cf619045718677117a0964504848f09b611bc23a860f0ece18ca307c8bd16a61b643de87b109161f122b4c2b5152a0aec015819f15b9140e0c38a6f04a6268a1dac67b0cfe19043628c49022d096612c83b513a111e620d8495088e19dc33c867b117a1a8c32080568703061c187c479121d031e0fc81ef0392070c06386d30a05015e20d8ae3109e045c1eb8381061e015a286c26705620a321dbc2670562254405a8c0a868f0c34435814880af0d1c31983b70d3a1a6c04b85690c1d007e00f8056882f02cc5ab89c486570064195875d0c3e105c4318744882f17c420b875908a2143220bc759082e24843a7450d8be21a843ac87130e96171c0fd82d70f9e064445086770cfe06042ed88bd0d8a243c2f584951242156c1d0874f0b162bac1d1850d14e21d6a195c0190eb2187c350845106551a8616d82e305be1d1c09e8267056a22c415382d7182a0a2c059819d00561b1a195c61f00321d6419587ad082e1d3c59d869f8e8a29f415a8747188e11ce5a9875a8657187c00c87590e261d2c19580c30d3e1d1415f8181173211cc23c8b5f0e9e272435e86c90d7e22f442886a306160f5c12c831d0db11a7e195861f0c57079c00c87590b8e18ac34f82d7032204f40498a990b6b176c2da469f83ce030c2bc8a950e8e2d4c3ad8507112212ac19984cf063600b41eb8b370d422a343538bab0ead18ae00c87590e261d4414381811732232c315874f14f21d6a30ac267056a0a32195c61f00320cac49687448657187c00c87590b8e079c19582d70322024c0c085d9119626d43a7432b8d3e2a5414887470b3e09b41358b530d8e1d6c28384cf0f9e19f419586150e9d1a7e12a81e70af206fc0db86c704da0a3415a874716a61d6c283889109560ccc18286770cfa1a9c30a8bab0e9e311c3ab461f803202662d3875e80af106c1eb8495022e02641c08347076e015c30f869e8c6717ac31985ec8d07012408b43f381da0fca315c4f30c55193615c8b6c889f2b0c61e8b808753113c1d484948c6711e45b345b5954a1d6a294c11714820c2a293c4730bd90f0e2138a2b0ea90d8e28f84d3099a0cac57e42c381b206fc1494109864e04244bf411f864e27dc084ca2f07c9011606d8924808707245e54019808602dc00c8045023e037415e836302120252104c3c517ed047e00c80451865046e2cf828e808b010c00c80b7008a0af408f811b02130af439a80dd175209b413586e300b60422053c81910362adc33b882e808b006402180b704120b0c2dc80a7171a0f0c161804487870b0c29081bb12de29141e186e30a2309b4069828e89c3094454143c38a420b0c4c343ab895a2d22104c0190c99057e28584ce8033006405b804302be0d8c29380dd057a230c10485a50e7e0dae0dd88ec86c70af406e836b06c609721b5c3c507ca0a4c25e89450372212c18942098cda205a100c5b7078616d20afc0b706d6006406e80b7057a010c10082e302be019448f812f01c605bc47841ed90b20a6a0afc01901ba02dc15e8951023e010c10082e302be1c2c40a415f85c60604183867b04fa19dc45e8859013e20fc2d6866d09da1f6c2f5829909ea156c0e084e91021047e15e80dd078a0f941f1846103da057c512825d04d62edc1fd884b0626047c0dc89d9075607fc1a084e10411097615e811a82bf057c24241ed857a037409781290072016c08d80fb03d9080615e87950d0618a4100878d106a2a4c23a85110e1e019448f8633143d080615e83c50402019448f89d901f62c2412e420181ba0f141f184450d060af40c086290e3a1e14211890f08de28941008c068a231e343c2868308ea1dfc0c08ab30e1e28743628791165a1e4c07ac51101e9081e3c887930f1a2ed43c24019840e006405b8c690a4e202a103c207003202dc293c2c3147a16dc1e1c5270bf90eae0978b830146064a1b1c26905b1081e00c8c60814f2f0c2db404580ca14a44f6836307120f0c04080a7008a081a00cc01906d602da00cc6b7016e006440582e30756108c3ec810505ae1e8c573867710b22fac0e0891a8757006435b880b016e0b8c08282d70f462b9c33b867b10b222f413e8beb0bd616b40e0855b09ae22b440340f5895624aa00cc6b705c602dc0858a3b05ae169c3fd87cd0e7a04f40c08c2d15ce19dc33e88590cde22f4218895305960b245188135041a083c10880f50c6a18e404b86010c4e) (ReplayFast.packedGroup 6 0x16a40b788231056071c4a8828f189a03e459380270551071e255826701a630e462681db019e2f620b7c301024b2a8c4124027804e077417f40f3952a2634588409b8bea1cfc24f84a708ce117c3d08a610aaa15c42c8822f04620a9a040c17d189d01ae00f81c7104e15442fa87b5068a0f4c40a806b01b2034c62684d115f20cc41b783b9093e01c6254818b090d01ae133877b04921fec39e87cd076a0d144a8828f035a31340df80ab01f201c432b8677061205bc092804100d607cc040807f03820dca038c335080a0a5435388bd17660fd42f5856b08f611f407985670c6a18e431b80970c4e182403883a7063a014c4ab86710135071e133877b0e7e0ed426a83450682007c0e3881501fe1bf451b8b270552120c5a641c78ac209243fd873d0f9a101419a825712e62adc33b86dd061215fc0b985470a82071c47d440388f620521dac4f509f21dea188c561003e0c0453b870d0c5a043440b8aed17e50c3e0db81bf0029094e18884d8843f15145b741718aa21ed44e6410d866a2d3a07bc82b187216fc0cf82ce814f099c09e88b1152a2c4416b82a7147a16dc07180ff01f203640e085f709da205c3678829169620942b080a715361f92053c405066a0fd45ac84de80b306ec45f401f80ae01641e985a9103e0b5c3d380190eb205e400f80f70eea04343e087ef121219dc33c88590cde22f432485ed02e21e3c0538b8482e3033407482cb13620b2409b847f0422087c359814f08ae025a086c2df021a1e9a02cc05701ee1dd41e9801900b216a440f801f035a2e143ac82bf152a281c067828b02f21e3c09e826d10c6038440d825115060c1c40c86770a2a216425f8b6281ef015c5c2805700321d641e9825301ee09240f385a9103e0b5c09e819102f2033418186770cf621643208ac90fba05c43c7895317d62ff448880e303821a7440740f780ae2e1402b80f7035a2a543c7825303ce16a440f8b9f03f62d4c40c8aa50a0e12ac2a7855713ea0c3c09e83a98f9e19dc1c0c859117a2fac22985ea861f16f413488cf12be11042728ba305a608ec4624259836e1622129c05705be1e9c02c810d85ae30ba02cc05705be1e9c13482e30f1e0b6c02c8b8481ef0f4c02b801f185d016615a8a9511621854153802b01660674371405780b2006404c805700b301641da405781ee0ad415f80590b52015c0d6801907a61d843a28747021a0b5c3e7867703222164450898f0b69043600c80f7056a1d1c15f87450ea21d2c389805903021144086813d15ce30b433b867f0eae216433788bd08621b144a982e917d6263c1648a310bd6038c0e0875b0a62264423b84c10e9d04362288181003203dc15f87450b521d8402c8057035a0f4c134829103f61d7412a830b0cfe1b1408684db0f5a1a7c3a7410d88a200643a285a90ec20f4c31540f780b216a400c80f7027a043418787610e8a2b9c0c084510cfe1b145af88630e9e136c3ae410d81ee04f418780f7027a01642d48057035a00641e98761021a1d1c129819104920604450885f0bb2239c3ad42538e961c4c145826d04d61b1c00b8ae7185a19dc42c866f117a0a644a982cb1462070c0578962821b00643a585a90ec21c4c07b813d00b2015c0d683d3152a2c443e780c3032219dc33c818108a2228445e84310c9217640a78acb00de01dc319875c81ef01642d48057035a006406783b50ec1016616f813d0032015c2d4805901ee0b8c1e9810d162a0ac420142218f2e0ac43be410d80ae16a416d801900b2187c0868451035a09a416b829101862e8c098818704920d1a107c6c515b503de16f813d035a0434067c26918c9016617182df05b606b409e826900b20afc15a879705ae2e8c14881fb08a20b8c3b1879304aa030c0988747030e0d1a02cc269035a0a3c14580c305ae1d843cb81791162114407189bb0c7e1904324867b029e0884186405787a6007c10785a900b20afc15a805700db0b8c3cb405987a6007c2d480190ec20164134856880b30f4c00f85a900321d842b483d3003e16a400c8761076a11442d483d3003e033c3be80190ec2106c0c3874305b60b8c3cb8bbd055226b40718191019a26ec31e863f0c821a9c324867b0d8224340a7830d092a28e4080806d04860e8404780590d9d033e1e9801f041e16a400c8761076a0b7c3d7826905b60b8c3cb82a703820aa4071841b030e280c3f2805504922702063c26704c60a3c0df81b70b8a04044e283cd0c1e22c2019c03301ed015e107801f0b9a11443be82b50f2e015c414825504b1015e3e88741056a1e5c06385ab0af2092402b40c7830e106c35e86c910b222f4428861904f6031c12983a8818f033c341405788360e040c38495088e0c2c33b867b10b222f432c8057019e0ea40278aeb018d015e33d86410cf21a8c33b88bd030e106c28180568b9b007c00c85b98b521d82195c3cd02020fea107c01f18c104362d3882a803f0064195801f0d36064423c810d057e083c12885b91035083e0bc83070cee22f43378859014e1e3c15f81e710c6206c2e682d7041d17360bc83070cee22f4337885903ce1734107c7a717d603a41648bfd0396234416585ed041e04dc0e7868788fe1a1c32a45cd84d22302053cbcf10c6029a23cc2db05c60b7c3c781ed827a099c2df82d7174611e4167410d8eea05e40f6878f0492))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc13383d305b603c65d18459017e0f4204cc2df013204f2058c00900262b7204cc2db0a6e0b5c5d18131014e169c29b85bf00460954411856109e605e404c80cd0bc611141a3409984aa14fc1ed40238b4e008a03dc3b517d5008e03d80990b12029c3ca813d0e7a1f343fd8023016219dc33c88590cde22f43248beb12a60b2416588d1039617ac0cd80af0a6204dc0e786510ca6180404b860900ea115c068814e816301ec05380990f2a15e4419402380f604f405380990f2a1fec3e6873d0b12095418286770cf219f442c866f117a24dc5f5895305920b2c2f581c3087602bc2988137004603440a0813f0c0a182c34c83ad0c4a151c0f48a488047029c04c879500f604f42c48255060a19dc45e85eb0cde0b2c09b8131059214c4105885912a602bc5f582f316a61d7c17d801f0cee22f42f5855b0bda11bc21d80e30386070433c86a303ce1fec3e6873f0e7a15e40118261070609041f687a102da023c0488605146a164419083d680f7169c2c4863f0cee216405380990f2a14dc16b816f10f62d4c411825504d222f4427867d0c5e19ec33c89370c9216fc00f814700f605cc0a980f1102a02c40618291019312ac5978c4c81631f3439e86590b7e15e406480b10292053403a8445089a178c29f895f14960d9a078c47d01e205621b3cb010c9e15fa058c0ef0161054e42c81530535051e16b82690b7e05f403780c901860a440d68a49044614fc10585e305a61114098814a819316fc0a78147088a04c42f182d30a7e2b1203dc7cd0f2a19dc45e884f10b2032433b88bd0e7a1f342c8882305ae1d7c31387950cf21a8c42c807b09da13fc3f18c47102a084c18d83d70bda0fb414d421389560b5c44d84cf171604e4626407b8cf61964580882305ae09a43e6873d0ebe19dc45e884f0cf224dc2df82c700f6197c10985ed0db211bc215847b1716205425585e308ce28945308c4d03e6085c61c829084270d9c2a380770426089a2c8c44d08ae1b620b7c77b0c4e1d7a079c53f0bc5026604c859101e618fc33b88bd0b4e04f40e5816e8c7f162441740f38b4e029c3bd858903fe026400f82b3004e03ca31ac1b50c6907ce16b81f28c73104450e4637881e2dda31ac2710fd118761388bd883e709a40f942f385e618721dbc2d7076d18ce17688888c57000c36a41958bea0652313c2bd1331187e16f8c2c82bf12ac0af460f85661c222e6c2bd13dd171628f87f0878712241e145b983ce252a2dac4651681164e2a88bd6846b08d44624591813214dc16b80a70b4e0acc4998c4d019d026605380988b13169c07b413b84de16fc16b8ba30566306c16789331002033c06c819f06ee04ec0448842829b115c03b814c81ef029c3af80a705be04f417187950a6e09bc16d85c702c20acc60d80f7051515c60bc80cd022105be15e816f003d15a62d288268a6f029c63045158ee62d4c3c645038bee245a053cb1b014d137e55b890a898305e406689a488a72b3438840a7803e0e6c229801f014e17cc260813d0ef2136e47984e10eed13062df82d7160a177c5f7845f0a9e1ba2229c0a7003e17cc4da8453003e029c23bc5f3073623cc26087df0fc22d4c12a8a830f0a04f443282b50b7e11da260c5f309b613042df85df0bc2117c5958bcc89b70b5c260c13d097f2b244d08abe894f0b6c31485bf04d22e8c16785e10bbe2fbc21c853714d1114e229801f014e17cc4754453803e029c2f9845311e6129c23944a98fc22d4c3ef44a7894e007a011c677117a17ac2af867909fe071c01185470d29129e2f98a3c88ef033c16b892288e71d74239874688a7007c05384518be623e2053c01f0736029a20fc5f710d10fbe2fb851910c90d363488711069a0fbc2f644059666164a1dcc41b0cf5060e1608b6a82eb05d40c141d183320742053c5a9014e1df41dc8405152e1e5c414825507a60c1433d86590ce2141c2558447102e2a343f2833f083e13fc02a871f066606b45d8834c888f27a418244319362205a20dc6410cb2044a202c2e3152e1e5a1dcc5a907721d821facaa5150a13921dcc84d014d0ed6164819b039d0e9e4f284e4814f029c2d4877d105220945a982b50f2d0dce3b7871086232b3c4398ade814f029c2d4877d105220945a98796814f322405385a91051029e05385a914fa2cac3f240a79912029c58881bf036e18542dc83110b5220943678a9901f2317409e431198e20052053c0a7153623520ffc2551501029e64485b901b2034c05389410b521b3a053c01f04ce16e444384ed051216a441488251532029c16d8310804b099c15382ab02ce02cc61480cf05fe0384118802503fd0c765b1806882e306ec0b842cd8bba12942de848680e315443da819504ce03641448c5715f213441a08ac3066226fc2de83b900e2026a0cacac108ce117c53085550329071e55e86770cfa19bc45e862f059617b42c1813702aa0ecc1d28b6682e317d40b840f384ae0aec55187e3059a071c07942cd9546099c031828f03ba307462640f39546034c62680f284af208c54d87de83e716fc467816308820b4a031c7a1025204bc07e806281e7034c06c8267051603cc53c8c39118e076c25982cc81e703cc3f14027803e009c0b7c26702de208c0ec82ab01f230a42d4882b0dca033c6128c3882df2f3c18085a91049009e1a28267003e) (q (ReplayFast.packedGroup 6 0x49640580dd0e7e21d41f1820307d2226462685a1078e0cbc4c48291062e152c4eb82d9042e2c8c29e823d03c503de13f84650bea1554101884681a31e5400c82e301ba1cfc39e87cd04aa2d4c41184ab02121f8c27f80d1105609fc2328bbb1716080c1f488150bc60c6c16b8975027a19dc33d867d10b222f4338862f038e0a6414d85eb0bda15ec0e083ed133d03465a988230e7e037408487e309fe00642bc85c70bf2095417189750cee19e433e88bd0dfe18bc2f6846f0a8a17242c184450742127a04ec2c10eaa0ad4160874705c60afc3a2809d0eb21f3c33b88bd003a08243ab409d856a0b0415f8745013a0e6c3ae409d8af202742558472813b1d1c171857904aa25d423986771232141c42c809b8ab628b2023c09d004e011c40580dd0e7e026c1b5877a8137027401380471016037404d879505c61cfc4768c4d07921f3c1f28677064e131c42c88bd0bd6156c4c7829917ee208c0e0817e808f027404d80d101ee011c00c830116da1df2023c0190306011c5b68778808f0374551812516da1ddc02380dd02ee0f8c22285450b91049631482e304d202543b140f7813a026c0f380f7016e060c180879710522d4c092406d813201b207bc1e7013a02dc04e80d101ba026c0c180f715461e4439c882105c623b412a81bf036e0c1435685450cf22e9443a40f7813a034406e809b01ee04fc3c981c9049220ec18287ab0cee19ec13488590cb20a3c60981ad01c6289c0f7413f84aa13cc10f40f781ba18a417182690f260a3c12a84f30ac21514454857f10ea2e9436f40d1804e027404d80d116da1dc2068c85b0f1600645a981831011027604d875f013a034426a889508e5026e013809b01ee04fc40583570ef504fe1338263004e03dc04d88e10e0a1dc207bc09b0ebe02765b687448137099c013809b013a03dc405882b01ba0a3c00c846510ea313207bc09d03ce03dc18080b681ef009c04d809d04ce098c470880c813b009c04d87550ebe1d8404e80d081d3037c06b86c6813b0274563875c813b11443ac826704c60954443809d0eae2ed428f874e813b0f140c089130e92033c4a888790b7e068c611409b81d2026c133802701ee027440540f784ce098c55188e1100d03a604d875f01a32a8c3ad409b804e026c00c80d1083e202c133809d81ba0a3c62680f9013a183a068c09b09aa171c0f38267004e098c068828d051e06dc0df82d918ba03e456e83130e5a1bc2068c26701ba01c4404409b8ebe3034133875d00e313cc12a806b8ac215142bf8abd0dba0b6c5dc406381b206fc1474035806e00d426e4027814e03dc01387950b5220ac03180a7003e008c413819505ae04f43fd87cd0e7a208c03580f50ef501ae0118a910cee19e442c866f117a19244a98beb05d20b2416585eb0bda055c0e18531026a04dc2b683690dae1b6c22b80770c061834068817d029d018e053801f0046209c0ca82d7027a20ec02ec1710ef5009e053875f0046209c00f80f707a6099c15980e9004e04fc2fa805d00e2320202ec0a71046008c413801f02e2029c3af82b304ce008c413801f0ef61f3c33b88bd0bda11bc02e87e30776026a02ec0a70ebe0acc03540278566099c01180a7104e007c26a80270fc6143c0318b27054e059c07c82ff047e2c3c61c86b900ba0a3c017836480c70acc39f81db03ba30e4031413f814e30ea074c0a70046209c00f85a910560b5c0ca4091902e03fc3b0407b856201ec145828d128a2004080802b15b900962df82d704d20b3c5d182b1004a0a2c1468945100200ac05a837880f70ac415440238b4e008a012c2b1166a0ab2011c13f09aa03c41f58025014e1e5400f848905c6008c0488153027a242433b88590cde22f407482cb11a217b409b868700f5054e09f80f1014e02443bd81530a6d0566245866708de167457b85ee82a712ac28581bb119e1a2c266414d90fa242209fc025014e1e544118251004605e417188d281e3029c40a8025014e1e5401180ed08120b8c1fc863d0ae1009601180a70a6e02443bd82b102f203c4128810b07a604fc18588150cee22f40a481d9004a2544325414994ee208a09fc023081214dc05380910ef603c412882b104ce05e4066830b0cee22f453b89a7104503c616d82df027a0edc5d140eb85b60b7c0f640918b4e0242064c1790615026616d82e30c522e8c13485bf05ae033c4a882cf005602d462840918122029c3ca8099102a029c5a9882305c6008c12a8179061619dc33d8859117a190456487e3067a122c116866681330244053879505c6008c12a840901da1302048c02301320d7c0538099027e0244064813d0046242425f86770fc622f42f685eb08de156c2848a6681931f3439e88150046102412a8179121203344d286770cf219ec07588bd0c921a8c32085ed0bd62b4c23d859116ce0f5c1c3814e812304fc05385370046032409f80a70e7e026440a80f105f20bdc04780910046102429b87cd0e7a09540bc80cd0616269433b86790cf603ac45e86a30c822b243f1850904260c6c2c883d681e314dc2df813f04ce0f4c0784147875600b4148413f814e208c04c802304aa05e4469409985be04f404c80a7004614dc09f85a70191050614a8abb03a2194c0ba40c985ae16fc133810b07a612ac06488cf05220f341e580e11716303a09fc0990a6e) (ReplayFast.packedGroup 6 0x1964317809a8233104c1cd882909fe015412a82b503e900de58d8036821f0b8c44b886c82070b8c1f9406b8aa6132a01bc06b021e009c0858037027a0b7c0818119078a2dd41a085070956060c436867707021d8c3c280550389060e16f878f07521dd208cc09f03ba0824107410382320404613834082030f1442588df10ee040c0808433087a294425083131642251a08cc13f030500de0858119006e0f145ba83410a0e12ac1ad82690b4617042e1898907ca0a1c26740378232027c01b82098a0e12ac47984e3126217f42c28aa4806f04fc0858037110a095c480813f021600dc442820904ad00de09f803705c60b9c17287630f0a1e0438d878d0f1e1e4402a818703d1046608c8c2704ef0f14425826f06820ff446f8877020602cc21985c314a212842d184af0625046604f811902ff09bc28384ab11e6138c2fe85850ade226c4c485c310fd04fe0bf82770fb9046609f8187023209de0bf840f0fb504fe3ee817f02f2046608c813e841f0b7c12b886d11fe19dc23a88590f1a263c408418385be060c3b5877517b61dca0c1c2df013e060c28384ab09c6156c107418385be09dc0c3886d11fe19ec23a864110221f6c32384f900aa030c5b28b1101c606b40c142778fba203c40c8c5f09f2099c15a805505be05e44848b6510a2038c1a688b103060aac18d823b035a23940f042758b86168a104c72f030e21b433b86790cfe1bfc362820884af1f74407878f0cd6206211fc5c3131107a623a833509f207a40f181cd07460ec45bd420f82f22364183413f860e19dc33c867b0cfe1bfc32086590d8a2b8c104813f0ee9082645e85eb0bda1154622801d0b92125440887db0a5e15ac53f413f8fba01541248b1682330b6c09f81190ed61dcc3bb8475066a184c5b0411985b6046209fc775023322c4071824902f2280402a88d48227027c07b827704ea0c52086c3c510ee249c2d840f7878a168c2e080d1092e020a038c3c512ee1da450a406b9636043c0138071027a01ac16f80f70ec60e6c3bc84e10eee141c25583810cee2afa07bc2df01ee141c2558563021a0ea43c9410d84aa0c1433d867d0cb218bc04d82f50f09026e12a84ab0a0e015427f809b0e3d03de16f8341073604343c8882104aa25d433b885912a626c407188df01ed043654c83410f261f840e4866b0c6608243f6406b80e20e6c035409b83ee06b40e083f480d70ad44438267154613b403582b51546221c276813d021e009c1a082b505be0924548820f0cee19ec3f088bd0c82196402a85ed022611bc20988770fd901c6087802700e20e6c0868507095604643bc876304a20b8c04d41198a0e12ac08c879305c60924182867710b222f42f685eb08de156c27184e5013e07041e28a13053d046628388f304aa12ac26a854502320c1433d82791232196402a84ff0ab60e9a08cc25505c61e143c3871b00aa13fc0bc889d097619ec33e81af0cb218bc0fb8583076604fa086c10d0ef21ddc4e18762821b0434410879305c624f4485410d84aa151408687df0fe61f143c884ff05c625d433b867b0cfa216432c862f0d2e160c1d98afe821b151412a834116a613cc2b088a50f0a15fc23786dd10ee1b2c086851480e3043c013839b04de0ad44438aa309da01ac03881c102320a9c07182db041e1f8402a81790f9e09244e7867b035a19045b88b10841f0d0415a825503fe0c143ef86770cf6015445e841b0bda1fd4104c46f10ed01ae035877880e30ad413780270412015412b80710fc108260bc8249053a0c32035c06b0eed043e58d810f0412009a063c2b5018d082610485a90fb220143b88055030e1094107878b0f721f9c43686770cf619fc42c8641049210940c380550196267457f420f84921f3c33d86410cb22c5a104c2db05c6029c3ec88050ee21e2c02a88b1030e1094104410f804e043c09e82df1636083a087cb1b021e083e107823f0483029c3b8423f873608f6053878b045b202412a8b5305ea201a107c3ef0b521dc42d48809056a07fc42d410f85b60b8c08780a70f15043e137810f122a0ae45e785f7014e1f64404880709e201aa087c10f0ee2008c1f78778821f05e410781ad073608b43ec880900aa22c4588889d01c6030c087422d804608b2107c39b041e2024116cb3f0fc1083e0118255113a1f644298a6c806f2b3c3f7870f030e083a018c03700620d3a0a7c14f07e1087e45e885917ea254a109c9a3022907162128187038901ae128806a8413038c1248a0083eb0ee444e41ed89422e720f5c2550e02272c13d417d82fa185c4ad81eb053d07a623884490d51078e24986c3069d07763ba877311161d8a0e3c0df01ae00520e2c8ff141e2d920d1c7bd0f0205f43e0418384ce0ad445882ab05b60704183885303e905fe2128413101d05f617180ed0c6d05de2568be082eb11746004045864e148c4a78045163d05be2fa8ac282db0cbc06d83e882cf1d4c1a04153805e0c4a0a7c5e709b104fe17283d4824b2a3c27189310a662a9207bc25510220bd43c640d18b3217042e1809d93120f8204dc9750cee216445e809b0bd5011e256854b0e0d009e0138047013a1d7c15982bd123a202c06e87950032034441380f710560494222845d08c6298429682e30f9a1f3c33b867910b222f437f85ed0bd617242a48299131e07141b482090805))) (q (q (ReplayFast.packedGroup 6 0x95427f84c3030e21244e740eb8be60c041cd88f308ee0ad4056c80710122d4c3c5409d8fb2008c3f0402180da00dc01380ad027a00843b9809d0736051204ec0210ef202742f984da813b1dcc3b584130eea061c07540498b3216ec2de809c804303dc09f80210a3217c42a88865028621b4092867700aa013c0248859188a1f5452687848287203c3c7814184922ff2092c179060e2d9433b867b0cfe19bc45e86410d8a17ac54981170ab603b42c582cb101e0e840a18494804303dc092802103321f6a092c8130c3e206a010c0f7027e13fc01040f7873611dc04f80f708a2224409284a90f09049602a817f04aa05e448987f502cd03de04f8125067e2a6440340ad815a1dac3b9841301ee1dd40c38c3701d71dcc3ba84750ed6027c3bc8bed165a141c25584e301d61af207bc0a70ee216fc2f9846511e62b0c3bb84df0ef103ae45e8680815b16fc08582d704d207ec0d180eb0fb605043f087dd015a09544ad878481d707ec0d1813f013e042c07b80ad1122095c10380eb102619ac41041a38be627c423b85e117de177c22f854f063d066612a81990fba1f4c559419988a22ff43c241458eea061c45c402180aa05e40cc89cf0616084c33b867b0cfe22f432086590d8a213c08b8b1703ee00840d1817f1526297407683b30c42203c0a28494833309545f8861f102505fe3bc88130f26015420980ed02f228144a9416788ca17cc18586770cf622f432085ed022e11bc06184a3093e262c1c480a50781053e053880481ef04940538771100603dc4024141814e1f62092c0a7101103de23a81870da103ae09f8bed04ae2d4c0c389dd0da102b615a8a950c2a0aec558819d184501b601b806d004e00dc16f813d021603dc0564071878a16fc137887909560d0413b846500e102b601b82df027a0b5c056406d8b8e0afc075806c81ef0b8c16d80eb174603dc45585f312b2029c1fd83c50f1503de17180eb05ae129a056c09f0b7e0b8c16d80eb04d2129c04c82cf0be617c42d7823508f2081c27384e90a7608e201bc037015a1e5407b83eb18762e6c17188971212009a089c55309a503de01b80ad0f2a20544838026815b00dc41580ad03760ac4133828b051e18d42d4880b01be035c35c40ad806e009c056813d0ef62a4433d86410cee22f407b8113078a0b7c3f18055021605e416c85ed08de0cac1fd8c4d01c62dc45704113806e20ac056813d0fc6009c3bd80550ff61cf43e68815013e104c16f8249024a2a4207bc037015a04f4013877b0fc612fc40540ad806e1dec05680f7004e00dc3f1826f0282044c40e8425004e05e401b87cf0cee22f41e287e300aa2fd45b24141806e1f8c01388150826027c02a882b0ff61cf43e682490f9e049633b86790cf622f449b86ff0c8219642f685eb08f6156c086824902f2032c500811701ce182c09285c908b6051434c8531044d04962a485430d3104360d7819903de13b446685b881ef00dc64340ad806e1dec07b82e505ce0b6c13780370fc6009c02a829510561fec124810d103a061c21283dd140219dc33d867f117a190432c86c50c8e030c056812507d60f140198abb15d616e4222875307d104963f187fb0e7a1f3440a809f08ea07a458c8b2d1046156c41384ab1291043601b826f021a044e1e2811302ea04662e0876882270f14528816703b9043612480370fc6009c40a8413013e0b9416d826f00aa1fec39e817914020c3407186770cf61a9c36586410cb2043426a84ab02820abc27684ff0382138c41381ef0ade2de44c483c70ea504363f188230b720cd40a740f7806e1f8c013880b167e1dea063c4bd181500de013803701ee207c0c380c7021a04f416f811302321e5c053880d078a087c45b41198572080208ac0a71019043640f8187021a19343cb80a705c620341e289fa821b1f9440f8425102e04340818796821b207c40b8475013e1f9415c8bbf04de209447f833508ea10940c382db054e0aa40e080e307ee1abc35586a70c3218b435e811509260d2426e40c7806e03dc013877d021a046409e82df018e1e5c053880d078a087c55c40c785be1f9440f8187060e19ec32086470186031a08cc77d103e1f9408581190f2e029c171880d078a2dd4199834103d6141c255882904d205fc2d14119903e1f9413781190a0e12ac092880d078a16c42d185fd02ff17042e18593172104960c389fe8233029c13b880c821b009c01b80f7103e043409e811398820b7c47e410d814e203440f8817013e1f9402a8425030e043441285070956139c0e0817f0f2e0b8c0768664821b205c23a87e500aa10940c387410fa21ffc19a84f9176a19ac0f181cd10521e5c1d083a30762156c2b3851904de23fc0c382db16d210ac23885930d5e163c30c865d04862aea07bc037004e042c053880d01ee14841ba879705c604641e285b1021a0d04255897d022607d208cc03701ee009c40b852106ea241c3cb40f7806e029c40680270efa04643cb82e3024a0f141cd882916a6209425588f301ee07d609e81c5843e242a07bc26901ed04963cb877d0fca027c40b866b104a141c25585630249046601b80a7101a1f94013839b1052071409e826f023207d41a084ab01ee23ca0fac3c512ee07742318a57170e1da20eec0d100e104663f28119102d071612a82df15320c14412867b0cfa) (ReplayFast.packedGroup 6 0x16742568175106d020e16f813d04de0084415800100ae1cfc013817900661dec124830d0cf219f437f862f00ce209c023c3bb0a362a24041804702e9020e539883706860f24626897e80cf15142e48445106e16741e48c4d12fe253c46b882280670c9c29181bb099e2c7c2cb803280bb096462688570d71015e643802180422cec0004033895e308a010c00100ae009c0858033004201745ba833d078a212c0338a7d136a29cc1fe82870baa035c1b1405d95360002010c02100660004033805d01ce009c12085c7014e02b4402878b17ba144c171825504f619dc42c88bd02b10086000805d0042009c08582b5152a185453c802b01c20ad4007841680e312841f0832312d9019e019800100ae009c085806700e22dd419e83c5140626d419383fd0bfa037c06b828711ca0c52038c0270002015c0198067014e1dc4038880480670004010805700660f14425851f14fa26d4539811f092e020c1438be28067029c013810b000200cc02b87711012024c4038513110e2a32049cb5315361e2a033c2b51405015e000805d0042009c085805700ce144c53c897f09560a1c498803f021102262ce84b303d9019e013810b0002008402e83430a3e0c9c1b0835d0072028408f80df00cd0176013810b00ba029c40187710f160b8c07680890f5a05f40a74089814e1e2c3b880270002042c019822c80bb008400080270216015e54a82b504ce1854558819d00ae29e40f04057856a099c558808904762abc458402180022cec000805d00ae0084013810b05ae04f416f80c7019621b433b8859117a024c1e28b75067a17b42f5846f07f6038c4a987910ac21e4c073c5f11241024e0658021004e042c02b819105ae171c00082410126176449088b3015b029c05640cb818e015c16b813d05be0084013810b0322000402e85c7110e23e42ec809314a20d5443b846f11fd031e01080270216015c0c882d7027a000402e85c70eea031c2d885b70bb20a144fe88a0818f14942898c5f10310316481813c80bb015c000805d0a3e16c42eb85d90b890276128877880bb00840a7802700ae0b5c09e8903014e200a02bc0011676015c010800100ba207c4148115064e031c00083270a3e009c08588171206222c09e879704de26d406283430956226c4c28593170e21fa02ec00100ba0c9c04e80c794fa0f1414283e4813b000402e851f00ae009c085809d1536031c49080c5007e16dc1a182850211031e3c9888b102503161938a8906c20ef42c3806711262f4a04ec0010a3e00840138775101e221c3c7824905c6111a02ec0a70ee20084402800100ba29f401382b500e31e2c171886d11fe19dc237848b127a201a02ec021004e042c3d680a71006201423a888b030e23fc3c582db116221bc071866080af000401085790bfa26d2010c0210002015c1418a7c80af147c58f828514f900de1fc881680430004013810b1536029c01080338a061012010c23d16761dc2000c001004200dc013805700ba00cc03883c501361e5417181bb03ea16fc1348c5b05220e7c1ef83aa8067008402e8057103a009c00083eb0fc61fec3e680370ef601c404e813d05be00ca04ec3c50b7e09a462d8119073d017601380210fc6015c40e8425030e00dc00083eb0ff61f3416b8161027a01c41e28ae70cee19ec42c88bd0c8200cc3bd805d0f2a2fac4a985ed0bd60704071846f0ab622b41a0840080672b9c33b866f013a19ec32088590cfe10940c3805504922e24065899d140203145268032813b04cc165403394aa00ca038c02100ae007c405405d8562192c06180df01ae044435c80e31299015e01b800107d6008439f80270216015c0ca88270046202c5cd846503da0f842e58049095e26241cc84810dd622ac1fd4057804200dc16b813d02c200041f5873f004e242433b805d10162e6c23281ed009212bc1cc805680bb008401b82d7027a1f8c0138023097e01744134057843e1e52000c057027a008440a80010c3e2072000c027004200dc0bc8057027a0b7c04f8815060e19dc45e80010ef60fe40b880c68003015c09e82df0042009c0bc83070cee22f42f5855b0cf6196432080370fc62054209809f0e7a1f3402a82491592032c0868b65022e27ac40580e701861194000865500e2209c0b785990b76277a038ca7711a213fc0e8405780421f8c0138815082600dc2df8071103a015c40580eb18b61114013818708ea123c3648851061a092404e877a81d70b5c01b40c78f2a209c5df814880e3008401b85bf0fc6009c40a841304d20b5c0ca882701e2202c23285e31716094409c8c4d019e0a440618179061a01c433d8ad70ef50276013809b02061e5204dc2670562031a038c021102a009c15886e70f29008658d802080db09444894021804200dc04d80a70ee203ac1e2806d004e042c03880f7027a07143b1409b804200dc04e8c37004e01b408580eb00e204f407b8b750682141c255818310da19dc33d867d07021964317878501361e4a07bc2b502022a8c1a0407181d60f1403888cf16ea12ac1a040eb8be60c045dd8465050a01242f0409d80da00dc04e85190be215440fd8acb10ca0b5c141813d154a029c3c5883b100d0276013803701d601b404e80f7027a12fc404880504aa13fc1d781eb030e09941998561067e201a07bc05505ae09a40538809100a)) (q (ReplayFast.packedGroup 6 0xa3a0d7c0211046022c40c81a3104a2eec408841503621bdc42881ae8363008441185ad09da02546258b1f143506be0bc8abf0f520b5c28689ab0eed068e01085a51045022e010882318e6122400c875b030e007c403826703461ddc0d780d707921e24408861f0f520b5c2df82910362022c22284c88363102c36441af8042208c244810d0346007c40380190eb6061c3bb80211046312c44682491042276c2a884ed1272286a0d1c489003e201c158809501be035c35686351289003e1598267001e03e455382a883431bb42d6419d83322092086c819003204320ccc427082a10a440c881111921f7a0cac0650a2e08120c8c4ab135d063603282b701fe2c944a685fb0255060e291885682ff06bc0d8869482370cbc0df811b09a104ce16582c9026604d452f401b80361d6a0bec007036e2be2022c0450a460d644be81b50629059e12885ad0dde160a0a2c37d002600240088313062e0f82089c27f0161041e176821e8133170411f401b804e058400d87150b4a1d8423284ab009202f404c87b2817b0f142d1826b03d90266084817d12fd006e04c875902c202f4041876105ae1d2430f82df0eae2b9c19e8677003621da05ec0270126058404c80270b5612ac28483270e0e2e042ab854f0bfe298c0ac85e08133020c3b0810702c2009c2d580990226316c4f985cb0b7a0a1c4c480bc822705841418285028902660418761004e1e0c3a7875902261d1c04c816705ae1d2457386770cf609f425585ad09da0e020b3c10702c212f40b3826b01d21b1c45d83e882cf059c0b0417d836e03a2089c16104ce12ac0898167851a250407441138302058401382d70e920b7c30f83070eae19ec1e2827d0b4616b40b384fb0eb9041e01387830eb2020c22281610e9e1d840ac818102261d2416f890f08ea1d5c1e28a0b04da09ac36380e9020d044e3b0826905ae06042dd84b102c2009c2d586f90eba15342b7853d042e03a41468c2102260b120aac2f1059605542f641678b2e16fc53185d30e9226143a7816709da146428e875f0e8a05c4579417594d616b20b8c41d00921d520b3ca630b2e16ec2de806b02c3015c3aa414989f6276a0a2c145029102f61d58159017a316c2ab8a6282b31184608414f896e1bda010c5ab0041052638a81070d8e09b41e4829103da118423485d3029d05160db826b095e0a440a285db07b2174c2d14145836e0f8c1e3814515f60eac2ab8642828b0f8c1e383c50b3209ac0db829105ae1d2414784af064e26242a782590bba13b42d7875f0f6616b437b8851028a1d1c1628831139a1d72089c10704ce025401387450e2a1b1c1e48113029211941f383270e9e14042d686f710a22a443a482d717820a42083c1bf065e0eac4c086430aae11a408384d08293099c01385ab079205243a485bf05ae316c09c8469029f1da432141498eb20b7c0a28677117a17b4559846f06561d5a0a2c2df012a1f3c3a2409584ce0ac404a41138792044c23281ec82870bbc164822b0bd504fe2cb84ad043a086411b82d0824b16fc2f041198b82058a08ac46507c1044e3c487ba821f06fc0db8316813b092404e410d884e1d6a081c97f036e06fc18a40bb8f76205405d875e820306740d082a681ef063400c40f1874a0ecc36c40eb85ba26c2066c3c7016102ee207881c80d72624035407b8a3a0812012c26f05a201ec05d80248197100439840c784ce098c1588718818b21142ab889a81630df400880b0815b06fc14840a78f361332051c3250225028601380938b4a1d82041c5a5004d019e00580030d8d015e2d380268087099c15989b6804f015c0008021064e020c3ca82e3004e011c0338461073e2e2c25683ab12d205e438381ad0ef60c1c28d85090cf6209c41186590085019e02b80010042011c539881501362074049806681370084041879505c61aec013406780ce20dc2f183c71715024e02b802101061e5402382d7027a0b8c01383d3157e19dc42c88bd12a626c42f680e3102a2e6c50640838042009c000804700ae024c40e818707a6099c041809b0ef60924186867f0d8a02842228469073e022c1ce8b9b0ed1028601080270002011c02b8093103a29cc62d88150b7e0312041c0010042011c02b8093064e020c2a8851b09a61c1c14484ad073e0fa2049c32708ca024c41b83c9078e2e2c62684d08117103c441408380422074413804704a2009c0bc829500ae0f4c000834505ae020c09e89130115020e023802102c20b5c1848aab0279019e232859912ca0e7202ec5bf05ae178a02bc047004200041a280271016008c41385510a36015c3ca82e3003e17d41dd85950b16090c1198179060619dc42c825902e21dec0ef89b110c20e0a02bc0211016007c02380010042202c01188270a3615442fa87b509960c6c62b802f032a0eec2ca858b0466090c01380cd02f2058412c817105ae0a0c181825f0cf201fc05186a305fe0bf440a82cd0812271a023c021004e015c1e98047103a01743ca888b102a2e6c087405d804e0084000873f00ae099c019877b064e20ac023881d04920f7433c867d0dfe18bc03388270a3611542e4853f00ba035c5e940478042020c3ca800100ae011c413882b04a225d433c867d0dfe18bc03340838042000402b873f04ce00cc041877b008e209c0ff882312fe042406b8c4c8127) (ReplayFast.packedGroup 6 0x153c256867b0bbe09f42ff816f0fba0bd62808994815b036405641e18aa20782031c2b304ce018a00cc01905ee1d6402b8805103e0bd417e85b514e61f743c182fa85fb1d6402b880503760bdc40f83ab0a9e0c9c0c8878309de2c0a17ac1bb05ee1d642d580bb05ea13b458142f58b561d6402b880505ea02ec4a787dd05f713ec58142f5903e167425684af05e90bde02b8805103e206c0dd8c210a3a05dc179859d05eb16d40f642f3895e3082038c5b500e10bc63ba84f7064e077201fc5bb007e064c29e413394b204ca177c12705dd073e5f58953039e039456c42ef84e2168a0c6c18d00762c920abc1570bd90b3606e89fc85830f142d1410f88d2118457740038006043a05ec0030179054e0018152808b000c0224089800602220f6c00303d904260018108823f000c08f42bf80062ea215dc0030df50ae60018c22856b000c5d342af80062e72156c00316410aae00188ec854f000c18942a180060c6214fc00306ed0a760018378852b000c18b428d80061c82141c00306d908be0018924811f000c04741df845e077a132c19f00f9022e00182630d8e0db41bb837900320a0c045426380060db41bb83790216020c367802114c204541328262850f214460c42658006099437b8851062e0c641b6837706f22afc4678a42824b0b5c0924283891209ee2da814484c7098c2d64277849a15fa132c5a50d9d098e00184ed06260ddc18c85a50d9e133c2658bcd09fa016208ac0030d8e0c4c18b84210f7e0454378400f89aa003a019c46d006506460c88032832b06540194103820600ca062c0c50065095e1c0803281130224019424392f200ca120ca67006508fe5df803282130424019415f82be00ca11ec44f006503d607a80328477311c0194239972a00ca116ca0b006508ae6128032843b22b4019421390e200ca107c8af006508265ff8032840f1e940194201854200ca02fc05f006507fe2d9803283f72e3c01941f589aa15da0f7ca3f006507ae547803283d3226c01941e596fa00ca0f1cb7f006507864eb803283bb2e0401941db962600ca0ecc9d500650756583803283a32c3c01941cd951a00ca0e2c4d5143506f64b88032836725fc01941af92ba00ca0d4c9930065068e4168032833f0754019419d83b600ca0cdc33d006506662b98032832715bc0194127896600ca086c1d90065032e2858032818f1424019408789aa0792042c4eb006501f6274803280f71394019406789ce00ca01fc4b1006500f62558032807713541a040398a0a00ca006c4d50a55000e001802680171bdc42888dc8007021c042807d007200ec2d285a70e8624a401e800b0b5a000c06e807b024e11940c9400b80fa021c04285a7125200fc01c84ed128616943a18725143213ec27a873b01ea1ce2001c00d00ce01f404380850b4e24a42d287430006002c3df87c308522324392407b80fa021c04285a7125203744fe86110e621044392403d8dda22f442c80c7007a00e400582e30bd6156c065810d0066263c53b871900b201ec39d410d807e00f451940cb917a031c17185eb0ab600fc01e80cb14661ce2065c8bd018e17b423788590b4a1d0c01f800d0076002c4c78a770e32016439d82bd139a019c2ce89b10195031e06382c70e3a021c042803d00760bfc13382ae818f1c74043808500fa2844063803b010e021403e803f00ae237c49440c7807600f4006800b000609bc157802705b6021c042807d0e62020c3a1810d00ce1f0c02b892902f2031c49d873b033211142328aa90dc506662a8805c821b00ec01e8b268117015c378406980b606f2019c1af021a068c41282d700d2008441187910332049404588190bea20841718251060a19ec13e81c5006606743ad408b830204340d18825033201742ab81a3104a04340cc805d0336022c2df82690225022e0d18825021a066402e82d70b7e01a43c88021104609a406e80df01ae1d6c356819f059e0b6c18386770cf6216413e808b0eee0a640d981c10d25067e06e875b01be035c35681a3104a04340cc805d0352067c2a88021104620844f084ed129e288a0ccc10d034620942df82d704d2118423489610332037c06b8163042e1ab20cdc1a30a9e20920ccc10d04d2068c41282d7052206ec0d18825021a2544232802100d20064162410d821a009a0b7c51b0e0d04363d4810d103206bc2d288250b5607143ad8199033616b4019c4650e7201240b7882109fa288c3bb88370b4200ca0e2c46501ba21d40b683e307d2012413f86ad0b420c9c0b7898904ba14ac2a7825883371bdc42880690f220b74484410d8912043403487910f52169441282dd0fe61f1439b8ae70b4e19dc33d880710b219bc13e829b053216b407181c109da0b24165820b033604c409a8137038a312c0e682110d261ab400b832f01be1a541d5898106fe25820e6c59f04d6133c19786ac838b09b449a41b1849a1a5a045c4270aa2208427e85ac80d300844118c7300ae201c03480d70792022c474881880d301a40d7c057100d01a6010882304ce1ce40d780c301be0374356875b02f206c415881b303a600cc3ad87df00d210a42768645132a038c37b82ad10a2186416d85288363008441181af01ba1d6c06f86ad0eee312c257889f0cf609f40d885a5033b06742d641b189da253c50d41af84ce06bc3ad82b31896)))) (q (q (ReplayFast.packedGroup 6 0x17ac2f6855b08de090440183ed05361e2c159806303a201ec37881c115d21442114c35b068a026a10fc21f18d200041a0823c843f00e41a785a5101a00041a080c5043d082627684f709fa140440487d9007a2614104834f18d2087e000834115860cf41ad831e841313dc01e85010fb213f4404898509da1694406855118ae07a412c8153034a1e8c16f8a910cee22f400e85eb03e7200c2ad81ee834b0b5c02e813906d905f6257817c826706dc18a40bd887e0d9a044c1771671014e1e38357106d013613385a280570c9c19a89810021006604480bc801f092416f8a91157a19dc33c855f0aca22f449b85ed149208a403b8a348003006400781b70001003e0df8018800316ec2de809b050600640d6802b0b7e165c013804903ce000427b80570f4609245488a830cee19ec40488590cb226140d381f90fb21e2c02a800f02c101260dd80570ee1000602485bb0b7a026c0ec8027003206b401585bf00ae1cac3dc87a30fb20b7c2808249152219dc33d866f0cb207e4029804d000204ca0bfc00102fd06860008604831f000447d418d8002181a04bc001012d062e000860c82e30004526415b8002279a0a6c23f021a271404f413b821a0872052c4fb0ed5012601585bd0b76155c5788023063d0066013802b0b36165c024855709a2133419284ed014a0a3c00c89cd057a015c0b08809161a2c0a00cc59b014a0a3c02485970aae13441c5892f0b9e13342768325071200ac2de85bf0b3204ec159814d00ae1e8c3b887d90f162a441248677168e22f400c846f1209053602b87a30ee21f643c58a9104920b7c33b8b47043e062c24383628277015c0738770814b02942cb80490aae00ac2df80570f461dc44e6819110120bfc54140e78eaa2c3445140a580ae01242cb855709a20e2c0158389064a133427680a50b7e0a142f287a305be05d42df802b0fb21e8c2cc8b0d084605c420889550566200c12a878b0ff2041c33b40a58b7e166c14585cf00ae1e8c3ec82df04922a445a38677117a17b42378362809316f42dd809a805716f42dd8597131202940158469009100ae2dd85bd131200ac0088013011500ae2de85bb0b3200ac004846907cd02962688557013700440098009011501c60dd851080db00f40dd80cb0999007e063801f064e06cc084836106ba06ec0df80dd178d011e063803d0e0d000600087ff0b4a011c000c02701ce00041a1830080030c04073809b014a0d7c1a5806d15aa1fdc00083c514a20dbc18d875100e21f5427a813a80e301c418c854d0bb904ee1c98391132a10a418b40a581ce01b456a87f7013600041b28363014a0d3c01d83ff02b60c041e283e301ba063a036c00109de039c04d80230fce0f141a183e303da03743a8806d062209543b6894505621e1c18182e3029901b600080e70136008c3f38343078a0f8c06e875102f20b5c036879e81cf009c073813b0dea1b14185413b8276039c000809b0b5a169c27a87e714e61f5209dc0e70002111424685a70d821f9c13e846908c216b419084ed09ea12b419a87d481cf039c04d8001072a0e4420c84270fce1d4406e818d057a27f43c38951030211143cf849111c63062073c09b004e039c2118419084e1f543f387290ea1039e3b6802701ce0e541cb85ad06261bb2073c00109ee13e427987fb0faa039c3fb409b834204ec04d87ea834304ec3f5840d034a1af4185413b8fd6009c10481a103e604ea0d0c34300022b5427781a1082210543ea8751045b037430841a1834a0682104c5a70fcd07ce0008395072e0b5c180879f06860b7c2f787110c7221443ea861101ba2afc3a8413b80020e5409d87d50c722b3a0d2c39507262eca081c2550cb5000601e80010b7a040c0df81b70c760a7a081c1a50eda040c3ea81e10fee13fc10441a582061f540dd80f503221fdc29f8027072a0e5c1c884fb0af9000601e80010eda032c0dd84cf03220e342a783208003040c0f9809f0faa000428082090fee07740f0802f036e022c0d2826d079a08b20f9c1030faa00040f987f709f60826128831083e7077401c8243034b26241804103818e040a093c0dd0211040e081805702121f9a081c0570fce037c06b808b0206049c1ca820900ce1e1c0e081a50c6607cc3cf436f81ba27f413f8367068504ee18c83430bc101ae1b7806a804b04ec012436d891211aa1b5c4890bfd0da624483be86cf12242424019894a00621b2c4a300310d8e24f80188317062c00c435f890200621adc45f00310d6624e801886af117400c4355893600621a7c3bb00310d3624c80188697120c00c4349892e00621a3c46300310d1623380188687119400c43418bea006219fc38f14510cf60c9897a866b153c38343238aae0762190c0130022002433a43198b3216ec2de8070862f07f41a54313917a17a2185c18115b50c0e171884e8603015c3f342ff84a2202212bc2ed04ad08be193822e85fb066c56842f784ce0ac414742f18ab6021200cc0190042169440e42a18a4626a205dc4af054102de01e85a2803f040c06b81088033009c00c87750b56207c05b801f0eb2201417b87a705be2a4433b867b0cde22f413e85eb0ab60bf42da82f50fba29cc05d85ad0f8e0bc440d42fd85be16ec2a784ad0a7a082c16442f7803e201400c80b70eb21dd42d5881f0b7e0b5c62d85b5113e) (q (ReplayFast.packedGroup 6 0x100204cc09917f101fe1e282fd04fe01fa042c539010901460b280bc8097012c028815a82d70f1c1af83fb11561eda0b4c0030521057600085e0825b000405b407f878a01fa084c271128d03f61e283c904ce0ac415a828f01ba23dc15c40d9868607b40ed83e8816712bc059407f8336068c43b816906cd01a62ab854f0021019606e81090fb5018601380fd0566099c15482f900c203f4159826700ca036406e80690516015c378800b0ee21e8c11c84af1532015c404820905b209244aa8c57168e07ba034c0dd0512015c0d2406582ba03f4159812880c30acc07e826701a604a403f87ca808707d415b804300d20182021c04303ea03fc15b82a30c5626f2030c04303ea03fc15b812d1726019403089bd132e075c086808f02d600ec51b4043808607d604a80dd03e7015c40141ef80ae1f620f4c3c90529076e1e48329052901ee0e084ed0ab6135c03d41cd868621d20e1c03d019625f4132829e835f00040ca836b0bc106562a885e2831b035c06f828281ef063435a40f184da2cba05cc29b053203940e1860080f700f403d40b38a46253a053c2dd11e9025e27a8994810f06ec0bb406981fe03dc3e5405b83760af4003805b00d2018c102825b010d01c615e8070801f0d0c2ee400b83fe009c0058809001e13bc00080970eaa02e416b823b014e178204bc0970016202417f800f0166069204bc00b05fe025c29f88090a8a203400085df001e02ce16b80b2812f009c634809705ae02e600582ff1012003c059ca830f45025e0058027001e202427780970f160acc3aa85a5101a00042f085df014f153c4f08312812f009c63480270016202417f800f09de1cac3dc80010bc22fbc2ef854f06260c7c2158a8713c2060433e87550c5e04142ae877105c22182007c02718d2002c4048027001e1f64059803d032a1dc404b834506b602e418f867b0a9e09f405382f501e1025e00080270016202427d872b0f72178416b80970f450656000800b001e02cc01e81bb0196057c0c88a5b018a153c016831f012a0d6c3c582ff0bc20b8c16b83050f4603ae12b8676801f02cc01e80270016031c0078771037606540c8875518d200042a782ff045205e42f0830d05ae19dc3d188bd05be17ac2ad813b03de1e2c5fe8802801f009c005880909fa093406380b3001e14fc2a281d903aa20340d6823b0f4603ac16f867b04861f1c32c841503e2200c0e081a8801f02cc041880d0646003c37b885101730004075854f063e0d6c2f082d7017103ae11d80b995221e8a007c02701062034191800b101213f40f380c701661cac3dc85ad01720d6c18f854f0476075412c81e90f4606b40a9800f1006076c0e640b986460004013800b101213f412680c7016600f42f082d70f460b7c1218abd082a07ca059c0b9004e002c40480b30ee213f4126803d0b56053c5a388030fb2066c06381ea81730dc41bd8083101a00042a7836d0bb902ce013800b101207d427d87d9035e31a40dd8303051e06543aa803d0542000406787a301c21ff405c80b30cee01340d188590f1603ac40141af804e002c40481f509f61f640ca875503760c0c0c8803d0196133c1c682b10f160bfc2d2880d0002153c18f8a870cee19ec42c86410462178416b87a305ba03ac14c829b1006070407181ae84631e2c3aa85db086a0a4417e80c31372200a0fac80903ea1f640ca89e10ea907d60dd81910a7e0ebc2118166834b25040d241a785ba20ea0d2c93305861bc20a7c2d513b500ce2a8823a80170694005851b029e1e8c041880d060200cc3b88049139a05dc269833f11de08a418f83530c3e28844014033829e1e8c16f800b0a36009c0d2803303ce082454886770cf6216445e827d034e17ac2d6878b0ab6162c2c68c05069e097c118830a829f069411d81fe8017009c0d280330fb200ec005877103ea053c3d18c690477000416b85de829f009c27a814f152211bc33b867b10b209f40d385ad0f16104451b880283eb002c3b8802700661f6427a80e7004d002e01380330fb213d40d281bb0a3a134c0bb84cd03ea167c1c48331005a173404a87550f16002c4ca41ff81062032019c033034b020c2a8880c832b00f40dd82bd05420654288819f0de100ce0ff8755062e00cc405803d130a00e426681e904b206ec0a9821f010620341808001034a1e8c1b6861f079e200c026823a862f009c01e8039062e07a4053838b01060c0218bc55118d107fe18b80f5101a07fc2d2880a862f1dc41248027043e082408583c30c450c4e1ad8345063d0c460e0833301090c2e2d583c305aa010c40143038b3e09b413582a10de10c06406828580022b0a0a7c2df1539047620a880281e31d5406387d904aa03c40a7899a81e3031c3ec800104121cac3dc80970f4609a416b80ad01e20d1411483310a9e0eac2ef81b70692022c0698c1b0f160b8c3e38411144a200a078c2d704d202b406387d900ba172c2ab84c5063e033c14882b3023a1e2c17187c70822200c1af87d6812f095416f8a910cee19f43e3866f117a18bc20885eb0bda157c0aa82cb085e03c423f85830d66151c04b4243800200f410f880904aa082439587b904861f64053853f0a9e08a418f85e108560c1416b86770cfa1e8c33788bd0c5e160c0aa80f0848700f43aa880904aa0c1433b867b10b222f432c827d0b5a) (ReplayFast.packedGroup 6 0x662138b0d02161ecc000834301b21f8400c817905c6236a08ec3471305044e06b80df0d610406210811c81b30d04142834300ae002a011c78b00461e4a046c027011a31ba04ec0f90255023602b8771026206bc1a181eb011a1d8c0d781310242015c3b8816302261dac04e84ef003d027602b8771024204c40d7808d0ec6044c3b58163013a2c0c2d687450dee03741598851183e036418282db0201044e0b1826709f62c0c3a280dd039a0acc0c7408d8262015c3b881af0686048404680dd0e8a05e40898163013a2c0c4f584fb0ee629cc3b5411380ae1dc409881af068607aa046c34316a2080c1f4808d0682003c4228112811b058c418867b04fa1844046876a835f0b1c16c41318242015c3b8861f05be16943b98ae70efa0f1433b867b10b219bc45e827d156a17ac2d6846f059604c4000807b0dd62fac3b182670ed205cc04d80e908d227f2090c0570ee204842138423081a1d143b587290ee5068e1e28bc4824304843be80570ee20d0c0d18773082210543b5822d0e89068e02b877102421df41a183c5059a1d1421488370ed504861638120831f0164147415d8746063a022c3270cc60112086c23f0196043401e820f12fa0572089c54d0225066e218876082e709ac4a3416b875e108c1a840e981ba035c06f826301d1059e1e281a282c701f43bc416180260044004815984c61b1a053c785014e1f6a04bc5bf059d013e027824a80fb01f43ae809702b220a416b816082b300842b4407d8042209c03e85a5105101f604b85bf00420b5c02b880902b205e4158879305c6058c1b5807d0686042c1838677179a2d140b5881282c7025c16b85bf024a177c2a7810e82b3025c02b880905ae0562059c1bb0555025e0f781bb012e1eac059879305620bdc0e381d3095e1872059c2df0042209c3368c19102619dc33d8859117a09f414c85ed0bd611bc03d85ad084e1e6412e875c812f1eac04b82df02c21d7402b81791212202433b815905621e4c05380b282b3251425e81c702b1058615e870302c1025e3d58097057a0ac43ae879300ae058c404409783de059c04b875c82cf037415f83e306860b6204bc7ab012e1e4c0b1c2dd02f2242405386770167041c40940978042209c3d582df121219ec13e8095038e0a2411580b3012e1f820b0c945126600520acc1b90525055e15383e4829306dc0a940fd8b4e108c20680fc826f15844aa40bd8ac202f2099c59d13b208ba05ec2e3017903f62d288170fca1ca440640bd931e13dc334862d1081028629f8276812709ac5f2408190b222f45f585eb03820bc2036c1bf018e26a200dc01b01021d2416f801d15ce2154049401b8036020c3b0801d026602f4036409381061d8400e801b004e16ac0b085ad09da04cc0d7806d010e0562040c0830ec20b5c0b0809301020522049c0830ec20b5c13485bf02c20174230815901260a440dd801d01061d8400d806c812709a406b80e9042e058a040c0270b5600741b580830aa21d8200ec027012600040b0834301421d7400d80270e261d2c00e853f0a9e155c04d825108560f1c029874f09f6020401e804d0e8e0b8c2d68167157a1bb41d283b310b222f45b381570535020600d80270ac215fc44086e0803b05841a180a10eba006c01387130e9601743a482df04a21f1c00e87450e221c340dd88510ce618bc0c8830901020b2c164856109de05cc09b8211041a160455e8385031d02861a08ac28037028400d875d004e058407e819b03d70d04142419b907a108c52883270e9d03f61a18159107a108c1e2874f01fa03a45e240fd8a9a12d40b7401b804e024c00d816103361d2416f8a770e2221440008a990e8a03f4418874681fb025407e810901d1066e2df8027003613bc2bc816102660d0c12882d7033603cc3a382e316dd066e13783430b7e13bc03e85cb0a7e155c5b7809b05b607ac16887b3007610fc43b415d878a0f240f4809f03f602ca099c133004e1d740b0874501420004036801b107a108c5a98a99078a1d3c3a38749106e09bc3b481588267009c04980270b560dac0b08149026620f421183c50e9e20dc0ac85db12d105260ae819b02b104ce3ae8181004e058416b81bb0e92094448981b302921d3a05ec55102c20b5c0dd82f30e9203a416f82f7003a1d1c143871080db1d140368551026501b6013875d0302223200ec0270bd600040b0801d001e0d043ae85610f8e01b43a2401d8bda11bc0b0801d0eae0f1409981bb032229dc3ae8c210a3a0bcc25684d301d2262419382f70dd600ec05e413382c2009c3a2824913b613dc28080470e9d01f61a185e280cf020c0e4806707d6009c28084ed038204cc45387e5013e01f40c9866d06820532099c1c900ce009c27e84ed026620a40f681ef80ae20220f6c03d0e0e2f3433680528353015c40641338392019c013866d003e015c10f4067804e13f428084ed03920704175808300ce1f6c40b821303e5019e01e81a900ce1f9400081e103ba00bc0788132829b07741428af5029907ae1e3883683b7004c004801106290536000823c80bf0534086805e820f0f1408341d798060da2095c129179204aa042c2670b3a0f141e483c7000613342688989064e0cbc14e809f001a06740428692819b0004063803d03d62b9406680b6833716ec5564165884a108c3af40bd9156))) (q (q (ReplayFast.packedGroup 6 0x154380855b062207da04ec72700ad025e01c801d04ae2e1c3d7402584d2015c3d7801712a62fac174802502b502460638b4303c9023e01e80d10581022e09887e0810f1ebc42c82ed020e066a03dc7710e8a0234203876280df01bc0a5407984d60a9a03bc0f913a500261a3800880eb16f4366405784da285a012c0ed01c61f4414b81c9004a1a1440b8167067627e43f240078216015c003826b04da056407485a1065e0f92033c05500ce07f417a406d902e0244447406b89f61f9427e877d09de06a40dd81b280d32b9c18280d904a2058a025c86d05c622d40134045818603a408b8111032e012a014c00b0af203740958115023a01ac0228029036e010a014c0d9001603743f2802110560044059806b008a1df40db86cf005206bc00284110b5a30c43cb402981b2205c034834d00160f1406e812f02520f9407d8029054e06dc035406981b2002c40b83c507f603ec06e806b02920f92009c0110b1a0d542c740118af201a4041811480130d5c06e80090026004414a815680d70374155406986ae002a026c03d0099017e06c8001029a154401c80c50326074a012caa1017100160028024805b00b402f400f8002003a033c4fb02d501862d0816880b7147402d405d8346081a028c03d00d9012628e8086808b037c08d404383d20aba01fc54d007d00662148018808306343a6402f82660112016c043047e0fac04f402581aa0272011c5810afe0ebc2a287e4803b0dc4035400b80ae001e041880d001603640f780070ee200743d185bf05ae09a401281bb0046033c02e82b112be1e2c016867710b222f453b829903820872016c80d003a1e8c16b80070ee2002c082801b004a036417f80c88017009c2d5800b06d615e400e87a3101a001c0168770804b203400e87a305ae001c3b885bf05b60b8c012878a805b06ec16b82690522002c2df81ef12aa154461082f30a3a065419f84d306da00b41468439027d008e0dd800b04520d142ea8041095a0eac266800517cd001e406801d0f460b5c00580270b56008c1b5802f0082172c02e8557063e07bc13480670b7e001c04b82d305b611043e7867d0c5e028409b80b6800f203400e87a305ae09a40178051000e0124049808a80a306941458941037e0562024c72b0f722034013802303de00743d1800b0b560dac017804100ba0b5c2df80f30b96155c18f842b041601243c5800705660382024c25500ce0b8c4ba86770cf219f442c88bd126e18bc5858225044e028403b806f02fe2d9c077829a800f203400e87a30016009c2d5802306d600bc16b80410b9601742ab831f03de09a403381e7000e02b410c801b01ce0b1411b88a3113a2e8c080867d087e080431781370141010613482d704520d6c08c82170de206fc0a3402f901a00743d1800b004e16ac011836b015600140f7825505ae019c0f385bf04c204e403485e304520d141a4835906aa12b403c804101a602d400d802f114606b408080cf06560b12020c0ab04aa00743d18269101a0b5c0338291035a00bc05f88ce805f09a416b85bf0f722e8c16982db041608543e786790cf624dc32c822303f207c40378075008202a4047815105f206843c54023901a03642a8801d0f4616fc16b819502fa09a4011808b00ce009c2d5824913b6053c1e1880301a603ec1e680c100a20fea011c067004e02b41e18c16803b009c2d582c700160b7c406801d06d6008c08581d710da109c3b886770cf6216445e827d156a17ac2d6846f09da01ec00085510092308407a80870532167c27a878b04f20ac404a818301460a2c070809b0bb2110a011c0270b56002c406801d06d6006c01187710092308403882bd05e6167c63a86f08047006c01385ab058e002c406801d06d60b7c0f3806700461e2c159806104ce09240a789db10060c2c5a68996804700040d3818903ba078401e8803005e06dc07886f0803b009c00582df101a255406c81cb003a04ec3e3825515320c1433b88590cde22f455a85eb0ab6055416482cb041610bc07f81a50566008c4a980af03a903fe217846f007a0004005801d01b2175c29e813501fe008c4a981d587da186a07fc03d0002009c1598063009a03fc401841104f207640ea809b0c76000a07fc0ff144a08e4045413b8016255416f837302761dc20e5c80d004e0b1c0eb877108a604ee06c800b12aa0b7c2f581cb0ab6032c01e813b04a2008c075830483af20343d182df0016019c0eb86770cf622f413e8ab50bd626542d6846f0ab609e42138101026e031c12041d7860a21b412a8954823b014c193834f0a362a244b581db00d6167408e41d383ae162a095c3c706ae0f8a08acbcd0b2620a2066c3c70b7a0132033c067004e13f427b850109da00f4041812b022a1f84414806d06460cd4066411580ce020c095802709ee00f408a8047064e06cc0368593036e07a4074804d037310dc1f3411589ee14043f281af03ba04540f0412184de09d2033c0670106009c27e87930a021e1427b879703ba0c9c09041af8a02229c098c0d90fc9019e033885c8257009c090c057041104560178001007a0c9c0db81e9011601341368785058219b43ed400f801e155c2a7827a810316740404019803216943f2410983a60c7200cc10b0f662c341e28427068627f425083e1000200643c282ad02122fe408a835f0885) (ReplayFast.packedGroup 6 0x6ec15e87e5051e1be4222809c803700240008021010620ac27b80fd182d006600a877c802f13d421183390b590056004800102c601c402d81bb004a0af405d818f00f2133a003c10b00030024013801b000205e4003856109de09444f189e1061a10a420a89190cee19e433e82e505ce1b2c45e86490c5e094c01a84d90ba216042bf8337070a150434480f7031610b4217806e800f00240058163049213dc25c85a5084e006420a8829068629cc00a4001801600242bc801b004e000408e8019000e07142d686f710a2020c44f8010800f0024013801b0002047400c80d90af206ec0128083011613d42d686f710a2005c1588006802f006c46e8796800f025408480e88003002400d8027084e020c0038017000200740ca8c630119007600480830036001c00b8551004e061c213844508d211840b084ad0a5a05bc0e285ad182e276c37b86f50e2e1d9c3b58245049e21443628b3d0896057424a40178012009c00d842718c61df2003c009004e001c21385790376009402480170aa20bcc26980e9064e262404a829100ea0b5c3148ae704f219ec27a8880802f00240f38027030e109c3e88017018603a45a187e509ea16b43228b470dee038c12288510c322b9c02282db0f2e088415240178012009c21380950f2e0b8c0254015902e0364409401182c603643be400f87920182004c00b0042009c00780090022099c00a80138002005a008c00100260f1c23082ef025a09cc14f80db0e4d003e0048013003a0d0c06c802302da007c04f802b00220374021812b07c6024c00782d7011a18a43e786770cf609f42d68279027a1044040878c8057004c1a1816d01b2073401e80cb005600c40c881bd02a6132a015c0cb00260dec095829f0386067c0da802a803f004c004834305990076009802d024e007c123801d002209244ed8b47081a0192018c5570a9e026a00ec02d0026007c1238127001200f40ee85510072017c00e832f04b207a401b84610062026a01bc839182e140413c4031807e08d40f1402d80120004009803d078a0b044b380dd01e209ac0ab402b8aea08cc0914009805a0022009c0210025005e2ab854f0161004e0158017002500ae015802d8f9a16943e8402b8026002400bc001007a005c2ab854f04ce0334058401780260056000810d009a0f24042800303c1004e009874b0f9a00b43e8801501b2008c3e487b100320bea00ac0130e961e0401687d1000200f433680410f79004e0138009002a006c06c80230032005c0dd8011058a228c00940178012005400d80230032036400b878505f61e4a00bc009002a008c00b801b003203640158011058a033c5818163102605043d5402b8046006406c81e700fa0bec3ed82e307f219dc03440238686011c02983230a9e051200bc01b000200f40204015801200dc00a801b002e008c0158763009e1e12015c1bf036e0004336802b00621dcc027c501182d00c60df81b7035a000401e82c101e20a0402c8153053a0aec08181dd021d00ae01e868d0fb609b41604017807a031c191807f036e005c33688a901ae00aa00bc11300b9005600d8037036600240f08011004600f400a87630f0a1e4c17a86ef00a100560d981e1002200f433685ad0dda1bdc37a86f310b219bc45e865d0c6218bc00a804f075e00c400b8051875e019c126831b00a1005e000803d0ee60f1407888cf02e61d9434782ed0286296400b81ce809f00f4391876b0fb606c41e288cf0f3a0bb44a981710a4e2c2c072804f030a01cc0bf401583c2000401e8813078a0b040788173002a071c19787270756043a028ca6509a100de0dd80368083001c1604037803600240af80cb007a13342a7898908c2078403e81b3004600041b5812502f600f4581800709f60b04053813c805b00b42d287cc805b171c00440258a3a01f2011c83d00460f1417e81a2804700640b2874e8023229c0b188a7014900260108009010620ac1338011105200943f2802d0efa008c00d80dd00c60acc6408c1f102e06dc20886cf00ee1f1a011c06b00322c0a008c03d007200740118011006e1f9401681e90efa01342808b870f5e2a4433b867b117a09f455a82f50b5a11bc208806c805b0ac40164025808e031c5a1805103d2013402085350ab1004601c8267007a06dc0ce81d10356009404481990022086a01bc32f037e133a011c039007a0c9c0238b4300a2164c36781e901ae06e431d4013811a12f402c4011878e0482004c01101061e5c4158761001220ac4148761003e1df409387e501ba0b8c011812b0f9e19dc3e38411102e0f14083896700260f92011c4230f8d002600f877d024e1f942808a7b0011004e3d780570131002606e812b003e00f401c8089037e06dc021800903c6064c0ef8012803f037401e80cb12fa0af40dd8071099e01e41474011810620ac3cb82e300221df4011801f035e00640ba40118f2e0b8c003803d019606ec0c884cf03660cb400c80111052156403585350b5a0b0401b86ec80231e5c02a81bb03220b8c003810b002205e4183867710b2021c047843080ab06ec01e80cb099e0cb417180070cda205c1608b870f5e03ac4364025807205da011c77d0f2e00f4213866d102e02443f2850100aa0bd437686f70dea1bcc42c865d0c6218bc5298023004a20a404b82c08047093401e87e50046)) (q (ReplayFast.packedGroup 3 0x3640e68343179a0c3c3088899001a133200ac0090002001c2d288290022008401482b310ce230a008c00101ba001c00a85a50021001e01380010012001c2778251002e305c5a3840d003200ec3ed8b25017a1e1200cc001003203743088bc5023e176c1e4800307b1005e0048001002e001c12884ef01ba2d1c3b5801b857a02ca00bc00101ba00bc046811e800f0004004801901ba020c00384f70492305c5a3840d04fe045400b803b0fc209e43ed8033164a1e740d38784802f2f440d18812800f001c0008009003203741e98163002a154403d8bd1002e1daa00cc00101ba0084041882b0302006c3be8019005e) (ReplayFast.packedGroup 2 0x2c01380010012001c01080dd025600442bc8015000a07341a1861107c62d4444c800d0006004c2664005801200440078021000a02f446140058002005406e82b304ce2eb41e48bc50009003e000801501ba001c046800f07c60d0c49f40158002037400d40118002002400380dd0256008400881e7002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h63 h64 h90 h108 h114 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R Z2222 u123 123),Z3319⟩,⟨(R u71 Z321 71),(R u90 Z1322 90),Z2409,Z3619⟩,⟨Z535,(R (R Z1604 u96 96) u127 127),Z2667,Z3875⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 Z1906 37),(R Z2884 u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1088 22),Z2239,Z3382⟩,⟨(R u71 Z367 71),Z1375,(R Z2483 u108 108),Z3707⟩,⟨Z583,Z1730,(R u114 Z2688 114),Z3914⟩,⟨(R u65 Z845 65),Z2011,(R u121 Z2944 121),Z4055⟩⟩,⟨⟨Z141,Z1177,(R u101 Z2320 101),Z3434⟩,⟨Z436,(R u90 Z1436 90),(R u114 Z2577 114),Z3760⟩,⟨(R u14 Z657 14),Z1814,(R u22 Z2757 22),Z3935⟩,⟨Z917,Z2060,(R u121 Z3149 121),Z4089⟩⟩,⟨⟨Z184,(R (R Z1230 u86 86) u96 96),Z2361,Z3528⟩,⟨(R Z488 u78 78),(R u32 Z1559 32),Z2630,Z3828⟩,⟨(R u71 Z742 71),(R Z1868 u108 108),(R u63 Z2811 63),Z3958⟩,⟨Z966,(R (R Z2164 u108 108) u122 122),(R Z3207 u122 122),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z2227,Z3325⟩,⟨(R u71 Z330 71),(R u90 Z1331 90),Z2435,Z3651⟩,⟨Z545,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u114 Z2676 114),Z3881⟩,⟨(R u32 Z778 32),(R u101 Z1932 101),Z2901,Z4040⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u22 Z1102 22) u30 30),Z2243,Z3388⟩,⟨Z386,(R Z1390 u123 123),(R Z2487 u108 108),Z3719⟩,⟨(R Z595 u108 108),Z1753,Z2693,Z3920⟩,⟨(R u65 Z856 65),Z2025,(R u58 (R u57 Z2952 57) 58),Z4060⟩⟩,⟨⟨Z155,(R u32 (R u22 Z1193 22) 32),Z2332,Z3452⟩,⟨(R u14 Z447 14),(R (R (R Z1469 u25 25) u30 30) u61 61),(R u114 Z2586 114),Z3764⟩,⟨(R (R u14 Z675 14) u30 30),Z1837,(R u22 Z2773 22),Z3944⟩,⟨Z926,(R u121 Z2100 121),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4095⟩⟩,⟨⟨Z189,(R u121 (R u90 Z1268 90) 121),Z2372,Z3577⟩,⟨Z499,Z1564,(R Z2645 u123 123),Z3832⟩,⟨(R u71 Z749 71),(R u37 (R Z1888 u5 5) 37),(R u63 Z2821 63),Z3986⟩,⟨Z973,(R (R Z2169 u108 108) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1032 22),Z2231,Z3331⟩,⟨Z334,(R (R u90 Z1339 90) u122 122),(R Z2459 u64 64),Z3660⟩,⟨(R Z569 u28 28),(R u37 (R u1 Z1672 1) 37),Z2680,Z3886⟩,⟨(R (R Z807 u78 78) u96 96),(R u37 (R u7 Z1962 7) 37),Z2909,Z4045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),(R (R Z2299 u41 41) u61 61),Z3397⟩,⟨(R (R Z410 u25 25) u41 41),(R u90 Z1422 90),(R u121 Z2525 121),Z3733⟩,⟨Z599,Z1760,(R u37 Z2716 37),Z3924⟩,⟨(R u22 Z876 22),Z2029,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4079⟩⟩,⟨⟨Z159,(R u32 (R u22 Z1197 22) 32),(R u14 Z2342 14),Z3500⟩,⟨(R u14 Z458 14),Z1496,(R (R u114 Z2592 114) u122 122),Z3791⟩,⟨Z705,Z1844,(R u114 Z2790 114),Z3949⟩,⟨Z943,Z2112,Z3193,Z4099⟩⟩,⟨⟨(R u14 Z262 14),(R u121 Z1276 121),Z2383,Z3591⟩,⟨Z512,(R u63 Z1569 63),Z2653,Z3861⟩,⟨(R u14 Z759 14),(R u101 Z1892 101),Z2836,Z3990⟩,⟨(R Z992 u28 28),(R (R Z2191 u41 41) u59 59),Z3301,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1072 u69 69) u86 86),Z2235,Z3339⟩,⟨(R u7 Z341 7),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2465,Z3670⟩,⟨Z573,(R u101 (R u65 Z1704 65) 101),(R u114 Z2684 114),Z3900⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),(R u101 Z2311 101),Z3427⟩,⟨(R u65 Z422 65),Z1429,(R u114 Z2570 114),Z3756⟩,⟨Z644,Z1788,(R u101 Z2742 101),Z3930⟩,⟨(R u90 Z904 90),Z2051,(R (R Z3104 u108 108) u122 122),Z4085⟩⟩,⟨⟨Z179,(R u32 Z1202 32),(R u14 Z2348 14),Z3510⟩,⟨(R u90 Z480 90),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z2615 u49 49) u59 59),Z3823⟩,⟨Z728,Z1854,(R Z2803 u86 86),Z3953⟩,⟨Z952,Z2148,Z3200,Z4105⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u90 Z1315 90),(R u63 Z2392 63),Z3615⟩,⟨Z522,Z1591,Z2657,Z3866⟩,⟨(R u32 (R u14 Z770 14) 32),(R u101 Z1899 101),Z2859,Z3995⟩,⟨(R Z996 u28 28),(R (R Z2217 u108 108) u123 123),(R (R Z3312 u96 96) u127 127),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,Z2224,Z3321⟩,⟨(R u71 Z322 71),(R u90 Z1325 90),Z2415,Z3620⟩,⟨Z538,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2668 u50 50),Z3877⟩,⟨(R u32 Z775 32),(R u37 Z1907 37),(R Z2885 u64 64),Z4037⟩⟩,⟨⟨⟨Z61,Z4159,Z61,Z61⟩,(R (R u22 Z1097 22) u30 30),Z2240,Z3384⟩,⟨(R u71 Z368 71),Z1378,(R Z2484 u108 108),Z3708⟩,⟨Z586,Z1749,(R u114 Z2689 114),Z3915⟩,⟨(R u65 Z847 65),Z2022,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4056⟩⟩,⟨⟨Z152,Z1182,Z2325,Z3436⟩,⟨Z440,Z1440,(R u114 Z2579 114),Z3761⟩,⟨(R u14 Z659 14),Z1817,(R u22 Z2762 22),Z3936⟩,⟨Z919,Z2061,(R u121 Z3150 121),Z4090⟩⟩,⟨⟨Z185,(R (R Z1232 u86 86) u96 96),Z2366,Z3531⟩,⟨Z493,(R u63 (R u32 Z1560 32) 63),(R Z2641 u123 123),Z3829⟩,⟨(R u71 Z745 71),(R Z1869 u108 108),Z2813,Z3982⟩,⟨Z968,(R (R Z2166 u108 108) u122 122),(R Z3209 u122 122),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2228,Z3327⟩,⟨(R u71 Z331 71),(R (R u90 Z1336 90) u122 122),Z2442,Z3654⟩,⟨Z546,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u114 Z2677 114),Z3883⟩,⟨Z791,(R u101 Z1936 101),Z2906,Z4041⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4165,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),Z2276,Z3390⟩,⟨Z387,(R Z1391 u123 123),(R u121 (R u114 Z2516 114) 121),Z3721⟩,⟨(R Z596 u108 108),(R u114 Z1754 114),Z2698,Z3921⟩,⟨Z859,Z2026,Z3052,Z4061⟩⟩,⟨⟨Z156,(R u22 Z1194 22),(R u14 Z2333 14),Z3454⟩,⟨(R u14 Z451 14),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R u114 Z2588 114) u122 122),Z3784⟩,⟨(R (R u14 Z676 14) u30 30),Z1839,(R u114 Z2780 114),Z3946⟩,⟨Z928,(R u121 Z2102 121),Z3186,Z4096⟩⟩,⟨⟨Z190,(R u121 (R u90 Z1270 90) 121),(R Z2377 u78 78),Z3578⟩,⟨Z500,Z1565,(R Z2646 u123 123),Z3854⟩,⟨(R u71 Z751 71),(R u101 Z1889 101),(R u63 Z2824 63),Z3987⟩,⟨Z976,Z2170,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4143,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),Z2232,Z3333⟩,⟨(R u7 Z338 7),(R (R u90 Z1340 90) u122 122),(R Z2460 u64 64),Z3663⟩,⟨(R Z570 u28 28),(R u101 (R u65 Z1692 65) 101),Z2681,Z3895⟩,⟨(R (R Z808 u78 78) u96 96),(R u37 (R u7 Z1971 7) 37),Z2910,Z4046⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),(R u101 Z2304 101),Z3405⟩,⟨(R u65 Z415 65),(R u90 Z1423 90),(R u121 Z2529 121),Z3752⟩,⟨(R u14 Z602 14),Z1765,(R u101 Z2729 101),Z3925⟩,⟨(R u90 Z892 90),Z2030,(R (R Z3100 u122 122) u123 123),Z4080⟩⟩,⟨⟨Z160,(R u32 Z1199 32),(R u14 Z2344 14),Z3501⟩,⟨(R u90 Z469 90),Z1498,(R (R u114 Z2593 114) u122 122),Z3794⟩,⟨(R u7 Z716 7),Z1845,(R u114 Z2791 114),Z3950⟩,⟨Z945,Z2117,Z3194,Z4100⟩⟩,⟨⟨(R u22 Z263 22),(R u121 Z1277 121),(R u63 Z2385 63),Z3596⟩,⟨Z514,(R u63 Z1571 63),Z2654,Z3862⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1895 101),Z2839,Z3991⟩,⟨Z993,(R (R Z2193 u41 41) u59 59),Z3302,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1073 u69 69) u86 86),Z2236,Z3341⟩,⟨Z360,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2475,Z3689⟩,⟨Z574,Z1712,(R u114 Z2685 114),Z3905⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),(R u101 Z2313 101),Z3430⟩,⟨(R u65 Z424 65),Z1430,(R u114 Z2571 114),Z3757⟩,⟨(R (R Z647 u69 69) u78 78),Z1791,(R u101 Z2745 101),Z3932⟩,⟨(R u114 (R u90 Z905 90) 114),Z2054,(R u121 Z3136 121),Z4086⟩⟩,⟨⟨Z181,Z1215,(R u14 Z2349 14),Z3512⟩,⟨Z481,Z1553,(R (R Z2616 u49 49) u59 59),Z3825⟩,⟨(R u71 Z736 71),Z1860,Z2806,Z3955⟩,⟨Z958,Z2150,Z3204,Z4106⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1316 90),(R u63 Z2394 63),Z3616⟩,⟨Z523,(R (R Z1601 u96 96) u127 127),Z2664,Z3868⟩,⟨(R u14 Z771 14),(R u101 Z1901 101),Z2862,Z3996⟩,⟨Z997,(R (R Z2219 u108 108) u123 123),(R (R Z3313 u96 96) u127 127),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2225,Z3322⟩,⟨(R u71 Z327 71),(R u90 Z1326 90),(R Z2432 u127 127),Z3644⟩,⟨Z540,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u114 Z2674 114),Z3878⟩,⟨Z776,(R u37 Z1908 37),Z2887,Z4038⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u22 Z1098 22) u30 30),Z2241,Z3385⟩,⟨(R u71 Z369 71),Z1388,Z2485,Z3710⟩,⟨Z593,(R u114 Z1750 114),Z2690,Z3916⟩,⟨(R u65 Z849 65),Z2023,(R u58 (R u57 Z2947 57) 58),Z4057⟩⟩,⟨⟨Z153,(R u32 (R u22 Z1184 22) 32),Z2329,Z3437⟩,⟨(R u14 Z441 14),(R Z1445 u96 96),(R u114 Z2580 114),Z3762⟩,⟨(R u14 Z670 14),Z1818,(R u22 Z2768 22),Z3940⟩,⟨Z922,(R u121 Z2093 121),(R Z3155 u127 127),Z4093⟩⟩,⟨⟨Z187,(R (R Z1234 u86 86) u96 96),Z2367,Z3572⟩,⟨Z496,(R u63 (R u32 Z1562 32) 63),(R Z2642 u123 123),Z3830⟩,⟨(R u71 Z746 71),(R Z1870 u108 108),(R u63 Z2815 63),Z3983⟩,⟨Z969,(R (R Z2167 u108 108) u122 122),(R Z3210 u122 122),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1025 22),Z2229,Z3328⟩,⟨(R u71 Z332 71),(R (R u90 Z1337 90) u122 122),(R Z2456 u64 64),Z3656⟩,⟨Z555,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2678,Z3884⟩,⟨Z802,(R u101 Z1937 101),Z2907,Z4042⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),(R u37 Z2278 37),Z3394⟩,⟨(R u1 Z389 1),(R Z1392 u123 123),(R u121 (R u114 Z2519 114) 121),Z3722⟩,⟨(R Z597 u108 108),(R u114 Z1755 114),Z2700,Z3922⟩,⟨Z864,Z2027,(R (R (R Z3077 u28 28) u59 59) u64 64),Z4062⟩⟩,⟨⟨Z157,(R u22 Z1195 22),(R u14 Z2336 14),Z3455⟩,⟨(R u14 Z453 14),Z1475,(R (R u114 Z2589 114) u122 122),Z3787⟩,⟨(R (R u14 Z677 14) u30 30),Z1842,Z2781,Z3947⟩,⟨Z935,(R u121 Z2106 121),Z3187,Z4097⟩⟩,⟨⟨Z247,(R u121 (R u90 Z1271 90) 121),(R Z2379 u78 78),Z3579⟩,⟨Z503,(R u63 Z1566 63),Z2647,Z3858⟩,⟨Z754,(R u101 Z1890 101),Z2829,Z3988⟩,⟨Z977,Z2177,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4144,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1064,Z2233,Z3335⟩,⟨(R u7 Z339 7),Z1341,(R Z2461 u64 64),Z3665⟩,⟨(R Z571 u28 28),(R u101 (R u65 Z1698 65) 101),Z2682,Z3896⟩,⟨(R (R Z810 u78 78) u96 96),(R u37 (R u7 Z1973 7) 37),Z2911,Z4047⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),(R u101 Z2307 101),Z3424⟩,⟨(R u65 Z418 65),(R u90 Z1424 90),(R u121 Z2532 121),Z3754⟩,⟨(R u14 Z605 14),Z1773,(R u101 Z2734 101),Z3926⟩,⟨(R u114 Z894 114),Z2031,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4083⟩⟩,⟨⟨Z161,(R u32 Z1200 32),(R u14 Z2345 14),Z3505⟩,⟨Z470,Z1499,Z2594,Z3820⟩,⟨(R u7 Z720 7),Z1847,Z2793,Z3951⟩,⟨Z947,Z2135,Z3198,Z4103⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u121 Z1279 121),(R u63 Z2388 63),Z3613⟩,⟨Z515,(R u63 Z1572 63),Z2655,Z3863⟩,⟨(R u32 Z764 32),(R u101 Z1896 101),(R Z2856 u127 127),Z3992⟩,⟨(R Z994 u28 28),(R (R Z2194 u41 41) u59 59),Z3304,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4150,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1074 u69 69) u86 86),Z2237,Z3351⟩,⟨(R u71 Z365 71),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2477,Z3690⟩,⟨Z575,Z1723,(R u114 Z2686 114),Z3906⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),(R u101 Z2316 101),Z3432⟩,⟨(R u65 Z428 65),(R u90 Z1434 90),(R u114 Z2573 114),Z3758⟩,⟨(R (R Z649 u69 69) u78 78),Z1799,Z2748,Z3933⟩,⟨(R u114 Z906 114),Z2056,(R u121 Z3137 121),Z4087⟩⟩,⟨⟨Z182,Z1227,Z2356,Z3515⟩,⟨(R u90 Z482 90),(R u32 Z1554 32),(R (R Z2618 u49 49) u59 59),Z3826⟩,⟨(R u71 Z739 71),(R Z1865 u108 108),Z2807,Z3956⟩,⟨Z961,Z2152,(R Z3205 u122 122),Z4107⟩⟩,⟨⟨(R u71 Z319 71),(R u90 Z1317 90),(R u63 Z2401 63),Z3617⟩,⟨Z525,(R (R Z1602 u96 96) u127 127),Z2665,Z3873⟩,⟨(R u32 (R u14 Z772 14) 32),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),Z3997⟩,⟨Z1006,(R (R Z2220 u108 108) u123 123),(R (R Z3314 u96 96) u127 127),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,Z2226,Z3324⟩,⟨(R u71 Z328 71),(R u90 Z1328 90),(R Z2434 u127 127),Z3645⟩,⟨Z541,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u114 Z2675 114),Z3880⟩,⟨(R u32 Z777 32),(R u37 Z1912 37),Z2899,Z4039⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u22 Z1100 22) u30 30),Z2242,Z3386⟩,⟨(R u71 Z370 71),(R Z1389 u123 123),(R Z2486 u108 108),Z3716⟩,⟨(R Z594 u108 108),(R u114 Z1752 114),Z2691,Z3919⟩,⟨(R u65 Z853 65),Z2024,(R u58 (R u57 Z2949 57) 58),Z4058⟩⟩,⟨⟨Z154,(R u32 Z1187 32),Z2330,Z3439⟩,⟨Z444,Z1447,(R u114 Z2583 114),Z3763⟩,⟨(R (R u14 Z673 14) u30 30),Z1831,(R u22 Z2769 22),Z3943⟩,⟨Z924,(R u121 Z2096 121),Z3158,Z4094⟩⟩,⟨⟨Z188,(R u121 (R u90 Z1265 90) 121),Z2369,Z3575⟩,⟨Z497,(R u63 (R u32 Z1563 32) 63),(R Z2644 u123 123),Z3831⟩,⟨(R u71 Z748 71),(R u37 Z1876 37),(R u63 Z2817 63),Z3985⟩,⟨Z970,(R Z2168 u122 122),(R u63 Z3231 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1028 22),Z2230,Z3330⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R u90 Z1338 90) u122 122),(R Z2458 u64 64),Z3658⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1666 1) 37),Z2679,Z3885⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 Z1939 101),Z2908,Z4043⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1161 71),(R u37 Z2291 37),Z3395⟩,⟨(R u1 Z398 1),(R Z1393 u123 123),(R u121 (R u114 Z2523 114) 121),Z3724⟩,⟨(R Z598 u108 108),(R u114 Z1758 114),(R u37 Z2703 37),Z3923⟩,⟨(R u22 Z865 22),Z2028,Z3096,Z4063⟩⟩,⟨⟨Z158,(R u32 (R u22 Z1196 22) 32),Z2340,Z3460⟩,⟨Z455,Z1495,(R (R u114 Z2591 114) u122 122),Z3789⟩,⟨(R (R u14 Z678 14) u30 30),Z1843,(R u114 Z2784 114),Z3948⟩,⟨Z940,(R u121 Z2109 121),Z3188,Z4098⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u121 Z1274 121),Z2382,Z3589⟩,⟨Z505,(R u63 Z1568 63),Z2652,Z3860⟩,⟨Z758,(R u101 Z1891 101),Z2833,Z3989⟩,⟨(R Z991 u28 28),Z2188,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4145,Z35,Z35⟩,Z1067,Z2234,Z3337⟩,⟨(R u7 Z340 7),Z1358,Z2464,Z3666⟩,⟨(R Z572 u28 28),(R u101 (R u65 Z1703 65) 101),Z2683,Z3899⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),(R u101 Z2310 101),Z3425⟩,⟨(R u65 Z421 65),Z1428,(R u114 Z2568 114),Z3755⟩,⟨(R u14 Z609 14),Z1787,(R u101 Z2736 101),Z3929⟩,⟨(R u114 (R u90 Z899 90) 114),Z2034,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4084⟩⟩,⟨⟨Z164,Z1201,(R u14 Z2347 14),Z3508⟩,⟨(R u90 Z476 90),(R u90 Z1533 90),Z2601,Z3821⟩,⟨(R u7 Z723 7),Z1848,(R u114 Z2796 114),Z3952⟩,⟨Z948,(R Z2139 u41 41),Z3199,Z4104⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u121 Z1280 121),Z2389,Z3614⟩,⟨Z519,Z1590,Z2656,Z3864⟩,⟨(R u32 Z768 32),(R u101 Z1898 101),(R Z2858 u127 127),Z3994⟩,⟨(R Z995 u28 28),(R Z2195 u59 59),Z3307,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1082 22),Z2238,Z3359⟩,⟨(R u71 Z366 71),(R (R Z1366 u28 28) u59 59),(R Z2482 u108 108),Z3696⟩,⟨Z577,Z1727,(R u114 Z2687 114),Z3908⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),(R u101 Z2317 101),Z3433⟩,⟨(R u65 Z431 65),(R u90 Z1435 90),(R u114 Z2574 114),Z3759⟩,⟨(R u14 Z653 14),Z1813,Z2753,Z3934⟩,⟨(R u114 (R u90 Z910 90) 114),Z2059,(R u121 Z3138 121),Z4088⟩⟩,⟨⟨Z183,(R (R Z1229 u86 86) u96 96),Z2358,Z3524⟩,⟨(R u90 Z486 90),(R u63 (R u32 Z1557 32) 63),(R Z2619 u59 59),Z3827⟩,⟨(R u71 Z740 71),(R Z1866 u108 108),(R u63 Z2808 63),Z3957⟩,⟨Z964,Z2161,(R Z3206 u122 122),Z4109⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1319 90),Z2404,Z3618⟩,⟨Z529,(R (R Z1603 u96 96) u127 127),Z2666,Z3874⟩,⟨(R u14 Z773 14),Z1905,(R Z2881 u64 64),Z4034⟩,⟨Z1017,(R (R Z2221 u108 108) u123 123),(R (R Z3315 u96 96) u127 127),Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
