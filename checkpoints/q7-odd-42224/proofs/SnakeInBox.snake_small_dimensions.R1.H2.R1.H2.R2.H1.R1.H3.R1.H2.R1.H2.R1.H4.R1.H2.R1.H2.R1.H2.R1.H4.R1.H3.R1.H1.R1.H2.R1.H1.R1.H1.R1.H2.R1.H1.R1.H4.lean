import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2367067 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047249022) (lf 286725) (lf 286725)) (lf 2886000675) (lf 1053962173398220994) (lf 3260675)) (node (lf 385055) (lf 130303739125901) (lf 1008925627905638600) (lf 3260747)) (node (lf 7822230220957885309074) (lf 101717107974297) (lf 1843297) (lf 14227767303)) (node (lf 86322065875085) (lf 105015911309471) (lf 1007735) (lf 12080144436))) (node (node (node (lf 4630585349) (lf 1867855) (lf 4630585349) (lf 4630585349)) (lf 15369347237) (lf 8707854109071898083468) (lf 3195157)) (node (lf 3288473609) (lf 16040468655) (lf 68725987057741) (lf 3375457)) (node (lf 100615985504407) (lf 104466155389082) (lf 8302034753247350751392) (lf 102264782405656)) (node (lf 6375596059) (lf 869299194036617376) (lf 974935) (lf 12214460470))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 5839167571) (lf 3178789)) (node (lf 1204243) (lf 12953460909) (lf 139103053717709) (lf 3473785)) (node (lf 119307817394327) (lf 8389140509) (lf 7449960491) (lf 105563585773596)) (node (lf 18144022470681) (lf 112713432342661) (lf 8389501021) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 102815948431523) (lf 12618104422856248573974) (lf 3522871)) (node (lf 46732801187861) (lf 1499191) (lf 69825364418591) (lf 10470088732)) (node (lf 87421711769747) (lf 69823216705583) (lf 1067481769849749676) (lf 105564659515436)) (node (lf 123705863954589) (lf 936859236700815496) (lf 140754602934462) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 14362935382) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 7315497029) (lf 3514795)) (node (lf 1187975) (lf 1062946280693907620) (lf 14967087323) (lf 3424597)) (node (lf 1237015) (lf 12953526453) (lf 1585320401457348688) (lf 15033171975)) (node (lf 121506840682637) (lf 140200551833775) (lf 1007699) (lf 13893009460))) (node (node (node (lf 11074084997) (lf 17046683727) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 778319) (lf 3326231)) (node (lf 5436219409) (lf 12819226791) (lf 51132995575837) (lf 3228003)) (node (lf 118209782210711) (lf 8389140539) (lf 9445746396616225063072) (lf 13423018008)) (node (lf 86441664369572614550798358) (lf 1153027619828400288) (lf 7986667575) (lf 123157516910646))) (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 12416508041) (lf 1744981) (lf 3326247)) (node (lf 10134659219) (lf 3691421747) (lf 9298167940976811344076) (lf 3219847)) (node (lf 119309428072601) (lf 8388976669) (lf 16040943787) (lf 10469629980)) (node (lf 18143888220177) (lf 125908377182341) (lf 16980484317) (lf 138550948364346))) (node (node (lf 86321394720901) (lf 129205167055019) (lf 122060287959190) (lf 3350935)) (node (lf 99516071190675) (lf 11437512784544503578646) (lf 123710025195735) (lf 12080701492)) (node (lf 120407060603027) (lf 96114251527134608856825886) (lf 8523735087) (lf 11543371820)) (node (lf 106113677893785) (lf 647245) (lf 141304358772929) (lf 1597519)))) (node (node (node (node (lf 1335431) (lf 16913072252) (lf 1335431) (lf 1335431)) (lf 1315075282931302404) (lf 15906513101) (lf 3227913)) (node (lf 1433759) (lf 1433647) (lf 1810525) (lf 3490135)) (node (lf 47832446984211) (lf 864792845495992472) (lf 123710025212113) (lf 1884295)) (node (lf 990879889489084556) (lf 9371806279240076607646) (lf 13651140118577370775602) (lf 15302295604))) (node (node (node (lf 13221601413) (lf 15302557780) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 1827023) (lf 3522841)) (node (lf 14026940557) (lf 1450033) (lf 123709890977949) (lf 3482023)) (node (lf 7896026205551422750854) (lf 3959791645) (lf 131407143297191) (lf 15302066200)) (node (lf 10671579287) (lf 811075) (lf 8389615707) (lf 139650191573046))) (node (node (node (lf 1188959098322862084) (lf 16913318012) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 101166211170440) (lf 1531270608053633044) (lf 3178801)) (node (lf 1220629) (lf 3691405347) (lf 9298167940976408625308) (lf 3506557)) (node (lf 7969822190145161576596) (lf 35738356244535) (lf 8389501005) (lf 123155772080156)) (node (lf 35736342700049) (lf 1468216364241534982) (lf 14093884496544902529118) (lf 13423345728))) (node (node (lf 95118293049477) (lf 3288703013) (lf 123709622509781) (lf 3195205)) (node (lf 86321931657349) (lf 855785096552431766) (lf 123710025162911) (lf 12483354682)) (node (lf 120409073868947) (lf 106115691405471) (lf 140203773452463) (lf 123156845821996)) (node (lf 123708011454621) (lf 1695949) (lf 1157564759124213952) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 13758931085) (lf 3260687)) (node (lf 1140957193) (lf 7449468967) (lf 68725718605909) (lf 3211615)) (node (lf 84023517546408279781031942) (lf 105015911211163) (lf 141302345474265) (lf 85772107743256)) (node (lf 2214846487) (lf 1441187619047604256) (lf 1876181) (lf 102266795671606))) (node (node (node (lf 7231862348606289805445) (lf 123159664394326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503515811) (lf 6510223377) (lf 3522847)) (node (lf 11879587985) (lf 11215908654132681342992) (lf 123709890928797) (lf 3375481)) (node (lf 1261021641035644936) (lf 4362510365) (lf 15503769766) (lf 94568469331996)) (node (lf 14966579351) (lf 46734412128261) (lf 8523833403) (lf 13423296570))) (node (node (lf 10268778629) (lf 10994736874783114616866) (lf 47834326425623) (lf 3359031)) (node (lf 29139004497941) (lf 3557187621) (lf 69825498701911) (lf 3506559)) (node (lf 1269787) (lf 69823350956087) (lf 139104127639725) (lf 139648446742556)) (node (lf 87045020344130017658339344) (lf 8486466157489704943750) (lf 14093884494345342271550) (lf 117660629778496))) (node (node (lf 918820095555379332) (lf 97318390292621) (lf 119311441666201) (lf 3342663)) (node (lf 117108257235077) (lf 855785096552431766) (lf 140202699579551) (lf 1597575)) (node (lf 85837127537679366701088780) (lf 140200686117047) (lf 7449747505) (lf 139649520484396)) (node (lf 8265006124671624741008) (lf 1794255) (lf 3187075) (lf 1867971))))) (node (node (node (node (node (lf 286739) (lf 1638479) (lf 286739) (lf 286739)) (lf 6644097059) (lf 5436448837) (lf 3285391)) (node (lf 647199) (lf 130304007577741) (lf 1008925627771322520) (lf 3342667)) (node (lf 7822230218758660702340) (lf 12953526455) (lf 53332690051105) (lf 14228185172)) (node (lf 121506572230805) (lf 140200551866551) (lf 974947) (lf 13087703092))) (node (node (node (lf 4630683653) (lf 1884367) (lf 4630683653) (lf 4630683653)) (lf 12148056197) (lf 1695823) (lf 3211543)) (node (lf 5435957257) (lf 11745452199) (lf 53332555702301) (lf 3440993)) (node (lf 118208171548823) (lf 12550750362) (lf 9445746397716005191840) (lf 105563317338136)) (node (lf 4228112407) (lf 1153027620231119024) (lf 974903) (lf 13893025846))) (node (node (node (lf 581639) (lf 15302656096) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 6107603027) (lf 3227941)) (node (lf 1543675923) (lf 11879686289) (lf 121510330736797) (lf 3506553)) (node (lf 119307280507017) (lf 3557138461) (lf 109412288176133265261609002) (lf 10469531676)) (node (lf 35736342749209) (lf 117111478853765) (lf 1711436586065690716) (lf 123157785346106))) (node (node (lf 13490069641) (lf 129204227498147) (lf 122609976533143) (lf 3359035)) (node (lf 46732801122309) (lf 34638307680279) (lf 105784551419033653416149022) (lf 11543085063)) (node (lf 102815008792731) (lf 69823216705567) (lf 1135037413930401964) (lf 11543273516)) (node (lf 106113677910169) (lf 972888033719779464) (lf 140203706269886) (lf 139650862661696)))) (node (node (node (node (lf 1335429) (lf 15034024032) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 7315628109) (lf 3547567)) (node (lf 1302673) (lf 1062946280693907596) (lf 14832853147) (lf 3490133)) (node (lf 30238247673875) (lf 106115288703129) (lf 1585320401457348640) (lf 15033491552)) (node (lf 121506572181645) (lf 140200551833759) (lf 1007667) (lf 116560312827956))) (node (node (node (lf 13221568645) (lf 17047347326) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 909391) (lf 3375385)) (node (lf 9731940489) (lf 16040452263) (lf 68725718556701) (lf 3359083)) (node (lf 6715326495144419672198) (lf 3959857197) (lf 1594332548849745954) (lf 13892780056)) (node (lf 10805829787) (lf 565315) (lf 3080310) (lf 15302311990))) (node (node (node (lf 1630343) (lf 1884388) (lf 1630343) (lf 1630343)) (lf 828759099600830600) (lf 51132995624981) (lf 3244331)) (node (lf 10403094675) (lf 3557187619) (lf 8265136760400524181660) (lf 3391869)) (node (lf 119309428007049) (lf 11658630516849915559964) (lf 130857723322538) (lf 13892812828)) (node (lf 35736342732825) (lf 8412670172896167502018) (lf 140754468831452) (lf 139650460008506))) (node (node (lf 95117487743109) (lf 1053937981860438178) (lf 118761685827734) (lf 3522881)) (node (lf 117108257235091) (lf 11437512780695877238806) (lf 140202833862875) (lf 12214255623)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 69826438324271) (lf 13892943916)) (node (lf 123705863938201) (lf 745551) (lf 141304224555201) (lf 1695939)))) (node (node (node (node (lf 1335443) (lf 17047289982) (lf 1335443) (lf 1335443)) (lf 11611185315) (lf 14027432077) (lf 3162383)) (node (lf 1695903) (lf 3288719399) (lf 53332555817045) (lf 3178845)) (node (lf 47832447049751) (lf 1531963) (lf 141302345490653) (lf 16912449543)) (node (lf 990878240020267148) (lf 1581121) (lf 2072805) (lf 15436513332))) (node (node (node (lf 11074183301) (lf 15436775508) (lf 11074183301) (lf 11074183301)) (lf 1324083581831888902) (lf 1958095) (lf 3195163)) (node (lf 10805715081) (lf 4362477615) (lf 139103053766869) (lf 3359091)) (node (lf 1253401) (lf 8389091373) (lf 15973802182) (lf 15436283928)) (node (lf 12819095707) (lf 1614019) (lf 8389615675) (lf 105565599039546))) (node (node (node (lf 84122371432581) (lf 17047535742) (lf 84122371432581) (lf 84122371432581)) (lf 101166882275464) (lf 1531274456545656852) (lf 3391797)) (node (lf 29138736029715) (lf 3691405331) (lf 1826911) (lf 3359103)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 8389500973) (lf 15302098972)) (node (lf 53328528744465) (lf 127008023060679) (lf 14093884496544902529086) (lf 12885549120))) (node (node (lf 112710479093893) (lf 7315234853) (lf 119311441764553) (lf 3342661)) (node (lf 99516339658901) (lf 104465954168998) (lf 140202833862815) (lf 12885426183)) (node (lf 981871590655615122) (lf 140200686117051) (lf 1076488969238724782) (lf 15302230060)) (node (lf 106113677861009) (lf 1679555) (lf 141304291655872) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 14362992726) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 15906611405) (lf 3293455)) (node (lf 2214731789) (lf 7449600047) (lf 53332555767885) (lf 3244383)) (node (lf 87421443301523) (lf 104466155389082) (lf 141302345474257) (lf 94568200896536)) (node (lf 4228128799) (lf 106115691389105) (lf 1876149) (lf 105565330604086))) (node (node (node (lf 1105927) (lf 15302574166) (lf 1105927) (lf 1105927)) (lf 12282355879) (lf 123709085556881) (lf 3178785)) (node (lf 14027071633) (lf 11879702701) (lf 139103322218701) (lf 3408249)) (node (lf 1261025489527685128) (lf 8389140533) (lf 1925227) (lf 98966515908636)) (node (lf 14966841503) (lf 1459208065340948484) (lf 2072701) (lf 12482895930))) (node (node (lf 110511187370117) (lf 96218878664867) (lf 12618104422856248672326) (lf 3408183)) (node (lf 46731190542357) (lf 3557072917) (lf 53332690001951) (lf 10200743943)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 130307497500845) (lf 98967589650476)) (node (lf 87046201075363972919820304) (lf 110514274869385) (lf 141304358887647) (lf 123158187999296))) (node (node (lf 918828891648401540) (lf 130304007577771) (lf 123709622493337) (lf 3162443)) (node (lf 99516339626117) (lf 104465886920854) (lf 8265145767599913156766) (lf 1638535)) (node (lf 88521223397525) (lf 140200686117039) (lf 893009) (lf 100067638165556)) (node (lf 1335331) (lf 1794243) (lf 3195139) (lf 1884355))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 6241787981) (lf 3326211)) (node (lf 647215) (lf 130303739076749) (lf 6376104027) (lf 3375445)) (node (lf 7822230220957683957892) (lf 106115288719513) (lf 53332689952801) (lf 14362001415)) (node (lf 121506572230797) (lf 140200551866543) (lf 974931) (lf 13423247412))) (node (node (node (lf 4630814725) (lf 16912449615) (lf 4630814725) (lf 4630814725)) (lf 15369412773) (lf 663631) (lf 3227927)) (node (lf 3288604689) (lf 12819226795) (lf 68725987057693) (lf 3490145)) (node (lf 118209782161559) (lf 4362559541) (lf 9445746397716005126304) (lf 10201096216)) (node (lf 6375596055) (lf 1153027620231119008) (lf 8523800663) (lf 116560447045686))) (node (node (node (lf 1122439) (lf 15436873824) (lf 1122439) (lf 1122439)) (lf 12416508069) (lf 5704933395) (lf 3211559)) (node (lf 1812127763) (lf 106114751766673) (lf 139103053717661) (lf 3539321)) (node (lf 119307280490633) (lf 8389042221) (lf 16040960235) (lf 13087506460)) (node (lf 53328528793625) (lf 125907571875973) (lf 17249050861) (lf 15302344762))) (node (node (lf 13490135177) (lf 129205167038635) (lf 122060287959238) (lf 3195197)) (node (lf 83417800140907063963435012) (lf 11437260579116744491030) (lf 105785658228184424664121374) (lf 11543830572)) (node (lf 120407194837147) (lf 69823216672815) (lf 1957999) (lf 13087637548)) (node (lf 123708011454623) (lf 972891882211819656) (lf 141304359002337) (lf 1638595)))) (node (node (node (node (lf 1597573) (lf 1867976) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 14027432133) (lf 3178761)) (node (lf 1433745) (lf 1062944631225090188) (lf 14967070875) (lf 3539285)) (node (lf 30238650343447) (lf 12416622745) (lf 1585320401457250336) (lf 1867783)) (node (lf 720662262378037388) (lf 7084410014100092207262) (lf 811091) (lf 117659824472116))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 1712335) (lf 3408153)) (node (lf 10805715085) (lf 16040583343) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 7895918115861830975622) (lf 3959857181) (lf 15906676933) (lf 116558433779736)) (node (lf 10805829783) (lf 581699) (lf 8523849851) (lf 15436529718))) (node (node (node (lf 1122313) (lf 16913301628) (lf 1122313) (lf 1122313)) (lf 101166882275492) (lf 1531274456545771588) (lf 3309867)) (node (lf 10403111059) (lf 3557187603) (lf 9298167940976811344028) (lf 3416479)) (node (lf 6789122479188201341064) (lf 11658900732827557789724) (lf 1941613) (lf 116558702215196)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 2089087) (lf 12885450816))) (node (node (lf 95118293082253) (lf 1053944579064422562) (lf 999917878962077846) (lf 3547567)) (node (lf 99516339626131) (lf 11437512784544503480342) (lf 123710025195679) (lf 12214919222)) (node (lf 102815008776339) (lf 106115691405495) (lf 140203773485287) (lf 116559775957036)) (node (lf 106113677893777) (lf 876623) (lf 141304291885280) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 14227767375) (lf 1597587) (lf 1597587)) (lf 12148056227) (lf 14832738501) (lf 3211535)) (node (lf 927837191354318982) (lf 7449485359) (lf 68725987057755) (lf 3277149)) (node (lf 84022336846697872777953286) (lf 8254873627) (lf 141302345490593) (lf 16912539772)) (node (lf 990879889489035404) (lf 4362592305) (lf 2072789) (lf 138550545711156))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 11745419427) (lf 1712209) (lf 3326235)) (node (lf 11879456905) (lf 4362477613) (lf 121510733455517) (lf 3391859)) (node (lf 18143619768341) (lf 8389091357) (lf 15973802150) (lf 138548666662936)) (node (lf 14966579355) (lf 1630403) (lf 8523833451) (lf 12482797626))) (node (node (node (lf 9731907717) (lf 139654889193596) (lf 9731907717) (lf 9731907717)) (lf 101166882259080) (lf 990910679573102740) (lf 3506485)) (node (lf 46730922074131) (lf 3959840787) (lf 53332690034775) (lf 3383707)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 139104127639781) (lf 15436316700)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 14093884496544902398014) (lf 13893107776))) (node (node (lf 112711552835717) (lf 90673421184014633310388236) (lf 123709622509769) (lf 3211591)) (node (lf 117108525703317) (lf 104465954168982) (lf 140202699612375) (lf 12886007872)) (node (lf 981886983952621714) (lf 106115691372719) (lf 1144045712696787118) (lf 15436447788)) (node (lf 123708011454617) (lf 1794253) (lf 141304157438144) (lf 15033983072)))) (node (node (node (node (lf 1409359877) (lf 15033172047) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 14832738445) (lf 3326223)) (node (lf 5435957261) (lf 11879702699) (lf 68725987057749) (lf 3277151)) (node (lf 100615582834835) (lf 12752216234) (lf 141302345474209) (lf 98966247473176)) (node (lf 6375612447) (lf 141300197744825) (lf 1745077) (lf 13087719478))) (node (node (node (lf 73735) (lf 15436791894) (lf 73735) (lf 73735)) (lf 15503581351) (lf 123709085524113) (lf 3244321)) (node (lf 14027202705) (lf 106114751783085) (lf 123709890863261) (lf 3424633)) (node (lf 1261025489527668744) (lf 4362444829) (lf 7449976939) (lf 100066027552796)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 8389615725) (lf 13893058618))) (node (node (lf 13490004101) (lf 102816082665643) (lf 12618104422856248672278) (lf 3424567)) (node (lf 46730922074117) (lf 1387137825643986964) (lf 69825498701855) (lf 10201653272)) (node (lf 10404369013426501156891) (lf 69823350956063) (lf 139104127393965) (lf 100067101294636)) (node (lf 88521357631641) (lf 114912455614601) (lf 140754603065566) (lf 15302393920))) (node (node (lf 253969) (lf 95119232770189) (lf 119311307448473) (lf 3195211)) (node (lf 117108525670533) (lf 106115288719541) (lf 9371954918371161129118) (lf 1105999)) (node (lf 88521223397517) (lf 140200686117023) (lf 7315529777) (lf 102266661453876)) (node (lf 2617548835) (lf 1925315) (lf 3227907) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 14228717652) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 6241755205) (lf 3350935)) (node (lf 9961593105864873607174) (lf 792728653582860428) (lf 6107586587) (lf 3391829)) (node (lf 7822230220957885309060) (lf 12416639129) (lf 53332555735073) (lf 14362402902)) (node (lf 121506840682645) (lf 140200551866527) (lf 974899) (lf 12080242740))) (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 15369281669) (lf 647239) (lf 3277079)) (node (lf 5436088337) (lf 16040452267) (lf 68725718556749) (lf 3514795)) (node (lf 118209782145171) (lf 4362559517) (lf 9445746397715736690848) (lf 13087473688)) (node (lf 6375858207) (lf 1153027620231053472) (lf 8523800631) (lf 117659958689846))) (node (node (node (lf 1237127) (lf 138553498501216) (lf 1237127) (lf 1237127)) (lf 12416589991) (lf 6107619411) (lf 3227943)) (node (lf 82814444134824463330082835) (lf 12953460881) (lf 139103053652125) (lf 3187075)) (node (lf 119309428007061) (lf 8389042205) (lf 15906726059) (lf 13423050780)) (node (lf 53330676293663) (lf 117111747289221) (lf 17249050845) (lf 15436562490))) (node (node (lf 7379382255801213173892) (lf 102816082649251) (lf 999917878962077846) (lf 3277119)) (node (lf 86321931657363) (lf 11437512784544503578662) (lf 105785658223678075989245982) (lf 12080021511)) (node (lf 102814874558611) (lf 69823216672799) (lf 8523735147) (lf 13423181868)) (node (lf 88521223381137) (lf 972891882211803272) (lf 141304359002305) (lf 1695811)))) (node (node (node (node (lf 1204359) (lf 1884360) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 14832771277) (lf 3211529)) (node (lf 1302663) (lf 1062946280693858444) (lf 122060556427418) (lf 3359063)) (node (lf 47832447000599) (lf 12953526425) (lf 1585320401323032608) (lf 1867911)) (node (lf 990879889489084564) (lf 9371810785588483047582) (lf 679987) (lf 123157382692916))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1695943) (lf 3490073)) (node (lf 11879456909) (lf 8781505959783715651750) (lf 139103322218715) (lf 3457393)) (node (lf 7896026202252887867526) (lf 8389091381) (lf 129757741613220) (lf 117657945423896)) (node (lf 12819112095) (lf 680003) (lf 8389615723) (lf 138550679928886))) (node (node (node (lf 13745036271621) (lf 17047519358) (lf 13745036271621) (lf 13745036271621)) (lf 96768164659336) (lf 1531274456545771540) (lf 3522861)) (node (lf 84672462880915) (lf 3959873587) (lf 9298154428528259072156) (lf 3441021)) (node (lf 7969714099905612644488) (lf 1564735) (lf 8389501035) (lf 117658213859356)) (node (lf 53330676293661) (lf 1630279) (lf 69827243663423) (lf 13087801408))) (node (node (lf 112711552868493) (lf 1417261) (lf 122060220711062) (lf 3178821)) (node (lf 117108525670547) (lf 105015777091735) (lf 140202833862871) (lf 12482723847)) (node (lf 120409073901723) (lf 106115691405487) (lf 131407411994799) (lf 117659287601196)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 141304291885248) (lf 14228676692)))) (node (node (node (node (lf 1597603) (lf 14228774996) (lf 1597603) (lf 1597603)) (lf 15369281699) (lf 15906480325) (lf 3244303)) (node (lf 1187857) (lf 4228243495) (lf 53332555816989) (lf 3162463)) (node (lf 84023517438318590189256710) (lf 94905178124557991190806554) (lf 123709890961617) (lf 17046757502)) (node (lf 2214846491) (lf 4362592289) (lf 2072757) (lf 139650057355316))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 6510223437) (lf 3522845)) (node (lf 14026940553) (lf 4362477585) (lf 139103053766813) (lf 3252619)) (node (lf 1261025489527685140) (lf 4362510381) (lf 130857387475110) (lf 139648178307096)) (node (lf 12819095703) (lf 1613893) (lf 8523833435) (lf 13087752250))) (node (node (lf 110510650499205) (lf 10994520702001000833058) (lf 1761367) (lf 3522869)) (node (lf 46732801122323) (lf 1482805) (lf 69825498701915) (lf 3441023)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 130307900350637) (lf 138548935098396)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 14093884496544365527102) (lf 116561118134336))) (node (node (lf 112711552966797) (lf 97318390292645) (lf 123709622509721) (lf 3227975)) (node (lf 99516071190661) (lf 101167352037526) (lf 122610245099679) (lf 1105987)) (node (lf 1286173) (lf 106115691372703) (lf 7449976913) (lf 138550008840236)) (node (lf 123708011454609) (lf 1925325) (lf 3162371) (lf 1867843)))) (node (node (node (node (lf 2483101701) (lf 15034081376) (lf 2483101701) (lf 2483101701)) (lf 11611185285) (lf 15906480269) (lf 3358995)) (node (lf 2214731785) (lf 12819243183) (lf 53332555767837) (lf 3318163)) (node (lf 118207768879251) (lf 12752216218) (lf 141302345441441) (lf 100065759117336)) (node (lf 2080595991) (lf 141300197695665) (lf 1040503) (lf 13423263798))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 15503646887) (lf 941365585509941392) (lf 3277089)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 139103322218653) (lf 3449251)) (node (lf 119307280507029) (lf 8389140525) (lf 7449960547) (lf 102265050841116)) (node (lf 1318945) (lf 125907840344261) (lf 8389615709) (lf 116560715481146))) (node (node (lf 10268844169) (lf 129204361732267) (lf 12618104419007622332438) (lf 3506487)) (node (lf 46732801155093) (lf 101167217803412) (lf 69825364451415) (lf 10469212167)) (node (lf 10404369013426501148690) (lf 69823216705591) (lf 1135037413930598604) (lf 102266124582956)) (node (lf 106113677910173) (lf 972891882211819716) (lf 140754603065534) (lf 15436611648))) (node (node (lf 647185) (lf 130303739125925) (lf 123709622395033) (lf 3244363)) (node (lf 7822122132367603810436) (lf 12416639157) (lf 9371950412022486253726) (lf 1695879)) (node (lf 121506840682651) (lf 105015911309487) (lf 1657385143260282928) (lf 105565196386356)) (node (lf 6644080675) (lf 1925339) (lf 3252619) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p2367067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25b42d549a9830a0c8a4d3c34f063926962c485c289d31e6c2d184910b561af436286bb0d7e19b436686cf0cae1a1c274872301be22dc2278453041a16241db87dd0b86268e2a6852e89d31e6c2d185ab0d761b3434387df00ca0d143b086f50faa1f3c24884490b7613a43ec8441089e113407083b70e82268c20d87dd0aae1004258857a93471d843ee856f844214ba274c4e90add2686220844e919f0bd41798121119d267e11d82f2933b0474073814c931b07a40fa84cc8adf11e41e9899b0992122423245118b3e214a274c47f07a613a44cd83e512ba1004288843d0ade2634236499b882a103c1ef499987a614cc23688818aca2202453c3a5075206dc453499786ee0dd404a498b8bd213bc293843d131526562d187ac93270ecc1da83de93230b1c453498f87120e2c04a498d824602524c5c8d30bc1262634786b8930f017c05f4985861e0ea24c1c733122e1ca24c0c589089925fe032825092fb110422f497b87e60fec26444d1858e0ea2266c4d107ea13324bcc10909a611a24bbc54904d525d603689730032015410f80bf050e10ec132840092e7084c4b8c261050d244e130820a90cf0834109821f116e00640688167031d2196031825289ab22dc43285aa888f111c26a845a8c7f16b42ea45fd80da079c0ca457b8fb616ec3ee85990b3617d43eb877f0b4215ec2fe85aa8c7b019412945fd893a11042d086f50faa1f4c3e686f30d721af435d86d50d7e1b3432c86a30d0e0cbc284850f12be1ecc26984d909b6037c06b80e301c21f8c2f0834f070a0e1c1c180950f36025c16482e703b218f431f86b70d5a17f430c80050462021a2bdc7dd0b321f5c24e85a10b361dfc3e987cd086e15ec433891292df1aec2d546118d6e18424b6c89d08991826304844e92d70c2416f496986761f8a341c68307dd259e16482ea915b0bdc17a82a911591b2e365886790ce16aa4b2c59b109d24f606f813c915704f416e804d041a092a317c23b1156042409b862f0d4e195449e824c92c701940f48157040a03c4073801892c301941f1495f893a113a4aec3d30a65256e2c4844e92b30434085886c8ca7194c343895785ba163c2274955821e16a41744651858a0af404a42b9857219440434953839a143a305c60b0c61185630a808692a306d40ba494f8aba24da4a6c23f05e5252e1178949879e14e24a3c12705ed1ec62d187b08cff19fc1f74945824a11aa281c503026d250e0ea813692830d3c179493f876e114a49ec20d05b924ee03b81949273037c2284681846e0bca301c3ef0c061a0249bc077051d24d6151820904d924ce09b89318d8624be353862e925b0994146492b807e0104175468f8daa1a3a494c36d063d249e20d854708010dae043836b0ccf18643568666924b02e404a49238456086400c49218b4216aa48fc5a30b5524762cf85aa89d313a4232491b8242025248cc7550e8e16ac2d085a30e9e1cf448bc3d310f9245602d83c307c50a8605c82a10129244e34386cb0b8616242d885af089e11341f780e30cf70eec33d86c70cdd17e62fc867b07dd244609288be921f0c7c24685e2921b15142ba82ad054e0c72050c0a1013e0e62485c1b5091a13f22ecc44108b9175e2ec85810bad24262c3858b0ba9241e0f481eb0fb51a2635f8688920b0b0447149038b4e0d7c17449018576092a46ec47f11b923fe478809511fb058c1c0831e91e3097447848e584ba239247dc2bf07420aa412948f987a611ba47bc25d012923d60b380ce91e7098418d467d8cfa0fba478c37f063923be423833f0ee123b60b181bc91d70e141c3809491d31794473c4ef0bc123960b1809491c7084c12548e184c20c8a46fc34f063d23760f5814e91630dbc45848db89b2175246cc1ab118f0c7c19181af118d235e15d809491ab0e0c17a48d386f60df404a420584a6081412a48d1893a143a467c23b0129233619d873491970cdc19d8776919311fc0f58154918f0a9404a48c5842e0942461c23f04a123062478400917f0f4c23548bd8b361cc245dc213057608d412748b9846e0bda45bc2c905b922d61bc85de916700641d983b507c522c61b88094915708ec45548af853e22b60d7809491570dd417848a9857e08ec12946378c1618da453c2bf01290cc61a483310f912296220845091470f4c29c46338c461b2431948a1893e114a44fc221049d03ae23e80eb02a5227643586ba913708743b947ef8fde006244cc7b70de2006244bc7dd03ea210a44ac47f03ea0552449c5970b3a20d2448c30d044a0942350c8870d41223e0da8172911b0d7c2ea488b826e18ae32c86d50c55222604383ef0c2a1b2433e46a58d4e1a92330c60b0cc1221e36a86d2910b1afc35e488383620334095488189a6174243fc6d70cbb1afc32e487d847e14e243dc1b3091d21e625e84b1080121de30586568c13182432a46b38d661642306c08700a2184c363860c90eb058c18f461d80da0a3a303c0870c0e1872304c6090d15081e147828b040e09b2439c6cd0d9521c635c886f8daa1962436c005010e17ec36486148bff00142ff85fc8cd7182c335486b8d9a1a1a434c00507de17f435b867e90cf1b3435d48658d76218e36686528ca3184c363865090c30c64145485f83de078404a485d83e20e9a42dc3fd0031216608984db06ae215e22e858f05d1) (ReplayFast.packedGroup 6 0x984493817f030606140b384c90032105420784cf04ee02d401c44cf899e0a3a044c6530112037c39144cf805226da01dc3450076133c3b3463b8a8a177a274c347065e1cfa267c4cf09d200ec1a3832f100a1bec3dc87470c760af416288b113b118ee40287e510f2149c2ab880c89bf138426f88888a4f21e413289a9051513a601d834509d21d9a278c22f04a5061e0f68187138913a627485a300761e7a274c03b065e13a43dc43ef87de021a274c4cf058200ec2d586bb0d9a1a1c267844909e2120c274804700961c2c36e80df12be1104235870689d316ec22484cd139e25ec27489c503da01b44e0818d0992059c4b9841b126e087c00c44f1899e00ec37d84f08a3724dc1e6852e89e316ec22484cd139e26344bd84e911e6270403684c9031a103c0b389b700a6106c00c8261051513a62dd8449137e272445844cf80761f420ecc08703b20fbe30986c70c75048e0c6828f02ce248a044c18903ce077447b828a80770d1424884e90076022426781230ec61da43b2876b0e36037c2d583e70d7a1aec43c86bf0d9a14ec36786870ca6113c2298589088600941f785c2899f168c267834703e21cf2091c49102460f9e2d583470d7a1aec38c86bf0d9a037c36786870ca6113c229820d0b120edc2e1854d07bf14bc3a941238922112416b81230f3a1bb43d1871f10f2037c2d586bd0d760cbc35f86cd0f321b3c343865307ce0f7a091c2c102450f9e16282bd03e2025445881630642099413c8879031a005400681028247124409186f90dfe1b7443c80df0b561af435d832f0d7e1b3437886cf0d0e194c1efc265089e083414485891395048e0f88491089216ec1ef812307ce13c442e85e90a2f16ac35e86bb0d7e1b343678687065e1c843e580df0b5a194c22985c3041a0edc4e844f1869e0b242d586b90daa1964174832f02121c844aa87c1117e1f1a1f3c2c908ea14642d583a70d720d3c36a8659065e1c844aa87c087bf10b4217872b01be16ac35d86cd0d0e113c2298441076e206c23a83de824712c40f8812307ce22c442e851b132621e41f8c2650639048e21e812287cf07c425885170a320e9c458812380c626da044c4490b762634267808902460f761a38738824716ec224898d07ba1dac372847f09220afc163830f00ca025444a88a70246146c3b783f107cd0f76372876508fe0f72044c5bb0892263404484cf8b461e9c3d886ed0f46262a044c2c1011111b609184f108cd0fe610f825487e30edc4b640898b7611244c680890ccd0f761878962820b0f4c236408985ae16ec2248061065e0d1c0448105137502261a381330112273c4d8410587e20fe426740898b560cbc35c86d50da6196416b85bb089201841a7847f131a273c04488d3116226e43cc87cb09a60b2417382e90b5a174c11781090aca23740a887c7073a149c1ee853681130d3c218842d0f46149c16482e9073a04240a8406188fe263421e8061017e26dc036806b0912149c1ce889502ae0324082403b868a13a4248808900761d8c3b4875d0e36168c48f80df0d7a1aec26a86bf0d9a1b3c343844f08a6162422180250b86153c1f7c5510cf60fba01dc5bb0892124401d85870b0216142d187b10e3e037c227832f0d161e6435383730da219542e182dd0f561534106852f082a2704264403b858200ec37789d3008a012444f870e8ddf16ec22484cd03da0b140368063139e063405f848b081e132201dc5ab0d761b3434386bd0d7e1a8c36786b90daa1b4c32c85bb089226fc248834f13921bbc458837300761bf437b870b0dda1b7438b82c905ce0ba406f89d68ddf0d3c19786870de21c843cc87c30f6a1bbc3dd88d301be0b2417382e90f96275e32984530b5a174c01281fd0b8615dc2b488d103a625624e4c5bb0892133404681ed058a01b44e7818d091613241fb841b10c2081a044c5bb089226fc266834509d20224372875d0ee2168c16485ab0d721b5432c86d3065e1d7c4e489d713b70b1c15f89d990ea02524ebc3450ee2168c16485ab0d721b5432c86d3065e1d7c4e485bb0892275a4e4c34f13920b9c3b7822f11461dd2044c4e9058213a42dd84490112275e4c68667861e0e821b4c3690cce021a30cc6ad0c310226160808913ae011404485bb089213344c689bf13ae011c38586ed0b46247c4e786b9029e1b5423c86d30e0e0cbc37883730e2e13644dc49d78b7611244c689bf11a617b44c240898b761124266898d12f60224162806100da02fc20784c90916063407380f1040a00624e7c9cf0b550816187820493ab153414749d38b76112426684910b561af435d86bf0d9a1b3c343832f139e2714390879901be13542278453041a16241db85c313a3153429787c4938b13344df89c502fe077c04a825d0641273e35d86cd0d0e1af435f86cf092203440c58653089e08342c489cd851e272e2a685c28f63167c3d849c9869e0dcc3bc84d90c7d23ce4bd84cd138a039c0c180f111e600624e2c9c1138a271e20d84c8938b26fc26689c1099210740c689c391ca0a2a4e0c48b063d26fe1f883f909911e9e2d085a30f4d26f6036818c93771b84458873e93730d3c31f871711621f2a4dbc0bf083a01b426749b581be1c624d9c373074d26c602380450dc2237436e498b88ea262a4d7c09f0c1926b608482ea935721c42d5496d8882)) (q (ReplayFast.packedGroup 6 0x1bd43ea87cf030e12743ed851d10bd061e05e81870e460d1c3a0865507e217bc37a87d50f9e182410688a710ba0a1c130831f02d6059c0bd84010032105c01c80b311fd1afe2d6859f0d7b1b2c2e14655824617bc0d781870e460d1c3a080bd0dea1f541c1837f0fc6025442f85ad0b3e02b43ed85ab093a1af430486bf041a1b3c4e645ef830e1bd43ea87cf0076112416b83470e821954091831b87e21f342f7807704fa10040b5831a8f9b229c42e87cc8cab061c05e86f50faa00ec22482d702460dfc1c080950bef01b431785ef832a064401981670205146e00282110bee1b1c32041878246061c05e80890dea1f540f388fe830f022437a87d50f9e00ec0c3865510ba21e20c3c0bd0dea1f543e7803b06fe0e042f78094817b02243cd82d7030e0c4409187230076112428d88c111ba02f43ea86f511ba037c2d185ab0d8a1aec33686cd0cae1a1c45b820d11ca0a3412e885f0fb61274479c453076e14bc3ee48e58faa1f3c13d832102d6239205ec6f50faa1f3c16b81950322058c0b58167020600cc01a88f3051a09741328095080202f421048f382d61f543e788e58be21f72460c72301be168c37a87d50f9e00ec22482d70b561af436286bb0d7e19b436686cf0cae1a1c45b820d114e153442e82870f9a097442f87db115712744d2895e8f9b1f340ca8191050e05ac0b38547020610040138411017d229e144828f04c201c43ddc0190d37059c18f451b8dea1f5401d869b053e146a34dc34f0e46168c34d81bf0b56037c16485a30d721b1436a866d0cb218c432b82e7045e22aa34dc723069e037c16485a30dea1f543e987cf0de600ec2d586b90d7a1b1436a86bf0cda196436986cf0cae255417382e9116e0434106862f00ee01b447587e30b5a174c31f84d30d361274323469b8b861534144831904ca2302323c29903fa1264271869b0d6e191c11941878f36061c3dd81228d671b5435947bb8faa1bd43dd88dd114e02e40ee88d691bb09e418e48a78dea1f3c01d887990f206523ddc7bb02452256084822f05d51eee37a87d50f9e1eec0f381dd012a147612e832102fa059c28e828690f3039c07880190def098418e46558dee195443c827d063921e64e181908cab01b42fe828b01ce03c432a47bb8b461bd43ea87cf007616ac362866d0cae1eec43386f70f9a2176140831c8f9b064447282868f7701b42fe80d101ce03c445b8019041a25c237bc28f00da0a3c144807104ba098404a801902c6039c08d80ce830f061c01d8123053e1bd43ea851b8a361bbe16180948be3156c2ab84008a3706bc0d9819104f20c8a0c3c1230f36061c37a87d50b76146c0f581e711d617c228dc79b030e1bd43ea87cf0076146c47585ef80da17f431780e70a3b248c3ee451b8b7617ba1eec8870d71061e2d1803b030e0f7428085ab0a3a048a1eec3dd069e168c37a87d50fb6247c19786b90d7a1ecc36a86bf0da61b3c351851b037e079c28788eb0fc616b42e985770b85146e1a785a305921f6c48f86b90daa1964173822f0d8a19b432b86bd0d7e1b3c36983dd065e1ecc37a87d50f9e00ec22488670c5e01b403888eb0fc616b431f84d90b861f642a687df0fba228c28d462f8322135618c8286830f0d3c16485a30dea1f3c48f832f0d721ecc36a865905ce0ba40848187041a084c10f84d50032034447a43dd8b4600ec24e85ab065e1ecc1ee851d920e1f6c1a785a30dea1f543e786b90daa1b4c28e84d3037618fc3f1838509d602544ba80e70bf91476291852508fe051c2fe819500ee10fa1eec03b120e0d3c16485a30dea1f3c2d586b90d8a1b5433686590cae0b9c4338187845e0932030c05902a900ee1a2803b00c21d841ee851d030e0cbc3af876b0dca276a28ec491030e1dac372851d0e36037c30482d906060e840df81ed03be18bc04a451d830e11242dd898d060a0e820c3c36d065e1d7a030c03b00c2061c160851c8da304a417a468b88361074145467b808e012417d451d8cf616ec22484cd06060e8428e83a28cf70db4274418780c202261a3874080c300ec044818705820182293c04700920bc2030c1f1099e0cbc1b684b109221ef437887b7132e01b4030872101be060c106828f124e0a1a030c36d0f7a1bc44cb84490b760b5c03087b8830f02243ea87cf10f2149c0c3829f05861bd43ea803b012a0e040914527865e0fc43d9418781121f543e78879030e155c3ee41878faa1f3c29381228113022416080890076061c33d832f0de119ee024804706da0bea0c3c0890b7611244df803b030e19ec18183a103da077c4cf80948cf716ec22489bf06f2265c4e4859f0ca70cbc3e5460981be060a0c3c5bb08920db40c384cf86060e820c1c6530d9a1aec2d585870b0a182416e40898112048e19787b2811316ec224803b0dea060c3f1859f0b5a1f6c3e987cd0de626fc24885ab0d721af436a86bf0da61b3c2e185510a9e022409186f5099d19561308018899f0aec16189d8824716b41a7837f070218fc2e9809509ba135c2b48097111102263ed84910b76112401d86f503061f8c2d6859f0b561af435f86cf0b861f742a686a30d721b5436986bb0d9a26fc4bd89cf099e2704264841d126e048c1068088899f15342d6834f06fe0e042e980950aee01b446881bf0245060e4df897b07060c7418f88ff1382) (q (ReplayFast.packedGroup 6 0x18e635b86428c4b1adc31246318d6e19da310c6c90cf917de36485f68c3f1b24338461b8d92199230cc6c90c41180636386008c2f1b1c34b41a98cda06a2309c66d0c9d164636685908c1b1a9c34846058d621aba2a1c6d50a85031e36a80c68b231ad42c845438d56150a271c6a909c506a631c81a8818f187c06340878c36021a300c613010d17ee30b8086800b180400245f18c0a00122bac307119d15ce01f89588a5716a442c451788662432049c09311b113fe01e860c84b70c3c12d44fd88fa245227dc559125913c6167890289cf0c0c45444e580ca224208ac03f022908ce020823289c70ec429543bb87560eea21fc42909cd10c621484e2885b10a42724051807a01421e8c04307a1046601f8118822f00fc08b44238706178a150c43305410f361d983cc80cf0114033412d808e04b2098c047026104ae023812a87fb10cc2b943df886213f21e5c3b307950f66219857487af10c427f43d5886213ea1c8c3b507b10dd61da83d4855f0ed41eb412f808e04ba131c2a712ed060e218890a817b011c4414089817a0224274416580ca204a044c0bd01120d1c3a540898112059405e8183055e02241a3873d06ea16ac1a380bd0eb20abc38c80df0d8a19b432b88b7041a1aec366868704c61afc229854d076e0f7a131c2c90b561ae436a83910b5a037c362866d0cae22dc35d86cd0d0e18c43698659068e1d243a186df093a1d442fd83650eaa1d1c1fe874f08ea098a1fec10f114a04dc09c8025135d0f9e220810f08b90dd60c18347136617a43a8849d07cd0abe04482af060a0db41d042af817a0abc044431b87a62582157c1830b560d1c35c873d0daa1964164830f07420d3c45882e700be13c2131c8a3112a266212fc627040f186404341838b460d1c39e41618aca178a05ec0bd03060ff205ec161017a022401d844905ae060c267837506ee10fc4cb418382c202240b2c36d099d05860b087a30b460b2405e872b0b561ae436a80890076037c3f38423065e1ef4362866d0cae22dc0b2881f086210b429285e910560e4435d86cd0d0e1b4c32c87eb08920b5c2fd834f030601c418e82610f75060e0c8819502ce040c0138035085e10b41f0880482cb08342d586bb0d9a1a1c21787eb0862257c2c48441040a206c2a68289051e0984038801902ce063c064846e82c3081c32a8207030602f4044803b06360cbc2d185ab01120e9c2f486530d8a19b432b80bd0076112416b872101be22dc106851700ee01b403881610aca1f1c0b285a30b561b14336865701be22dc10686bb0d9a1a1c3dc87c50a5e0edc29988a507a61f020b2c5a30b561c84362866d01be01c4036863105021ee40de80950f8a1edc2f884ed02c906f611e82ae82c316b42d185ab0d8a19b431886b90daa1b4c2e884d30f6e1ee43e387c502ca10042f8828902c2097c131818f012a006406481bc82cb1c8424787b702d2059400c8095117608e402688a30272043c3e045fb81be16b4164892b05ce0ba42e9863f12aa07f408582990466191c32284530d9200942fbc5fb0009145e0c88195051e0a1c06585470206002c013826d0546093a18dc44905ae0c6c469837d06f610fe0368191032a032c0ba810307fe002c10f85f686370d3c2808653065e16b42d185ab0d721b5436985d308560b241c8863f0cb20b9c49586c50cda195c39080df12aa22dc3238516840f060c05e80890076112416b8207074e17a43d885ab087e1e7418d443f85ae112401d8089017a081c362866d0cae10fc00a800d020606540c7806d02c60254331c25d0639060e05e80890076060c32a85a30b561aec3668687065e1c843e180df093a048c4af8453041a16241db89d10409195619787988bef09b414345ed80aa092a0c1c44905ae081c2f6844905ae1e7438f87a90f9a037c0c145ed88920b5c2d185ab0d8a1aec33686cd0cae1a1c21f8015001a1fd43938103093a037c0ca818f0c12113c0368163041a025412e858905121534102443f85ae219c3e642078bee22c205ec089007602f410383fd865e1ef2103c42d0862081c290847f1009081e2dd830f07520e841b985ec817b022401d85bb017a0c141d0836d06ea0ddc4cb806d0bfa064407380f102ea0fd41ff83fb040e00642af8923050e082412dc05f120902f604480bd0ccd05860b0825b01290e46369865906ce0ba40d2863e82c305940b084010032248c131828884b7097c12d840102d20062102c49d0d79060e1068122817b022401d80bc828b0cbc3e240bd817a060c469830f07520ff41c885bb040a01dc21f8095037606cc0db818f028a2324317c32f0f7110fe18782a50512088447d806510190e462dd820500ee0a141c88095037606cc0c78255028b01940a2843f0a410e46154824c840b06440ca82050366032c1c88175054a0fd41ff83fb050e248c2af43fd8b7617b214fc5010bd908160c8828b03660a941c84183817a022c03685fd0322039c078817507f6060c00c41878daa198a0c1c05f040902f62dd88b100da17f4317819101ce03c405e8860824712740c140bd930e25cc110841100320ff42af408981120a7c0c380bd0dea1f5409180b911fd17be05c88ae853f0224091829f0faa00ec37a818711ba06440b1851d8586235a14fc123030e0a7c05e86f50faa0e043774187824619541a387410bde) (ReplayFast.packedGroup 6 0x1c8a4fbc5ad0ba127a63a980fb13d127d6023804905ed27ce11d838905e50fe6161805507f127c602e83c507c127be11f82f6825b04b43ca832b0eed04b619783330eb50336066812c93cb0db417a82f3047627941638095036224a2440c3d312ba220423249ed844e09524f5c2150446193a4f4c65301da1d4a4f3c5650a6d27963de83a093c70a94135481f86da0e8a2bcc5a7103e185426e85d48a871b542bc8542825b06c409649e189d617824efc4ab134115ee3ec857b0fc1277612680b504a1276e07080d90e5927661a383390fc11d2e1138217076a14e2366c74b0d9923962cf891d06b22392492c1ab1249275e15282a90415274e00a8017076a1964277846f08ca11dc09549d192b6170a4e7c49709ae142a17cc30f058e0afc4cb809502420be2461c307118523ee11f830705e51ef60f689ce883b10742d085a30f8e1f043cc823f11f50a863de84b70541107620e86f10f91046e08d814c8de3164c3e2441d8b561b1430587bd0de21f143e3841d0f6626143af82c10b321efc2cd877d09d202240df81df03da07a404a8721047a24f4026889e939f077c04a441d8f8a166c4b8407b831e063420e807a930b0d142cd877c8da707a44c242a1898e1b4a0d6c379074a0e8c0d682a09397028c04f850c8cc3043c30586610276066c4aa49c983aa271624e850a9387163c22f46a18baa1a8428549bf81aa03742fb46e18b4e14e4299822f0aca1b8434b41ad835a0bd24ddc5690ace22224dcc44101be257a4dbc027006609424d9c0c3022926c608481bf02a9222e445869e935f11ac23281b9019204aa4c6c5790daa16d42e946d7803e04f232ec65f0cba183436b898c933f16d44cf49a98882116a4d2c35b05660e624cfc5b71111264e02682b104951b5621c86d4931b11742c48726820f0eec2f88672820304040048106931707b4268462b85d618ac09c497b839a04da4bbc22310b525d610c822b10b525c619d83290ef92586151896092c71a6c37b867692c3082413549598b721f22499c2c906b20ba2496c6310cfd249e2c585d292370c144cb82f305ea090c48d492386020bda48ac2d105a617da486c4ef08c9242e2d284d90ba11e8e2d2868f110e116c3d185d0920f1cf407d866c920b049c45f48d18872074c4684903858a187247dc8a30f7123de1d283a9058a234a472c3dd0ba906660cc81a50a150b5616a84450b21237607680fb0c891fa6310881f0fd2222246dc10d026d2366194832f0efd235e1af85d2919f110c22648c98ad6174a460c5670ba522ee3a880ed01f60062457c4a7115315442e148a7884a10a428448a5875e0eac22646eb92561baa448c7b70ff22222441c7690dc61d8c444487f90421fdc386888890f324cc2d5486780e200e2413c59b1099205e4138017001a005433b4687902e1a1a42ec5a10bb121662d1877a903f0d9c1b286149037121422784ad880e12b2338c0ed01f619c2402c4930a1500f601f803d02752006202840308a51ffe21284290a191a5621b849b0a11101e227840708a112b6301869509591a4e2428601040e1a4c34e843108822294227840709591fee24284308ff30ebc1d584508feb164c42747f38386069409b44858886121422747ef89b204621f7c6010c2a19bc2fb8445089e114420383ba833b066c0ce85d483b70fbc0ed47eb885610a42e843b1875e0ec435943638b7213741b143618b720d843f4c5690ba51f9e2b285348fcb08a416f47d58016040a3e7c0cb02051f3628685790bad1eee2218493089d0d8e1b185d48d0f003434346e58faa1b92366c00d0d991ede01f803d02711e8e1e785650a651e261ad835d0bf51bbe3c486ee8f3b15141fe478383aa072c3a847658f46005c00680150cd91d1643580db093e113a395c49309361a0a393c5a511b51c0e2fd863107a11b4e00686d28dff06cc0dd848e8df7135c26e8888818f111408580c68c67003431946f9888a113a377c017002a003433246e5802e005400686688dc321fc2e946dd81f6065236ac437111118ce00a80170c91056e062815b0c66045a369c017002a2262366c017002a1952343c0170d0d1b2e34e84308d93169c17346c78ada14ca35ec1b1019a04c235bc06d050d1ad62b6854a8ccf0b0433343c9879200dc2af828e8d630fc400a46af850209fc01c46ad8d220c7a355c38306391aa602a80be8d4f0af416288b1012a058c190469f85920ba234bc2c905cd1a460b883fa8d0f005433e40938faa099400687d504c2099400a8668811f023c04943e78b520f9a00cc70b003119de38a86768ce31b74338466d8dda19b2334c6f50cd1199637486648cfb1c0c3f746598e0e196232bc7110cad195637086548ca71c3c329464f8e2e193a324c6e50c91191e37d864688031bfc20046458dfa19121dac04b07690e46217839086eb10bc1ba42af885e0aba1e8c427075a0f42200c6f90801005e00b8400801b00342004015802a100200cc7f5003119de3ff80188ce31c9c00c466d8f3a0062334c7cf003119963c180188cb31fcc00c46578ff6006232ac7450031194e3fc80188c9f200400c46498eca0062323c7e5003119163f4801887f70fec00c43b5876a00621f9c3f300310ece1d980188be319a42f846438cd2192231ac6690c6918a63348628810f1a7c04340058d5a0012271c6b709c5)))) (q (q (ReplayFast.packedGroup 6 0x167c0998a5112d2244402383830cf600aa023c2d714e900ae4ec8a3d005629bc27782d70bc615b42b8885f008e236419d8089148a1eca023ca3d13b21f8419287c912c623fc18f807100aa0b0c0b580bf0876205a015c471008e13bc2388465047e11a409381290056178c1c4898f05de217c16184e714420ed405b88e2805712e42b8809510be0b0c510802b016e0ed4109824e8b03299419c83250e7d06b652785a3107216043d6837906061a0436781ad10a2292419785ed0f8d06b62f381ac8d9f003c00386568b03168c2d0880b1072168c52a8a4f0b0a160452e87a501be29dc3d7889d024612744af834514c20834344875d00e21b3c16089cc94ef168c527883914ba29a2538c83513ab0cbc3df48398b4616844ea88451017202c41c49d58b46293c4ea87df0f5a290c19d8339066e0c943aa87750f8e08641c183f10d3619ec18f865711fe05ac10f82c3129e00324eac5a3149e0b5c5358a27047e29c44ea838314eb29cc3f088d90f6529ce19d83250f9129c6007800700221c5419d866893ab295453780df0b46289c4ec82d70b0a160453887e1024612744af88d9068a083434487b30ec21b3c47f85c3058601b44ea4a7186760c9446587c911fe258c161821f00aa093a537c7d7067620d244cc325113129b63eb83250f7d29ae2d18a5114d3164c3d54a67896e131c3b24a51949e04cc488823f11462942532c7b3065a1d02528c593101924462d08a510fb117b61818911009217b2531c5a11079298619783450f321d741b98a250d3619b252fc7a714bb08fc1bc8a5b86060bca52aca5514b316644254a558b4629542cc87aa94ab296452a4a518b421e9c41e823f14a1202e3d4823f1146202a52cc599122e203252bc38305f528c62248a31146529562d085991075294619287c10706294418f4a5384760252528c0cd05f5293e2cf85a1108214443d8823f1146204a486c3d3121929360068015002e196244ec0df068e257c44e89189497005400680170031292642883470ea9291e00a8017076522d600a8017001a195a023c047009611aa0d6c1ad1169291616188fe9317164c41a442f885e262a2c3c42f0b0d0a162178284932310bc4c84219885e0862492c42f12490be621782f893a710bc4e94911885e2442368c42f0da11ef621787bc91ef10bc47b491b885e246a006c42f0019005621780148d6310bc3584651885e1942353c42f0d4d005e2178016932f10bc4cb45ef885e17ba4c7c42f131d23ae21788ea91a710bc4694575885e15d2456c42f1159231e21788c691ff10bc47f48b1885e22c204ac42f0129217e217885e9487214419d87de944f289c3d74a418ef20d1442a4175831a065424581748d1701dc143868b0066065251fc73d0b521d3a51ec8cb0fc20d143b049d993b21d5c19d874092d325a442a4a3b81be250a015c21f049e00ac51cc02708a928de258881a8be717cc2e54a358b2620c2202c50b080a1432519c8350eae130c25a88169463131425984c10d99197626c865c945f1104070844e904717c433c443385820222217c42f086614cc4114a2d80e2064a515c4d90bb128a603880f10329181e0eb8606942b087c50a4a1f843a25aa167c2cf143d1b2616483590d9128062e6838e9317262c4588a008b0f06dc50180948347068c09b451d9062037c3984285850a098428e832285db03cc16f42e585da161c1724a2380761f5a120c2410a7125e64bc85d48df7229406b85f68433084c37d8261050a08641468a231099289e19d879a850b0a1437b4a258472244a28ec163002214744b94a218972148210cc21914420a322a5c54b073128862ab8a2093af0b244aa454b83aa233438e428584c2004437d807700da005c45888eb064606cc47f838f13ae0ab4142854a944715742ac80169443156c00b4a1f86be1b22470c0070022191a37dc16b11c1035606a86f88aef15dc2b4850f0a12074c37d4a1d8b361eaa50dc36f064128660b58190942f12742294a1580e20a3a509c5d505361742508c36f04d309a418e4a0f90d621cc4e8495790d6255a504c25d050d27f60b5831e93cb151c18e49bb83da01a40ca4305860a0bd2489c213122524ce2d3893283770c8c0dd8a088fcf08bc3f3498d82d6064a40dc16b091d1096212898c8fd3169c3f443c98ff2206a1e3c3c7079125b62d0896c818f035406346ad801e1ab21f7c7f907dd1fa63f587e884ff109413f469388521a4a40dc42910350f2601883c88b4b16944fe4985885626ea36ac4250da9215e2d4885689bf10a426f46fb88521bea488c30313c922b64fa88ac8ed711e448840678606019a169c3331309031e16980c689cf0b0c273408f8116023a338c0f30ce118ce3b586328723012c1c842af80960aba415c195031e01c40b3864e8a8720ac0068542941b0cec505c7f510a92826152838e940f099419149e3821e25ea2a1c82b002e0054327427f8afa150a01bc5590b9500260358009006e00a413b827f063e02fc210817f02e51ab60b8801300120ffc35689e30645281605380a50afd17b61b682f289cf087c2f6406789ce08ec15f8067005209321bac04b06e9019e046806709cd1b464cb86d10129280e11d837f05e528061d183a5057e1ef24ffc167032527f626c87270b12116a0dbc2f7036e0bca4fdc1bb08dd27e639a871d0676) (q (ReplayFast.packedGroup 6 0x21f4461821504460ed207cc80f022a0c1c03080eb01f20e4418380eb0d9d03e61838125115a251445c8a5c81d703a408e815280c30c1c03080eb047e03e417b811d11c6210a07cc23f0e160c1c02c805f05ee04740908019012a183434040eb908a018608a80eb00c21dfc3ef87d100ca26c44ec406181d60c1c08a80f913ea01841838a2b04960424486894082a3019440740f981d6290c3c940eb860e04540a886f50efe1f7c03087d909b21f4403289b10e8203e43eb80eb023a1a224d8c30714be1a2647187dc81f3127c2c386850d121a3c351885d1362142a075c065060e22e40a980eb01f219a2528c0f10cd1243626c868f110e11742c4890c91c708fc3a588c280c308fc1838125128a251c47188b900c20ed20a8c59302a2280e3c883390ea505462c9811514c220ec26c830713ea164c2ca88310f22248435c83250d1e1f142ec8a03021223f445c8a5102a2039c3294a61860e22b40738a6082a3054402281528d9f212c1f186cf078a195a530c307024a22b44a288b901e20ed252fc11d01ce054a52ec0f7076925260b189488db320fc1a0874e82a3054c0a886d901660252456c12502a6054405988ac94ab02a4286480589ae2012154c3250f89045608a82a910a5293e16180949313166c42142a985520454422437981e20de241eca2f149d0de60738018855304543ef82a9022a0de40848125023a04fc407847d060e20f44c482df042a088c33e4a538d7216aa524c6a50d850de615481151492019418383790b2e1d541a0885086f303cc1bc814c8553045415487de94a301640788a2f029a293e0ee809485530aa408a8a4908fa20ca524c115101d28be02f81e7029928ae3c6833b107d27ee39d88cd86761d5a182c1dd11990aa61828109055211e408a883d13131364293c85d07bf26242d543058552045418242f18a4e294c178430580ca0c1c17b823707be0c140a680e701e2195a154c11505520f7e3c983390ea90aa62248481024a0abc18382a901ce03c44fa82f505ee08dc1fd889908de0e041ef42a9889212041578125060e27d417a82f7060a0aa40a6805f13f602524f7ca130a1614240ce89cd814e07624dec3970a1525de1d683af0fe2136422d494983ba0632491c03f00861182489c78d06721d3a36cc37f05e20a8c18e4301801e059c4de809484130bec104831c855b0ce439c4143896e063a08ac115060227d411f892305e6047429a82ad07b2050c10a8976828708fc4918143118518361568534845b20fc51588348437213410d822d0ced161e24f8a2e822b04543ed87e3060e08fc2c087d90b0e1ecc2dc890d0db218343e8847d0fae25244f34587822a0c1c11f82f713ea161c08e89dd0e961f722c0c4790fa1045608a878f0b020454385878f060e08fc19283370f861dc417b891311fe04741fc8018822b04542c08307047e0bdc0a18a20864f0c1c11f833d064e1d6c3be891305ee27d42c3811d09ce19922c0c307047e0ce419b85810e720bdc48989f50b0e04742738654822b04544e689ef09020194510ca2111852916078866494430c1c11f82f7023a1d2c3c849ef88f21e124e6c47d0f09250635c891c921b08fc4a08726822b0c1c11f8325066e045438b87cb0ef20bdc48988ff023a139c3274115921a045419b890d13de11f42ca89cc93df0c1c11f8a6d09021db448982f700ca0474461821f0cf904562d586c30d4a1aec43586b9060e08fc170813308921204032811504a60aec1618539009606dc04a49e789b226a2381c4270e0526ce443868f075a16943f8492d807e010c4be87048ed31b0c35286b9110e1a3c26c87270b4a25b428485b50b6e0f44201892c822b0cdc443868f0ede1d8c3b484d90882217422d83d10cea19e431886291366142c20284930c4216d448587270a7e0d7435982cd022926ce22081c7072e26cc39387bb080e16d433f49d380e219f24e6c33b1021270607a8736932b232c3ca833f0eb5226644c8664931f071c285491192e2011c3ca430582820c123d3c0e701e219da3cfc0e701e2196239bc0e701e219f2288c1950072131c1e5437982920c160f388ac80571cdc53185a30f5a00ac39981250a221e7c1bc83048f3f1cdc531802b0e66168c3d68511024a0c1c46a87c7064a1f7a39bc5a30f3e08fc39b8911024a0c1c17b47378e6e1684015872f060e08fc3d3837905e51e9e2d087370fb21e9c1c188fb864a1f023d3c02b0b4223ec397479f8e6e1e9c015871f0f3e11e41e9806506361b1c1f2840d0eca13d42324911805608fc2d0872f11461ca2420c55d051d1ec6078805303ce053a39bc59f00561cdc2d088410f622436092824a91c70c1c11f82f082eb01b40ba42f9847e0be41294415882a132246cc1f303c60252433c0f110cd23360f38094918b003400a80170ca51ad613286b49037270440d489d801a274a41cc1610afd202e4fa898f0ae91b3e11b88c484970c1c4f7406180b201840a985ef0066092a2f9c22f079e279a2f6c0e70cd117764668722871317f447f42ef8aba06b626385f2805706b401585a3149e17a41c48a630f5a13bc1774389805606b452785e90b46297c27782ef0f3e11d448642ef86f21782094c5e50bb902de2c9883a805700ac4ca802b0a22298c0d687df14860c942f287c70706239a015c02b14d6168c513402b835a) (ReplayFast.packedGroup 6 0x1f720a4c7e1093a16b43a086f30fa604cc02385ab0d721b0c44386a513de13643ec88230aea1f720a0c1cf0282052434486268dcb087416f468982ca239436c865d861a1602313c165107e0cfc3b7414988f218340a4814a8b030874176414b80c2087416f80f30e8d018609987950e7612742d581bb12e21aec2c78823050a21ac2268665076e0164030879082930c340a3814902961e5439d858112e2208c14286648c1b18343ab833f0e7118364ca860701e60b7c4ca8223042a204419f89e710461922303c30d1329050616b89fb1196183453985f3000e01640788071043e0504303460d85ae0594515460785ae27ec4658a730b0217ce4118285067619da2c0c21f01d5073e3cd87af0e7a053e0a7833b0ef603cc16f82250f55053e186833b0ef501f60b584b710cd001600285bb1126294403e80050fae16041ac87ed0e0216ec022878b123a19744f586c5064a04240e7866b0f7e1d3419b876d121a053a2c0c5bb112620b41ac85bb0f1616ac35c86c5064a21bc33587bf12660ce4084874d104629540a7c2190cfa1cdc0038059043e01c43d8814f0af306fc0ee8399012a0ac45044005800a1092240c16b096e123a119c1fd046510962c987dc800b165c00241bb86b2247435c888710de010436186a50d7621ac362866b02ca229408a4005800a0aa2040c08109ba06ea08ac359015209441738115039e273c0a1c3990286143a154c5930f210456173811505d1094626e898e83070e6428782950849050e1498424800b29441ac807d0b760114099891d0d721b14437866b126604240a1833702ca23ec3b78913043224342c982a90f3e19640028059043e01c4248814f09f6064c0df816b07320034158894e8287294448e86b910de24cc08486c906b2010436186a50d8a19ac443833900fa16ec022813308ae164c516846908d60cdc2dc85b509a6060c2eb829902860aa4002849103761d0c3da8867043224341da41bb88561cac303894482871d7c0dd831e800b0d6448e86b9110e10ac43786c91266010436186a50d7621ac362866b114a1be40cc8117000a189c11882070153075c1cc80a90a1d01f62dd807d0286224c3c5414380fa050c2cb877e8287294403e814302ca165c3c6416586b205920a1c07d08f2165c3c241158856045422785891282174c3138299040d045621580c3022e188c3138619040e039414c80230de901f652885bb008a1a2403e87d70e021fb448e86b9064a21bc3df89330d920ce4084822f0e9a086448687370cfa016410f80710b2600e427d811508f209441e089eb0d0e06fc0a14115843e01640388039000e20f408a407d8d1229442dd804502661ee43e986f30b561ae435d86c30d1e21ac352858109021f6403284d90b0e17643a085f302260d7c1b2860d0f66124410c890d0cd2087c078807110ce00e427d816b07821b92002c5f1000a17dc3138117010201f40cc85790b6a1caa3dcc7b9090229441ac8689008a247435c886f0d9208bc0b2825185ae16ec48988fb04a208643cf425180ca0b5c2dd891311f608644868659043e01c401c84fb078209445268149028520f60a4883d07960aec4a747b988f2294434485bb008a0ce448e86b910de24cc3648109045e164c3a383250f72238410c890d01e2191a154c2d70b76006c50182a904322434329442b885610a42eb48e18b761d1c3dc8219121a23843238059043e04540a4890110791a2634487d714ab0cdc3b6468994a204cc52a83370b021f643ee85ab0d721a3c26c85d902261aec43585870d861a9437987d30be60d94344860c8be713642f987de94ab29443b0835914aa05943b74a5588f21d9a109c21f042619b2528c04514aa01143cd86ed0b760ce4528873d0eba0c943cc8219121a19b410f80f100e213ec53381950bfa077452e8094828305040a4883d14bb0aec5044a558b2e1dea528c3370f3528b6437888712f21a7a1d8c7fd0b5a0ec2495c31d12560c8a4fac5930ee523963ca878d0b5a136447249eb89b20d6449088e50d721b0c2c585b50b6e21bc34788870d4a0b9c29585d70a1a0a6436a49e78eee0ca43af49cd878a14ba32ec65d0d3d17ce437868f110e17ca4d8c985133e174a4c0c5d70baa16dc4c249458f9a0e624a0c441088a045a37cc0d70df124ae0d981728fcb03dc3f245f38d2e279c2f985d6921b039c0b3869b0646099412e838f031a063c03b84b700291b3e36787049187059c50380148d13127434445758fc216b4102854d008e00ec51e8575050a2942456c3590c7e2564472486781e228b207cc05b01f1208e07385108ed30d043d74607838e181a37ac9810ba5010601f804105c91b3e01f865d12551a262c987e08c1b142c4e685088bdb03c42f64575850a1bd42888669045601c4146828f032a064c12e89248a23047c47a441590460f421c7c1af071d050e0b58142814b029452a41b78aca08bc29b416588ae247435c868f110e26cc4f38727084e0f442da85b70ed219d424d8620822b01c428840eb80e206540c6803909161052022c04502ca011408a85750f2e0c1c07589eb118606da2bac04502ca011408a81b70fc60ce43ac830714be238c42741b7808a214a07cc3c500c308ac4334045860e03e4022805f00c208fc2ba81b70c1a0252030c0610723166c42540f980c20c1c08a80eb01f2))) (q (ReplayFast.packedGroup 6 0x57e243844502bd08b621e8094800b087410a82230c91000e00285cd0726112400181cf93121e3a0c1c41700710506437888702820b3a08cc2a90f2902a601284528103060c3ab404585fe1eba018c0310799007634089e8800b17341c98449000a000c08c81cf008a0d3c1ac801d01020cfc3d7891d05fe1ae4362868f0c1602a4116810905e902a617f82f50d02042409389430cee034411182de803b0d4c1ac80a903aa0a54128849d0b5a16ac35c88870fd60072128c35306b21ddc16687af0f92087424f82ff0eae0b7c14280ed030703ec33b40a98e6a1c6c38f87210682087417f871905be0a143384081867e1cd2022c04503aa0a5404085ad093a247435084d70d721b1435d86c3110e19ac43586a5114a060a040c1d5052a1ff441282cb123a126c24986b90d8a1b0c443866b0d4a0202022c7250db61cd42d6849d0b56081435c86c50d86221c33586a50ba602a4022825105250b360ea829505990bbe35289c8839f1c743ca86e70f021e1c0ea85ad093a16ac35c86c50d86221c33586a5008a00740c1c2510305018603085d30baa1a4c14c856b05ce163c1e440618b1616240e782e7080e01842eb42d9895a256a08cc59702310b360ea85ab0d861a943ff801c859707542d586c30d4a201435c888708561aec43586c50cd62294287843701010a5601e89310b55046600182a8803b0d741ac81d5123a1b1433589a50d861a9435d886b0c16142c28780d509b210e43c48625023204ec09b801d09fd02061cc82b70101097e2cb871c8007000c00287230fb61f5c12f82950fc2037c106849d0b5a16ac10286bb0a9a21ac4794295800a1f6c39187e101be048a149c5511309097e00184248423272c09d41ff8ab209941444107896e2862050c49b086e143a040c9a5073226c426e87cc807f218c4ab4003807e29bc01f82d7000a177419d89d9147a011c06f88470ffa1c4c41281d50b561ae4362886f0cd6182c4a1813d020e0b6400f800306b20b9c2a580a10101000e0ea80df0b561b14305813d06761ff43898825020e007c16c89430d861a9435c8715066e1ebc12f835d06b60a4c24d8003012e23fa001c35b06ba1e244cf86250c72084400181ff023211043594293803e143c05184fe84bf0cec3d7820d0b561b1433582d70a960ac438a88ff0c3a145c428823f0a69041e06f85ab0d7621ac0ea86c50c1604f443b860905ba126c08341838306174a01fc03f0285073e2c485b50791053e09e89930731050e2c98842807f0b5c01f8593140502060fe82930ae500fe00285ab0d7621ac0a986c50c1600fc0a18a35064a10742d586c50c1621dc33586b9110e21bc04083590d9224cc21581cf03aa24f406f8399014222dc149801f03fa15ca040c59309360cdc2d586c30d4a1aec43586c50c1621dc33586b9110e073c0ea893d1476037c0848773020e0b741068081069e1eac1f8831f05ea0bec0b58247129e2312040c01f0ffe028412f84dd029e020212fc39904be000c1088641134a180212fc2cb0e4e174c08c829504bd0b2e24d85b5133e1cac14a86290fde175a083c58f05960b3449c8021020d050e00285ab0d7621ac0a986c50c1600fc36186a50cd61ae4443886f008a0bbc1ac86c9028607540dd414384a2050a177ca350b561b0c35282510d7621ac362860b0df2073c0ea893d1476037c304850f003e268422988010232188c0ebc61f0775073e00281bb8b261cc20d6c93f0a5d05962db84d70ba9054e1d783ab0fda24e4392414f8b6a175201fc03f0e0228ec36d40458b6e135c4de85d4800b0014022896912ca1e5a022c005008a165c3cb407d808225f2022c0050fc6011419c807d0eb104561e0803880fb16ec3f18337064a1de43e58219121a193c10f807109f601f41778542808319d41e84005800a010408a87da82831f9c2e94115908e0d043a8833b0f1e0c3407986e511dd01062ca80050082165c3c74041800a01043ed83250f8501060028041008a210c3ed8339066e1d443b8890d050a03e400c4041808a00143ed8339066e0c943a887710f86243414283790032016410f859300e200e41e584170359001602080050b321f72030c299133d0106002859d008201140a08061022905060028141029716643c84141800a01040a041498b3221320a0c33b13b228f402380f5050a144433b8059043e01c401c83c310210456472877a80c3289c19d883f09b20d6416486cf0b561ae4437868f110e26cc36489eb0a5616942eb81d705321c0a020c595000b001402087d7106a0d043a6833b067e1e2c32e876c8083001402280410fc205241a381ce808305040a781bb029e01040b286d9145620fc18680f305be0cfc10e876e8083115c0a783590266247435c86c50d761b0c43788870cd621ac35280410c0e15e4030830d043a052c16f806501a2054c4af87f9093a163c08a4579923a1b1433586b910de0d644ec833b14e624cc38a85f3021201640788071043e1ec42bc80ea8c0f18344ca860700ca054c2bdc33f0aeb166c3b941538eae03cc16f8153042a088c08f8676829f1e6c3d7814f06821cf20a7c14f0f5d05060a0862703761f4423c857a83771a2419c849f02660d0448e81bb0f2a1aec2c7830d043a21ac2ba844e8d130d0419e87768c4f1da43cd457581a20b7a0a0c141029305240e7c77f0b36) (q (ReplayFast.packedGroup 6 0x4437b826504ba0b3438588bb00320254114805501d50b3644e84bd00ee0b340ca84ef01f60ed423384750c8d0046477876f09de178c153854904c618cc00884bd012a10ec29084750ecd18e6211890f111d15e617f88d484131ea448385790cd901a618f81630d360c743b8875d0cf6295c10480950b0601a4324461f863a0c7c2dd89fd0d36058c17986f704ca187c33d88ff00da18e445d8019016b065411489c701d602d430e463993fa1a6c18f81630dee0c74132861f0cf623fc0368627059918a62cd89e8859b196452680fb0599189e277842307720ff230fc7a9113a241c28842f38ee21dbc3ae84ef0bc6160c17f82f280d3108c2ef80fb00d2144c0ca460d8fe21c144444607897a01dc36e45838a9225821f3c00306ae0f9c087842d12fa1a641d686208407160c10182ea870303741c045278b42149a11ac7eb0b5a2092105c235041501d6003806b00ea02540b786cc86b7003c07689ff06b60de22f9c19306b6063a2eac20d0c1110662e985d505321a4a018c4190061177614286568b4b0e4c2cd89f88b031e4c1e9878c8a57126446740d3800620c2062c0d3018a04da1d7c077075d0f2603683c90d6d0b9608782e48283169c0a042e590de1a3c172442b81fa06521bfc0ef01fa00621a6c88710de16e44bc84f085cb270c4aa41b7821e21bc1bf81b705c904d626184b51185000e1a68045026a14ac215800301be0aa2215c59f026a16ac362860b008a0d3c1ac842b01be0e5c09b810914d215a42bbc593109515a611f82fa8a570ce4215c34d055201121a6c5970089000e2cf81350b561aec43586c50c161edc3fc81350b3e16ac362866b03a21ae4443842b0d7621ac30580030a0201142dd834c87730bfc4a6410588ea04121bfc5a710de221c493895484bf11d415740458b3e0112093c12711e904d62cf813506fd086612f82a8826b14ac2e68003008a04d41c9821903d612fc2b483b913e915a619b846c8433011410c822c8773243414285931452194a1c0c3b908a50686443886f0342067c48482e884330ce410c4135826a0dfe022821904bf0c94378421988da011209ac003008a14ac12f8135066e0c1c10c87730ece1ce43ba847f00ca297c4714135808a14ac09a838106fe165c374809500be28843c9452b83760112004c3f50011145e07186fa89af159c2bb44a9805628b2004c08b00110b662d682d885f30c0c17c4487850a20aa242c02b11150a4e186829288ef0c1c405431b88f20c6a021c0430e050c9e015869e859700ac34b40f381e60b2a176c39312210b4618582ec843316ec11684bf0432164c16888ff0bfa039c24342d1801e0b4212fc0450672097c2cb83270f2511b62cb82a888630b0c49b42d1800e194a116c5930ea504d612f8307129a165c3c940458006140416887130ffa209411685ab0d721b1435d88870cd6182c435804501be04d40e88339069b0b642ea87f30a2d04d61a783590f5e04d40e1c10905f608fc428413581be01862d586c50c160e5c09b404585a208b42d586bb10d61b14305866b0d72221c347886f104a1ff43898795008a074423b87af0386018406e8135021e255442b858b122a13842e985690c2904d638987fd104a16ac35c886f0d8a19ac3ca8045110e182c35d886b0386018406e81d100061404236810d026a0e644d282b50c2a15cc103861b122a1a741a682e7062616e410188ad0d66110c218446d8b561ae443782e5045e11b20e1c1d1000614040e580db088a2694087810d040e1a743fd85d5130212a44ad40618b561b1433581d10c16000c28080610386236a030c5ab0d7621ac35c888710de018223bc2d10b561ae434782ff10a208fc17b810908da25f41e7887c88db20fc42888a3102111160e580db026d01161a783590f5e0114222422d85a2000c1c98735090a1e5446589d9008e07ac10c87a710a208b441f83790cee016410f8071007206541db84d6845b11dc38a881100ca228c1e983e5047a11b4116448585a2209a222c94d10a10b4619d85ad0a5616042d586b90d8a1aec43788870cd6182c43588730fd618fc2e988af0aca159c2b481d1090a037422287810f2614d4117823f0ef60b9417382d10ae5137e112889a888b160419f852b0b5a16ac35c88870c7e1aec43988af0ba6159c2b486c50cd60744305886b0fd6121406884df0aca1a3c437859b109620343d5844512ba20ea26fc2ff05be087400287750dc61d8c11f84df128e1dba242c7f3090a22420e8c1d1056e0e622c0c5ab067e1ae4347834106b20d3c2c0877b0f261e1411f887d11460bec1e7878d021225f22c0ca1d05fe15ac4a687748af31d9403882cc8ad7087417f801d85be166c00e452b868214ac19f856b07260ca448889e70cba1cfa2b5c33f00060d0429786e90e761d6c3c8878503d60a1423f806501f20b2c4598353075514be186859b052514ae45e871c85b316d42db82d88a2f174c2ea85690d250b662c482d88a2312f449d44d7892225b2256c55b0aae1bba243c0f10ca51116220810f05ca252c22f4425897615742e543cb93fe01dc46143c986320632040c75701da02021d7c85f03210eae1428195031e01c40b3866486f3059c1a9818e86bb27f440b435b80da231a1a9c4b1097a230a17ac00d059b12f40ca42cb81ce2912149c7530b021dca128c59b0ea5) (ReplayFast.packedGroup 6 0x1e001800714160e5c0cd80df009e00ac00d834f06720c942d586c50c1604dc084810f0386107422b8569010e1d520e1ca69003502de213842901d5021e3558a57047623f44fe82470b06178c2ef85e507a9013e1cb801b016e000c00d819b01be00ac0e18339066e0c9414a827b0b561b14361860b0d4a24f420e834f026e0424027873d0ad21d52027c087069e04dc084869b063a0c7c0b1804f0522080c1328213048f0c74132831f02c615a446a8a570cf60ff41228247012a177c2e2861c84271d94376855d012a084c21842038eba15a43ba404f869e0c7c3ff804106d6013c101427b8386066c015832506720d3c00d88e901be05842d586c50d8621dc30586a5116e24f400f822d083a0d5c1aa834f11be080e18e816309fe025c4e584d30bc60a9c2c9870f0129070e1a7801b016b23a40a1406191ce13bc2f1846f08d211d428c851f055e065429889b68037001c00d819b01be00ac1a783970b561b1430581c3026d006e0cd839313b2001c3d7819b00c2043c1a887c906ae0d54412871501be00ac1a78393016a211c0ea85ab0d8a28f4305831d063e258c12e81630036025404b820280c3037c0158060816b001c3d783510f92066c38a834f072604cc51e831d063e1a6c37b896304ca09740b180bd016a01c41ae809504af10ec16186a884131d143164207842a088c329420389fe04f20fcc8270f29066e236819a8347043c293419b800e1e5400388268307110c227416f8eae12f4423408789ea1202000c0870c9a17ec308813d02de095c000805082df081c34e87bb027a1fe421f850d09fe008422885890b1a09fa0b0c81d0b4607543ff8a490b5500d638485a303aa0a52003c003006a001c3cb80030b760e4c4b440358676001c01a8161069e1e3c2dd83930bea05bc4904161867605820b7c5e10d86134c1774035867600d2020c19b034500d60208007069e1ba42dd834112e22654355873b11e223fc1f8828500da1a6c4fe885f0dde199425e843b075600d4013842104f602fa0b0c007008201a63c987850b0221f2020c0070b760d3c1c9839706761dec2d185ab0d861a9402080690f1d010619d8007069e25c41a0873b0ef616ec4ca82850d36199428085a30b561b0430286bb10d61ae43478787072e0e5402085890b5e16c42de85bf089a05843c6810f0a4e0f9c26984031071058627781610305010619d897106821cec2dd8995050a1a6c33285a30b561aec362860b0d721a3c437801b0f021b9c0fc878d0882043c4be813702de01020fcc33b12e20d0439d85bb132a0a1434d86650b4616ac360860500e21ba427785e30aca060c2a6879104560a34147825d10be0b0c038822b051a097404a81630ade00d40c641838afe10d43c987910f0a0f4c4f8416f937e056648a82030b21045640c860c800f0d3c003810587720e42003c00706a22872003c41d000e0fb41f583e9010a020c03f834f022a20740ea87ff0d4622142d585a306820cfc3a48105110504560018829084e10a4075881907da0fac1f48085010601fc27785e3067e220c08a83410e91045637e89fd0d360c7c18e8163054e152404a885f0dee01b446e82f50c8903ae2d083df1351015e246888e800f0cfc1a0834f00060c7c18e80070e2e1de43ac86f704ca09744fe869b02c6193c2a1809501f601c411480571025001e0758007069e0d0428083970b760e4c48c86c30d4a01a64e284d300d103ae1a0834f0af603ac082c6f70c52166c082822905be0bfc3d541058b361bdc34d865280af015c08a40eb869e001c28083970726168c2d586c30d4a271403ac4d30b7601a62fa85e0801f17d42ef4007867e0d041a78003063a001c38b88490ef21d6437b826504ba27f434d864f0a86217c3034007869e0c7418f833f068204cc003800f0e721cf43a8826504ba189c03a400f867e0d0434d800f0ee21ea437b88bb003208a417f82de801f1a6c4fe831d063e0cfc1a084490266003c37b826504ba0044034845700eb03342bc40698cf6217c30f40118dda217c104400f863a0c7c3ae867b001e115c0668a570546217c034400f85e60c72003c34f063a0c7c19f8341072e000c09982e106aa0d5c05e80110e861b7c39c875104ca0974082874f147e11040878007001e03040b68095012e081c34e85ab0a4e1ae436286bb085a21bc305886b0a5603ac010813a800f0d04008834f02660c7c17080bd067e1ce43a8831d04ca0974082874f021e110451f86f70dbe1d0c1ab835502b20e5c0018655000e006c11480750b56149c35c86c50d7621bc063860b01d604dc09d809701a2013404a80390e8e05bc1e086cc820b13bc2f183fd020a1d1a008c133069e0c7c18e839313fa1a6c0b1801102f605f42bd86f704ca09740c1834f002215ec2cd831d04ba1c3c42f41838e16006452581f9124a08a405981830c3902d642f80070096196427788e70a3e119a008c34f063e058c34d89fd063a0d042dd84490af61bdc12e80110e1622ec00c809500e202d2008c34f063a0e5c1aa8357002215ec12e82650b52043c2208457063e058c4fe81590006149c2d586b90d8a1aec437868f018e182c496845f026e0eb406880dd01d6025c04a8511080103ae10385fb0c2a1a742ff8915085a080c2d8859080230c7c0b1869b13fa04cc17080bd063a0cfc1a085bb0892))))) (q (q (q (ReplayFast.packedGroup 6 0x16b43e3837310a5008624f85a301b616ac35c86c50d761b0c443860b10d61a9409e813711421eec4ad850b048e028c086802108060eec33786170c0217e421f83651191091e24f8952848b0ea41d2837713210876183811d145e11da10cc851068a0d1c1978a430eea1d543e381f109720a14104865701de0de2104c0710855080e034819083ab212c2c98a4283a3011c51e82850bda0a140ca818f00e2059c33441cb891a25420e1c10f01be0b2401586850d1a21bc43b860b13ae0bac16e8139026e010414b801f013e13fa08fc11f08d506d61d483a303e622c20b0c3c3077a291a0a9c02b0b421e320a7c5b911ad04a64dc87d880c3110410480608227032c18f41118b321cc207dc5a50e610336001872c816b0dbc33140879162279203ac2650d4e0a2a034c7bd04ba286a030c0db13c5015e1fa83ff0ac100f6220885d08b6044420a403788ba116c0898042806b0694193401d821e20fa00dc4b5131900460388039078e0994143400f842e0932003c4c3096a292a000c0010006001c5068796800f000c0008964800b03ec076864e80030004007821900090006002800107060c7c007800700221e0c00e80348023001c0ea80010706001409980b50021001e007800500020e0c18f867b000e006c01a88f107e20074154802b067216ac3a886c50cd6182c1cc8a3b0562042446a8a570ad209141fe84230c7206d404a890f0d6201bc420401d8bca10944f085e10d62015a00dc00f00020e0c002801b11e2091c084827b0056037c43c401b8002003c09980050022115c00d838311d20b843b8875b005616ac362860b14760424101401b866e01a2008c383063e03340434001800a004400081cb045900060088313000a001c007801b006e013c362866b0732007406d83390ef600043c7401d800e013c362866b07320acc0e886bb10d6182c43b86b910de007439e4037872604cc0078311002200140038593009e1b14335860b07320ac43a980db0672111409e877b0212043c026891309de070c094846f0a62094a01ac01b055a1d6a00dc33d066e1cea000c2b70566000c01a8161123e1ae436286bb0d86182c43586a5026e043408780008023001400d81d5028600142dd85e5097e164c008803d084a00dc462403d83f20cdc3b9401b872604cc0078311000a001c02786b90d8a1aec437866b10ee182c435839903a20ad4159801b14d2001400e85e5097e164c21280370022231200ec03d000e112409981610552037c242893d059622dc0a9810d021607f400f886c8037001c00e875b01be006a00ec75d066e1dea007c597000b0e4c00289d903f20d04006c2510e75001600680050726011c0fc400d800a0ca420e4005800a0cec1c98a3d00560b5c0038133001a211c2d581d50d721b14437866b10ee182c2a58a3b0562042400e838311e215a44b18a150f3a003a00ec0df05ae001c1c98133144e0c4400dc2cb116e08bc106814e801b001419d8715072628f400d838311e20fc447f89fd12c6217c006806d04ad006e002833b072628f406f802b05ae001c2248133144e0c4400e85ab0e2a23ac1c3838505ae04cc35c86c510de21dc4eb82cb116e20fc117820d09de28dc273801b04be040a00ec00505ae0e4c0998311144e28f419d802b000e26ac4b18071064e275c0848061107d001600282e5000a265414a801189d628da002c01107061a6c0bb82ff000a0072008c2ef050a00442cd8177043a01d41c2838704fe1c5404082ae84ff166c3d58387070a0874142859b02ee001c22485a3123e1ae436286bb0d8621bc335886b0d4a09fc17981d5093a27241cc850f09a60ac41668109021e0bd404a806d0c3a1adc2a68319040a0a440678589138e11341fd83b700a90bd6025846f0e0d0bce1c383850e160abe04a82c30c3a1adc2a383190522106c2af427f8d861a94362866b0d76001c06888bb03aa0abc1cc4075850a05dc18f831d13fa058c12e826505e60bd403a871512c6020413f881685eb0c74132825d063e058c4fe869b050a05dc37689070cda09fc3b24075923e1b0c352807485e70c74132825d063e058c4fe869b050a05dc38588bb0032292c13fc09500e2015420b827e80eb0e4c03a89c8802305dc1778011070615aa008c2ef043a166c1798011070a0e1c387801a838713bc0e1401b812a217c16183c880230bbc179821d00360a14280859b02ee0c7c18e89fd02c6097413280110e1e001c04a885f123e0b0c03686b90d7618740ca886f10e6153424884bd102e22742e1858b12a90bce142859b02ee27a2177c59b109a0cfc3b942e58f1e265413d8795093a07544ca82850dd2001c1c98133070623ac188877b009e1ae436286bb0d8621bc33586a50a96143c15780d1059a042447a83f90cc90b362d182e90b1615f410242af893a143c2be8a0e852b0a14374825f0cca01c410f8a5d10be0a54475827a852b087c03882c30c3a1aa435b854708761bba148c193015a063a002c21b067e0012146c875012909fe142869b063a0c7c1f9825d02c6293c50a427b850a1ba434d831d13fa0c7c332825d04ca1bbc0b18071012a0b0c50a8411082e1aa40bd805484bf059c1a9869b11860e141d7405580aa087c01c41f988da07e2109c0db13bd070e237825f08d1066e2d482e4809f16ac48f802b0ef5006e0b3835306b5) (ReplayFast.packedGroup 6 0x1a21dc4bf000d10ce28c8006885f11ec00343c18bca001a1bfc5e9000d07c60f8800686d717ac00343118b56292445342bb8b26208213fc10f08c109de2ac836a801f0d7c0074149829220d20e7c1df07e60f4c504414384ee0f02090c2c305760252003c1cf0286001c1a3875080330adc4d74007885e0c443ed817708661f0c14280190242001c3c74121885e22ec50f4019885e0a141f9806902ce05f40908018800f050c21782850fb60b04044882f06fe09fc00c821f00e208241438265000d09fe0b3827e8867073c197814285230a441d5818e862326243c7833b028509561888254886308e44bf442f908610bc2cd878e843b0e8410e818e885f050c1a28770885b0c3c31e427987820f4c13c81630405047e15b811e885711cc051442987320c7a213c36d063a24a4024881f053a0fea212c30306da0e42211c3a1063e08760b183fc8287050c4234175860e08744f98477060a022c0ba4267821e13c20f1c2b3036a078c1e9420b84ce082a210c01304c20a144954245821e0d941b3804b88c2012c021404980920912065c049019505ee024817a85670124159428d80920a3214ac0490529097e024825e840701241014075809201d2043c049010d01a6024806882c301240b0430580920c120dac049036910560248432880701242f9438980920e22200c04911b10be602482f887fb01244c843fb809224921fcc0490da10fce02487bc87cf01244ba43df809223da179c04905e50f56024869087a7012432843b380920eca1e4c04907f50f1e02488b28787012442d43c180921a9a1dec04907e502260248088877301244cb43b5809217ba1d7c04911d50eb602488d287570124463439f809223fa1ccc04911610256024809482ff0124207841b00e2058c0bf86510d160a3c430825d001202520cec4dd033a142a0a0c47308c9036606c897a801f050400741b7836e003a1cac569001d0e464a6800e86f3238c007436b8d6a003a120c241001d0c6e18d800e85f30be4007424b8496003a1aec917001d0d6e512800e86ab220400743538ed6003a1a8c74b001d0cf6370800e85ff257400742f58f46003a179c91b001d0bbe482800e85bb1b1c00741bd837a003a166c999001d090e121800e847b08f400742398472003a15bc3d3001d0ad62b8800e856315b4007423f847e003a157c537001d0ab6299800e85530b041d3427b861e0e920c1c4990305095e29c800e843323e400742119146003a025c1d30421012602580490a721c420eac565030314d400740a3917e003a014c87d001d005e00b826c801f003c42283910f2615dc42882191066028c1c8879300760d141a3832f0eea1d5401487c681970c3c0da83a5058e22c2014c00f108a00a405187df03ea0abc0c08194814715dc1c887930726290a014c02914b220ca014c57710a21ccc00087df07221e4c051800f108a1c441a3875503e20ad43ba8029073e0222014c73300021f7c007884507221e4c2bb8851068e1d540f8832f0f8e00ec2248711030200a2051ca5907221e4c399800f108a1c4441980010fbe028c2f58851068e1d540f88433068a1dd2051c833055a1ccc00087df07221e4c3888347065e07543aa4029832a032c101400f81461ccc1c887930aee290c42882b1001e0d1c3aa81e9065e1f1c1a28775030206342458949050a059c32b802908360ada014c7110ca20604007850105520a2c14784c904ba00a420780bf0129028e051800f0b8e003c1c8879310a20d1c1a287550eea09ec20d8257106612d415bc8b50aae212a12bc00f04ae0e443c98851072600ea13dc00f04ae0e443c98851065e1f1c1a28775068e1d541c982a9007620ca051c00f07221e4c0518257072615dc4288347065e0d1401d87550f8e1dd4154883284af0e443c987df04f6290a051c00f07221e4c20d80a3116a095c3ef8a43000212cc4194257801e106c05188b507221e4c1c9857710a20d1c01d8755096a20ca051c3910f2600ac2d586bb10e6003c24882b70146095a15bc3910f261f7c52183370ab21dd213dc001067220cc262875483ab10bc3e34181850a1c4413d400f801e212a0a8c06508f2055a090c21f14b9003e00785991065003e16e875507221e4c01587110b561aec00787330002037c3ef81210f8e164c428849d141e0d142a687750582097c2194121859a0602007c3910f2607541c8879300560adc16e87550b561ae4437871103d20c3c0a8814d001e04243d68327069e063c1d081b11321003e0f48711029a04844c8800e85bb0e443c9834703010ade1c8879314b20adc0ea884b101e088416082dd02020b96032830f04a90b7615b884b14b220cc1c8879303aa0e4c388859310a210cc166817b0f8d0b361c8832f0f250ade3ba82b590960e443c983450303164c42840cb820205ec06581630302040c328803309aa0e9a0bdc17b00d10ace1d483a5058a22c2158c3910f260cbc1a283470f8e1dd43aa82af81ce03c42ee42ad8aee2142154c2850e2204d426184b50cae22d40388074851b22c405a828c852b0c3c0da427f826a063a007c00f04aa089c4ce8656846f01644f6400f846e003a13dc06d00e222c434d865684bf1ef4034825d02fa0a2a12bc8510aaa212a128c5b91119028e2a685c30d7e028c31d8852848f153435f41c1821a070409b40a38b66)) (q (ReplayFast.packedGroup 6 0xe141c381e70601052e2ca84ee82730b242d189ab12a904463a685990ea503ae08784411272037c45b8139026e009404f835c814b066c1e781b6813b168c17084d9013a0d641b38365034a026c16485ab0d721b0c437888707621a94375804b026604441a380a50942125407581bf02961432075c5a309b2026c16481a50b561ae4025813302220d1c04e835906ce0d9436186a505c221bc37580a5092203ac0e8874081d7027402581a501d5044608881a5013a0d643f0804b0266026c17082c90b4616ac35c886f0dd61b0c35283b1110e0d941b384d9037e07a428584050a1a1d5c24b814b89b210e40c584cb121504460d2809d06b21f8402580eb869e173414f827a814b029c0ec850a8087026c16485a30b561ae436186a50d1e069404e836509b2010c41a80370b561ae422084d901d60ec424d8493110e02941e8890b0cea16d426240a58b9e09d43594043809604cc04d82e10592168c2d586b910de1bac36186a5034a0ec4443809d06be0d6426c89f7068e080c02187d70e9a1efc05381e9092202941a2876c814b0a14148404b8b4616ac35c86c30d4a1b14305809d00960294122872c814b080c052404b80960442021c68f06ca0d9c1ac84d9008607642238405130902962d185ab0d721b0c35286c50c16069404e82450e69026e26c80a5034602741af814b06b2073c0d2834f01d6026c3f087c90eae1cd434d821b05a102960a5859d09e5026e2d184d90b561ae444389f7013a1a3c0bf845712ee1b0c35286bb0d8a184c43785ad039e0d941af83590086029c04d80a50942125411984590b2209d629f83d10c620faa119c2eb07a219d433c861b098a190c2a0853d069608cc13a42458d1e136412241cf82960abc0e784a51125073e0a582af0b4616ac35c888709b2073c4fb8892839f02741b384d90b4616ac35c868f12460d9436186a5014e142c0e6845712ee0d640e7804386ca0d9c02142af8b46136404e85ab0d721a3c36186a506ca127c01b414b834a1e54101814b0f1508ae15f8400840702741b2836709b2168c24e85ab01d61b0c02186a5014d00de0538441006d07960c7802d0321069604e836506ce136422b85a30b561ae436186c10d1e221c352860512ee069448585890b6e16d422d8043014e0f4433a84c5080a102c50241cf888e062a0d2c4d90b4616ac35c809d0b9e164c2ca82f5088220c2053c0a70a15062e2b389850daa101428484a303b1012e04e836506ce13642d1810f123a1ae436286c30d1e182c352804a82ff163c171845c813b168c52984d90b4621bc34788870e4e175c48485890aca0b9c22d822f079e0aba04dc09b013a1432053c0a70a11029626c80a482f70c0c1b580490a0207941fe83a280ff04dc03f8138822b16b431f85d305d2159c0d284c90d9500162dd832f068e29043e580050eb101d6214816d0129009e1cc83a6800b0a1400283f707fe230c327807100e900160028279022a05ec013854302d6080c019c06d0851009e14280770322059c0b1864f00661a2c013828f04ba104405f8094822b0014142848700d205f40b381cf0c9e08ac427400582fe01a41b8841b0a861224002881b022a0632002c17f00d20e4c0c5800486e30dc4481839905820f921b8c39306e205fc190827d07e505fe0b5817f0a850fce0a1825f072600120bfc28502ce05fc32743e5850a0a3c038869b0c9d0f8e015896680eb01d42ab884e86e30a143f1839900da0dbc1f9837107a6001418c816702d6193c3458542800b0a143f1818d040600143cb83e50a86130c26383e287cb041c25a83e390aa00ec41b437987ca10341f1424b931620c208ec24b023a0de2289c1ef012914461cc831c8a1f0c241d183a5011e0ff2280c3b903ee0122276c30907460e940f283fc815b0a3c14480ad035f06bc27644ff83ca07dc04a44f38b3620c2277c59301a513b6152809489d711842f044d580c6093a148c9c1050a063c0ca816713a5076e0b5829080ff027c0ed402180fe00820e1c07f0385133603f886885b301fc16c44cb80fe267a0ecc07f03b10ae603f82b886d301fc1b441db80fe076a1f7c07f07dd132603f8602898b01fc31044bd80fe1a0a1f6c07f0c290fae03f867e87d301fc2fd43dd80fe15ca1aec07f09fd0c46014823f128e0dd215dc23f030108d61b584c4822b01b41cc40b7874a0ea41bb83d2810b1c6c0008760810711d4232407f90060fb41f583e9010a020c03f80b7022a0adc1ae87a10b460c4423a82351052118423242358b460aec11a83dd123d02de25e80b710290c4625e88150576209424e831082830adc0a044c58886172a07bc22301ee25aa25fc239042112f61f683eb07d20214041807f0b3221fa010c1cd004100f62d4803c869b169c1a640378b5200da20ac393082906862d381a0823f11e408f414f8b4e053a128c5a704a1012618180488907140424144bb8a02132a25cc501099112ce28085f48963140426640078a42001a257c525000d12162918006890314a400341f783ee001a0f0c1e1000d07960f2800688ff12c4003447b895e001a0fac1f5000d11c6238800688eb11d4003447788fe001a21ec43d000d11be28a800688db13cc003446b89da001a233c4eb000d1186277800688bf144c0034445897a001a221c4bb000d10fe25c800683d707ac00341ef83de) (q (ReplayFast.packedGroup 6 0xcbc39f84250e7a22dc1a282dd041a0b040df84ff027a08f4026824e824708b43ab81bd0eb21d4c0228741068a13a414f82c1052a26d409141bd845a1d5c0de871901be246435d886b03e6127450b8a0f068a0edc3a9854d07d907ce0de8719045a1d5c197873f00021d041b9837f0bc213ac269874f0346109439e41bd85b21d04116875705ba0cbc1a281f308021cfc16083ad056a06f216cc22d119906f612e81bc82bb097404a410d90de0c9c08682cb03fa168c44382bf05b2059406287e90ba6126c1c0815c87971cd4000883485331ca40008806845720c411587dc83b7076c1e540078532001a148c291000d08861108006848b091400342338466001a019c033000d0396072800684df12b4003405784de015a0bfc17f000d0f2e1e58006815b02b4003427784ee001a0bac175000d09e613c800683c7078c00343f38fca001a1f8c421000d04860908006816f02dc00341438286001a1f6c56f000d0d6e1ad8006851b0a3400342a98552001a104c209000d0ace1598006816b02d4003407b84de01ea034c069000d0046008800680ab015400343eb94ba001a09ac135000d0f9e201800687cb281c00343df942a001a1eec26f0b0507fe0ff800681f303e400343d39186001a1ddc26f14790e261c48006850b0a1400343b9943e001a1d8c6f7000d00260048006873f139c003439184de1ab21bcc3e7000d0dde35780068127024c00343718d62001a1b7c667000d0d9e1e9800681130224003435d92e6001a131c26f04c5096e12d800686b317f4003435789f6001a1a9c39f000d0d2e44f800680db01b4003406b80d6001a140c281000d09f613e800685070a0c00342bd857a001a132c265000d0c561378562861b156400343018aae001a17cc26f0ac101c6038800684c3098400342c18582001a135c26f04d50a2e145800680ef01dc003406f80de001a17bc55b000d0bd62ae800685130a24003428f851e001a179c861000d087e10f8006845308a400342c38586001a162c2c5000d0bbe18681b50a1e0ba6163839885cf027401042e386e6108a062c0df0b1216d42288407004a031216cc2d908310b761a2829b882a001a12ec25d000d0a660748a1e834f0a6414d82ca806b069c01a4287850e001a166c065056e12fc08f84fd078d0afe2da88c0800b16ec002896882631af409882af811610a2064c1550192055a148c30b07bd09ee279878a84eb20c42ca884c84d3033439142418606090212fc3b9074509060db839082c316844c1872e819b1cc42cc80cc828316ac2d1815302821dec3c580010f0a0d4c38e4141923a1e5c2d585a10b46054c3bd87850282160423984f505ba090417786ef02c219944cd8a3906f1088611082e4848b00ec10282790a9a097c0444233850a10fc104865301de0f2a03ec10f137e01f20b7c47f02dd00ce0f8847f02d600cc0c8422b80021cc210ec72f000220b2101c221000d07ee1de83c9097105be0fd844302dd07ee40b843b0d99078619f877e81cb27f41f886ee804726844b6802301c9076625088a8838b284c05383ec835b000438e41a9870a0c720d0c32d0f89048e015849d0b56048c35d820d10d6283c0ec8a16832f0784289418b8b2a28d20aec29907b9012e025872e808720b402187a481371dec04d878c801f16e400740c7856e0cf2062c4cd097a031c31a8315018a065c0ae412f852a08ac065412d86de0c7a061c1c506ce030a08ac47703ea055a054c6f90bee145c05488b681d706641ab82e8818704340d084dd0351001e10189f50eee001c3b640379282141c2828037089e030c08b40418b46053408489ab064d001e0c5875d0aea1d6c2d185ab0d7621cc35c88870082038439c80df0e36035c07182c901a21d8c37180eb0ef2000c2d68761007622bc0f4818f032a0cbc3af816b022a17fc096844b093a12642c883eb0a7e14ec2e8863309a6104c00384770ecd04b602085750eb6035c37180e30ec604542f8867301d61de40c5875d0b4616ac35d88730b5a22bc43585c30a9e13341dd852a822b03ac3bc85750eb60cbc3af804101c21ce406880df0e36000c3b081e90076063c0b5819502ce07ec32480730c6626ec1cc816304d20252075c5750eb60104070873901be1c6c068832f0ebe16ec51e899503d20dcc187803b043901060c5875d0b4606b4020849d010b283c4b740418aea02142dd818b0eb604b41a3875f0e7207c411980410ef20dfc1b983a70d3613ac1fe812f08da23b2020c2330e3606b40c5875d0b461d6c2d586bb141e16fc253886b03061b1430588770d72221c4378347010a0e4c3b186e3022a01041b2807f01d604243b7818b0eba168c3b384750599045616485a302720452119c75b03161d742d185ab0d8a21dc45b820d0d7221bc04283470e7207c4164830f03161d742d1876712fe22540d240858b761d841a080850ec214bc4ca41ad83161d742d185ab0d7621ac36288770ee615342cd875b116e170410681ac8437042410c418b84361d9c0c581b7847e06da10dc18b047e296a0c5c2030eda02143b9818b0ecd080e2cc877283b30edc4d141d187420e8c14f84fe836306c424741b786060ddc1dc83fd10c904960db8307024a08fc17b41cf885e11520dbc83b031620220d2c06508ee05520cdc2f900be0bca0c5c065023905fe073869b075e) (ReplayFast.packedGroup 6 0x6e0cb800c8023119c0024009801200442ca8223000206ea008c00906720034192833705ae006c03681e70072041c00883f706ae0f4c2ca837901a609dc00240118012004400482d7066e0c9419c800d003600e419d803d146203d4072403d85ae0ce40068009007a00dc21d403d866e0c9419c800d01ee002201cc1e700da022c046839300720a841ac819101e2039c07a81cb113200dc2c980d3000a0f0424285e1028e04fc45c838c80370024192801b0de100e61868595044600dc21d80030b960f04002401b8672003400483370036058c04a819f0021006e004831f075e00460a5800480130ce4006833b066e0b5c1c98047050a00243d38011003600e41f38a31006e05ba01cc28502ce058c33b809500e20974148401b850a1e9c036805f06b2079c161818d017e05ac207881680230e4c0238339001a0cec19b828507ee0ffc13283e507a6058c00840098672003419b8393008e0a1419d83cb089200e409a867700e20024519826500360244045816311fa0c840c683af071d006e19b8393008e0cec1e58449067200245198265001a0a1401c8135002319dc038829080130cdc19c800d0726011c142833b079600e409a867700e208240c98053016602ec05c803d050a00e409a867700e2006c1328319102e0024008403d8672003419b8393008e0a1419d83cb007204d433b820900a602e4038803d050d014e14283cb007204d433b8071032608240d5824f012900f619d8339001a0cdc1c98047050a0f2c01c8135043e19da01cc0fd01de19da01bc053066e00dc039822300a6008c08c803d007229a401585ab0d861a9428581c70d7621ac36288770d7221bc16486eb00020b6c1cb844f05960c9c4a081fd0152188a01cc0530046088c19c800d01820e4c01c403d844600ac2d586bb10d60b6c3fc403780e6088c02980230182046401585ab0d7621ac36288770d7221bc19c800d00020c9419b8a69059222dc37580d1006e22943da849101ca1c9201bc22301ae038c164802b0b561b0c35286bb10d61b1443b86b90d1e21bc00081270a16029c28480eb072e0b2c19380370152188c01e8116806f08c41f48625006d03de1c980f880e7008c0298119066e088c00080c1037600ac2d586bb10d60ce40068307024a149c08488d500e612444d080d102e901ce19283930446030419c80f9001900e6248832501f1008e111802300a60e4c022833700021cd419c800d05da0014259828502fe05040cf87a70cee0c14038821f00b201cc4a48195007205ac07b84170971046611180530672003401180010726134c19281190e6a1f2402284b3000a0cdc0a0c28502fe17840cf87a70cee0e1c1828071031a0c64148412784460ce400680c10726124407c411980a60c9419b811881cb067c1ac80e48233088c0608339001a0e4c07c84c7096e107413b8593118903e62c987c5050a067c2c987c5045605fc072865301e20d62072c095075e21d2060c0030009014e08c80238446000424e80230b0a00ac2cf827d02a605840a080050d7621ac4af844d068203441db8971067e003409386ab06a60e0c14283890cca01b402980e50072103c0044023844600044b88341067e0cec00682850046030433240238e3a1b9c00685ab0d861a9435d886b0d72221c24e882302fe008c3c680050c3216b40ce84d90389030619d82230f220d0400680010e3a0cfc07c878480471c7400680c11046008c3c6419f84ba06a20adc19f02b5088e125833b04f507e6230800481ef04841ef40e988fa0b32065c2d7061e032c0fc85970772001c1a48333001a1f140f482ef05c60a7a065c0f7061e03a43298215006710c440640078066001c034c2d703f1001e019800706920ccc00687c505a208541118068800f0c3c1f980070526194c19a835b0f8900ce1c988970f22032c4268345065e0d1c14d87c5001a20c4019823281970e4c44b830f06d6032c1d4829d8f8a0cac160424580560e4c2d6834704890a662e581f908760d0c0064245848a0032146c2c1050d09e60ca800c84cf20fc04e87ae848712dc006421d896a00320f5c5a313560b3a0f2c243030107461af834c839f0f2c3f04143905a043c3d2412388d621ea079c7c51076099c3d540af85321f42055c21d0fb101ee1a2877e80d301a40b380e703d601ec0c6818f01561a6c057839d08660322057c06902ce039c0f5818d00f602bc369406980d209e41a2866480d30a7433481cf03d601a40f280f280d30a7433481cf077a0f0c2dd81eb03ca199418582d10246166c05a828d00d2050c2af81d100da0bca14ec33b0cca09e62cd8652839f0ecc33e89c1087e073a0f2c393007609e4044416f82ee05ba039c1e5031a122403984b8852b1dfc51187e08523048410f828683c307843ca427d80562162127c21f07d5076e2d68204826b04d40ed406980d20634036827d07320c82116c553040908860f5800c83e30a7404a401181fa0042002c7f510aa2594002879682e30f1418d411f88f2047a0b6c43f001904460f8800c80df0c7418f825d02e205b404a8371024201bc147400d801a04420f9c59f06c106f6160822082470dfc0fa8290801b048c006411f80ca12fc08f83c6824708b43ab81bd0eb201143a0812303e61c640fa82dc83e7048c1168757037a1d64022874112321b14305887701be)))) (q (q (ReplayFast.packedGroup 6 0x22e0e3800d0f22172c2458929034101de23d85ca80d3066c398400d801a165c426400d801a1cc403480cb0fb9003603487dd06120032017c16700ee09e2016c335011d004e0388652801b01a43ee800d0f5620340db8104801b00b410a802d0016004c006891f0d7621cc435808b0f8a04cc16f859d01a220c407f8195093a154c4e8402d801a247c362860b0fee1c3401682df01a227a44f18021022900b6006808b0f8a00b426f80690fba00bc056831f069204fc103402f8b7604d2006c0690fba022c3e285a3005a03e42d68099022216ac35d887301860b7c10a800d0aa6170c2488279031e00bc09f8652801b01a43ee80b5045202e4329806d027e0032061c02d0b46022c3e280690fba02642d586b9110e044407c89e901da081c10580b9058e0e841a780910472075205cc4290296025204cc0690fba00b407c808b0fee1c3408a808f8b5a168c25580db0b561afc35c86c50d76153c2a888870c1618dc43581c10306113c3f484bd039218d409e815f013205e2045c335062606e403487dd09be0ee416089e90472093203cc87105d500b603487dd0fee1c34016808b0b5a167c047834f00f21f141b683990f56025c48e86b90d8a1aec44380c310e6059404881d9130901e61998078811f01e40dc80690a1e1f72045c07900d21f7404583a3074a02e419987c5011e07c4288408b80d21f7405681b880f301a43ee8079011602b40ef87c5058a0cd40b783a8811701a43ee83a3074a0af41b383fb02fa0cd418f87c480f301a43ee80790f56022c3e28335016f02dc0be816f06ce097a03cc02d00d21f7404e80790f8a0acc03487dd0fee1c342ce80b51062023c010808d82de025203cc91d0d861a9435d887310d61ae444387f70e1a053c26f82df0b3a034441888ab142e127420484d6805b01a43ee80eb023e00b416083a8805b01a43ee811103ee06bc26f83b9011a01ac016841f00f1047e1d183a5057a13fa075c0690fba13b42dd80690fba03ac1cc81dc822b167441840eb83ee1342034c069067e1674034834107260452054c0eb015103d607a8050822b0a4c11540a982960c7a04fc10707f901863ec80090f19014612e831c803f204403081150e6a02a4117823f0f5e209c3ca8051003e20fc23a80a302120f8c43786b9123d007e2d1801e80a3209c3ca81150e6a037c0a4401f821e0f8c32f892f0cb621ac43182c9109a18ac45b8137003e027c2cc8051106a183c2208939080e075a08ac84d0b36204442680610f2a045400487e0823705c408f411580ca11dc18781bd03ea0454064811b047219dc1a180f0823725fc4db82170ced02a642688110422046c41f4061902221340308211107e02a408dc7350b3616843ca800912421f8435c82410d1e1ebc0878257079e25f40f640a9842220fc2cc8065023a139441a87af0f2a013c01b81e90d761f84435830f080210b42c3897f07fa0d44073811a80c32044426822f047a08e411f87af00c21664032859b0f2a013c01b86b90fc221bc1878401037a0f8c084814d068603c4040c0e70ced018642680610b32073a030c73504722044426806101521e541848081044a0b7a054c735047e1ebc48f86b910de08e411e822f07c60b2c084810f069e20fc17f82b7015219dc03989f10a8a104410c812701a6205a054c7af045e08640f782090f9207ac06080a9012a05bc1544209827e0c7a0f7c32b07ba1f2409f832080c308fc3d7884d0ffa1c4c03081ed8b3220d2030c061004107a611e8211107e027405d8180819b03340f3c0010445077e07280e3012902fe14080be83bb21340dcc3330f8906c60dc81b083970ffc0b0839108520c8c0b7826b0faa063a0e3c2430b95071618781690751058e0b185ca837712442e541b3815a1f72058c323091a12bc058835d05220f520d5c06d0321065e269821a82e709941ff83e5063a06cc0b9419584c20fc40b083228313052c1904157827e19a202dc05b01e2055a091c4d30009024e031843d00da02fa02ec05d063e0c8c1528123012601dc0c481970321048e0c2848f02462804008405d829604fc0b0812107e219a402e8071049e02540ca843d017d006615b801908ca117c237818e835301dc147419f812a048426a419d81e2039c3344197832a0eaa0bbc177097503fe0bb80fe831b05dc258407982ee01e20b9c17702e504060bb8100801b06340064191832200320c7c18f001906560f7800c832710ec0064189888a00320c2c47f001905fe0ee800c82fb077c006406d80da00320bac189001901c6038800c81e303c400640fd81fa00320b7c1ed001905ae0f3800c82d307a400640e781ce0032077c0ef001903b6076800c80ef01dc0064167898600320b1c4c7001905860b5800c82a70614006414b82c600320a3c17d001905060b4800c827f059c00641358b9a0a7a093c5cd07b104962e683d6800b178400241198bbe0012083c46d000903e61bf800481ef0ac400240f5870a0012075c387000903961be800481c70dec00240d787160012069c4f50009030627c800481770ad400240ad86e60012054c5db0009029e2f3800480fb16a403e407f8f6e01fa048c5ad0ba5023626f828c81170bf4213406b876a02b202ac06b00a9019e0cd806680e7089c4e640038006088a029c2230fad00f6092802908ae0dd201cc2650641) (q (ReplayFast.packedGroup 6 0x23140368265048e0a2a00cc7dd074e00641b38261031100be3ee800d0f220044426802f02de05f404a80f5028900be008884d001a1e440a280130fba02b41d880990fba004c01780ad0762027410e8086804f03d404a401980261f741d3809d043a059c1b388c5029600e2009c7dd000e20c40098011109a00343c882450289004e41887dd002221340068791007605140038011109a20c424e800d0f2200ac05680130e6214743048085041a153414d82c102de05f40ae828880270ec40b4808f0025001e01f80270fba044407c80691062025c05087c5000e00643d582c1099d00661af8018800f001c3ee40a1812e01a4418816d0fba04441d8809d8026026607780fd0ca5025e034883102da004442687dd022200343c8803302890066398800d0f220b8409c883b08e2203405180bd003100ce019839880d31f740888068804f00343c88009004d023e08980f10ca5004e0c78279027e004a043c8c506e20994329832100e2052c148403f801a00243c84027804e00fc3e2406980222134006829b0f2100fe008884d001a0cbc3c840278fba0444013883102da00cc1cc82a8806701b40d5827902c204fc07e83f10ca5009e3ee82b300222134006879105520e6c0444025800a0e9c0838366802300343c8801100121f72008c00d0f22009c1a18027001a00441b580a70f221fdc3868025123a1b14196860b0f8a036408484250f560274173883b106210ac40640258022029c1b5873103361eac04e883b004e00941608731001a1e4401580e10b56127c35d803f041a0b944064027801a1e4401387ab006610940474033804e1eac00880a700662474362860b05820c0c40681b7074206fc0b7817d012a0bc411d8109027601341294033804e01a43d54027801a1e44013832b0f8a0044006879106d6029c019891d0d7621ac35c86c50c1621dc013809d10761fdc386818b01be22dc3dd820f018a2034024c2b704ae0bfc19e83dd134d00ce398800d0f2200ac2d586c510ee0c3c024800d0f22034407880e7116e194c106803280931cc400880a706d6027418781691076054440640278092009a01ac161010e00d2024c011001a1e441b580a70092247435d886b0d8a182c43b86b910de16ec3fb870d01be22dc04b87c506be07ac278810d03fa042c0e986d70a35025e00687910022029c024891d0d8a21dc06f88b7041a0b040ff8097118a090c03b409785ea06a2024c011001a1e4416485bb005609d404b80490f89025e1b585ab0d72221c0c3886f0d76029c04e85b906be07ac278836303e6059415f815b062e080412c864b0c4a138c16a8116809300441b5800d0f2200ac053809d0e6216ac35c886f02d220ec187836f069e0e64193805f101a042423c8154806b05840d5819107320a041904025809220c2008c00d0f2200443d5842506061f140d0832b016d004601a8011013a20ec012880d01170adc12b82ad047a1514093407782c201dc043c16f085100d601a8731002200343c887f70e1a022c19687c5084a16543d58831010e0082045c00d0f22009c04587ab084a0c0c05b808f86561f12045c08f001a1e4419587c5015a00d439880df002200942a6891f010e1b14360883b10ee181445b808b000a09c42b28545018220342bf82f907fa10d420b83a3056e084412483e0811f0b840068791006a1cc40088025061a0bd446285c9101a021c41d80d3091e02f410c4087923e1b14305806381be043c03a85030345015e0568161063d00d609787c5001a1e441968034804f16544184011804a004402b800d0f22001c0bd87ab0e6216ec3fb870d06560d0c0c587c50222064c013880d00c60be420f841103221204257814b08ea0492031c0df123e1b1443b88b70d7621ac30586b9010e279404b834f0219009e1c981b3000a027c1d34011800e009418682f5118a165423d8011004a0c3417a88c5001a1e44003817b0f561cc448f86b910de203401387c501e616e41af84750951009e23d82c1016a13fc15480270dfe02c421e8063017d004600687910022001424786ff015a077c07187c503ee0cb40a0806d04f2040c005c00b04da0a42045c0ad023101d606f807480ef02d40b081ab017101d60e189a0804b1654012404981d22032012c025000e009403b83ff07ee172c0bb8035801a1e44097829d038900964188731001a1e4428e80770a760ffc1fb802b00ea06ec2d586090d76083443580d508a6172c0bb803501161f1401282c1051d009600687910c1200ac2d586bb10d6114c01280d502ea01b43fb870d0582012428d83a70f5607f40f581de81170f940a98356806b00940068791005616ac35d886b0f761b0430286c30d4a1ae443787f70e1a0cac107827104e61f1421284cd0f5610dc34a80a10afe00d40e981a707dd01d603a81930b9501d62e58731106201dc00687910922022c19687c502e6284403a82c50baa07fa045c5bb053101de045883100ee231426085ca811701dc4628163011608d400687910342023c0978730811f127c0068791005616ac0e686c3065a1a943e2850b015a048a045c235001a1e440b187f70e1a022c39882e7065a1eac21287c48117058c04c800d065a1e4203bc08f01161eac03b81c7001a1e443fb870d0b2a20c4173832d0e62026609787c4811f00343c881c70b96122400280ad0341) (ReplayFast.packedGroup 6 0x25f4270836507a201fc33a80dd02b201f2003c011002a007400f834500220444010830f08ee019400381a5019204c2010c5ad04fa1c7448e86b90d1e221c010878d021e02944be834f079e0c7415683dd04ad008623a8354803b023c00e8834802b04441c9808f00aa0b04009c0a30162007c00980cb01121a1a009c1850069004604b809f0026023c01b877f00a600543f0834501b60d1c19787b300220b0c044816b01660952009c097013e023c00a804b00261e943d7877b068a00fa009c0150046004c13e8021008609f42d586b90d1e24b436186a50d7621ac437804b07261e543c0878d093a0ccc05e8349134200cc0568553040a162c020871d061e05a41d082c7017101064688955021e01f41b4823105d500862d586b90d7621ac362860b10de012c010803f107e161c02080630e69012e05d80e2804316ac35d886b0f2a1e3424e896d13420edc06880d30a9a032c10285b30efa02b41ad8057063e0c7410983d506ee016438e40138042004c024c78500870d1400f4013897e0bfc131801f002602f2010c27d0b561aec0108043007615340248347003d012600f849d0536283c0b480df0e51010e17f80bb003e00fe1a38069053500863ca87850dce1e042d586b910de115c06a82ff04221c7407b822f0042010c2a680cb040a00fc2c589ac8087036c160828900aa24d2011c08f106a023c3c582c904fa0054011882d12421ae436286c110de1a3c3028345011e201c160860b011e20b4380839301aa1cb44aa814305d608bc14b80b704ae060402683cf07b61594330813b04fe034c0e985050a9a0ae42bf4023868a0b240478023014602c43438807042200fc48f822f021201e2011c0db0582023c069803b051212fc17f8211014e0a8c07b867d04da02b40374015813e005404b80198b3e023c02985ab0d7621ac01182950fc21dfc2d68345068e036c102804706b6153406983b7142e034406f807104d200640358050802b025c00a80f30092001c00a8077009200540218795068605a41878135036a0ba41d24049802a167c2d586b90102167c04785ab0d7621ac362860b10ee1ae400a8043106a1c4c39a87fd0f5e1e541a180df116e1eec10780c500922042021c59f011e16b4116801d868a1e2a00ac01d011e013c00a804304ce012c06a803a8097127404d804b065e09143cc80750f81013e2cf854d014602c407081db0d0d005601d8015003a0bfc10882ab01b60b040698289013a152400b4015803a005401dc08f01b60b0407580d2802b0fc406d82c101a601cc144809d0766099400a401d87ea0ffc01d83150076153400e808f0b3e04d4027804303b6099a027c04f0116003c40883470109013e18781e2807700ec02780f280ef01dc007404f87fe039c0278077868a2042027c08f0f161e5424e85530d7d00ee00e83f501aa023c160830f0075003e007877c8077034c06083cc801f1dec027800f0d71007600e84910076153435f801e8077167c2d586b9007601dc040c0f1068a02643d74077807603cc00e848b09120e4403b808f090611a4157812a80ef023c03984bf03f500ee00e8491011e0e4c03b80810096026c01d88350f5e01d441f403b8076275203bc08f003a063402ac0db05820a3c036808c803b0ffc1fa80d9062a036404780550a9a167c2d586c50c16012c04d801d006a01dc133405581b215342cf808f0b561ae402a808b090603a407e80778b3e16b41028a7080ab03641ff808f014202d403b808b024e040424182ad01da02541ad805507920f542478463019d036604780d901e6167c2d586b9110e03d4078833101de120c1a280fd8f5e07443e440ef85fe01cc25f85650792050407740f5811e03f41a180f481fb1e541a480f58396058409640f381360d1413340f18f2a0ccc3be40ef891e134c2e889f712b103662cf85ab0d7621ac04080ef013500761a380d9003a1eba077c3ff011e036c16080d3051e0a241db803101de01dc49a825707b602da077c9db068e228441a40ed89ee06c423440eb80620a3a074c77b03a21df2073c2ff04220aac09382fe81030ffc04780db0582034c14782890062020417f40e3847a0602070c0a30162205a012c0f9015a0092025c04b0e3d001e08d800681b7080c00340d5837a001a069c3ed000d032e13780068187047400340c1846e001a039c073000d02fe1a88006817b0b4c00340b78696001a058c301000d02a610b8006814f0f1400340a385ee001a050c52d000d027e2c98006813b0efc0034099801e1f2204bc59b000d00160568004811f1664003408d816a02e2043c19d00e309e40c7807102ad0206153812680bf221c4378251032e13c2020c1690f2a066c187836f0f5e0d3c0ef82cb00be08bc020825b073e0202042c2c1038901a60be808c807f034c10c403982120e52019c19909b6176200cc16b02fe0252002c0f9000a027c00c402f83561f3c13c402785820062002c0f90009006608883a6802302a4013400d844202a407a8121012a01b421e8986800f00343c88011109a0d1c0034013815a0c72003c00d0f2200444268345007e004c0178007002204d2009c00d0f22004442681450fba004c0b7817d012a0d9c1cc825d064204fc0a3824f06ba194a009c011109a00343c88145005e004c3ee8011109a0acc00c803307320e6c248821d02ce))) (q (ReplayFast.packedGroup 4 0x1e2c3c286e70f021dec06a802d0e3900060088001000e00140048811067e1f42004c01f0f0a18bc3c2804b003600240478053052a0032005c1ad0efd00160088007000203e400280490109001600880070002002c00f80050179002e008800501f2012c00d808f0582036c154803b01ca077c05180b100da0a1c0058017030a00ba003c001000e023c00187d0801b023c044812102960644018828301a5001e00380010022003c4088111017a023c14d8806800f0044000804902220e4c04782c1002600ea000c011000e00540008047000200841dd800c804300041dd808f004203ec391402183ce017200ec1f9056e020a000c08f00a61dfc0f0879500021c74194800d0ef9005600880070096006c00f8005017a03e416080270126077a003c011000e0054023808f002a000c3f08295003a088403d835b010d007604780cd039e0d1402e4015811e014c022877e800f023c00881110046001c00a80210f4a0b743d74015803a1dea003c011002a001c3d783450ef5008e088830f08ee0194064805b078e02a4218402180420b7400f4021811e20d43df872d0b5a0d7c09c80c7105900763be8795072609f400e80f101a900762d686e70f02023c3c5871d123a007435c805f0f19007649086c50c161ae4347886f0d76110408781a3014a) (q (ReplayFast.packedGroup 3 0xd1408480db05f6035c0cf4009800a023c029800b0056073c00080370b561c8c35d823f10d60844094400781760792002c001000a0022001c08f019a000c00387e1068e1dfa003c003000a20441a387848007023c06680030fc21f44000808f00a6167c2d586b9110e1a3c11f82bb005208442b283cf00c202444be834f0071000e0038111000a1e1440882dd0005001e0008019000e002611f802900ce0c0c1ba83f9062202fc4ee4007803200161208001813e025c000801e8007023c403400180060d1c000400380061e54000800506821dfa002c011009613fc1a48025066a1df2001c0010f2a0d2404780030efe) (ReplayFast.packedGroup 1 0x27c04b8001000600f403280c28007023c00280af011e0014029800b039e000c0008009011e001c0158053047e00a400e83cf0156248435c868f12fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2367067 : (runProg 6 (evenMask 217) (s2367067,get4 s2367067 0) p2367067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h64 h84 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2367067 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z3323⟩,⟨(R u7 Z314 7),Z1112,(R Z2270 u124 124),Z3666⟩,⟨Z489,Z1423,Z2435,Z3921⟩,⟨Z683,Z1591,(R u57 Z2919 57),Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z903 84),Z1957,Z3413⟩,⟨(R u7 Z340 7),(R u71 Z1165 71),Z2343,Z3758⟩,⟨Z525,(R (R Z1497 u94 94) u125 125),Z2483,Z3944⟩,⟨(R u7 Z720 7),(R Z1653 u94 94),(R u60 (R u57 Z3002 57) 60),Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4146,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R u57 Z2067 57),Z3488⟩,⟨Z387,(R u84 Z1219 84),Z2372,Z3862⟩,⟨Z579,(R u30 Z1516 30),(R u37 Z2716 37),Z3965⟩,⟨Z759,Z1751,(R u30 Z3178 30),Z4057⟩⟩,⟨⟨Z185,Z1054,(R Z2195 u44 44),Z3579⟩,⟨Z459,Z1341,Z2401,Z3898⟩,⟨Z626,Z1568,(R Z2802 u120 120),Z4002⟩,⟨Z788,(R Z1867 u116 116),(R (R Z3260 u123 123) u125 125),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u37 Z1911 37),Z3337⟩,⟨(R u71 Z319 71),(R Z1124 u94 94),(R u101 Z2304 101),Z3710⟩,⟨Z493,(R u84 Z1431 84),(R (R Z2456 u44 44) u64 64),Z3925⟩,⟨Z693,Z1597,(R u57 Z2924 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u37 (R u7 Z1973 7) 37),Z3430⟩,⟨(R u7 Z344 7),(R u71 Z1172 71),Z2347,Z3769⟩,⟨Z538,(R u30 Z1504 30),Z2487,(R Z3948 u36 36)⟩,⟨Z728,(R Z1658 u94 94),(R u57 Z3015 57),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1004 84),Z2117,Z3506⟩,⟨(R u65 Z415 65),(R u57 Z1239 57),Z2376,Z3868⟩,⟨Z591,(R u30 Z1520 30),(R u101 Z2742 101),Z3969⟩,⟨Z769,Z1758,(R u122 Z3201 122),Z4063⟩⟩,⟨⟨Z284,Z1064,(R (R Z2219 u105 105) u123 123),Z3613⟩,⟨Z469,(R Z1364 u28 28),Z2409,Z3904⟩,⟨Z632,Z1577,(R u56 Z2815 56),Z4006⟩,⟨Z796,(R u37 Z1873 37),Z3300,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4112 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z887 u20 20) u50 50),(R u101 Z1934 101),Z3353⟩,⟨(R u71 Z330 71),Z1129,Z2329,Z3722⟩,⟨Z509,(R Z1443 u124 124),Z2463,(R Z3930 u51 51)⟩,⟨(R Z702 u94 94),Z1605,(R (R u57 Z2929 57) u58 58),(R Z4028 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4134 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u101 (R u71 Z1999 71) 101),Z3439⟩,⟨(R u71 Z364 71),Z1182,Z2359,Z3830⟩,⟨Z545,(R u30 Z1508 30),Z2639,(R Z3954 u50 50)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),Z4049⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4160 u51 51),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R u84 Z1020 84) u116 116),(R (R Z2141 u44 44) u58 58),Z3545⟩,⟨Z440,(R u57 Z1250 57),Z2381,Z3878⟩,⟨Z595,Z1554,(R u56 Z2767 56),Z3973⟩,⟨Z775,(R (R Z1788 u36 36) u51 51),(R Z3232 u64 64),(R Z4067 u36 36)⟩⟩,⟨⟨Z290,(R u30 Z1087 30),Z2250,Z3633⟩,⟨Z477,(R Z1388 u89 89),Z2415,Z3908⟩,⟨Z644,Z1582,Z2850,Z4010⟩,⟨Z800,(R u101 Z1889 101),(R Z3313 u124 124),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u101 Z1938 101),Z3386⟩,⟨(R u7 Z335 7),(R u7 Z1148 7),Z2335,Z3752⟩,⟨Z519,Z1487,Z2473,Z3939⟩,⟨(R u7 Z710 7),(R (R Z1631 u28 28) u64 64),(R u122 (R u121 Z2980 121) 122),Z4034⟩⟩,⟨⟨⟨Z87,Z4140,Z87,Z87⟩,(R u84 Z947 84),(R u56 Z2031 56),Z3467⟩,⟨(R u71 Z368 71),(R Z1203 u20 20),Z2368,Z3858⟩,⟨(R (R Z570 u28 28) u44 44),(R u30 Z1512 30),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3961⟩,⟨(R u71 Z749 71),Z1730,(R u57 Z3118 57),(R Z4053 u36 36)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1046 u5 5),Z2185,Z3572⟩,⟨Z452,(R u30 Z1293 30),Z2388,Z3885⟩,⟨Z599,Z1560,Z2788,Z3979⟩,⟨Z779,Z1817,(R Z3236 u64 64),Z4071⟩⟩,⟨⟨(R Z295 u69 69),Z1105,Z2258,Z3651⟩,⟨Z481,(R Z1392 u123 123),Z2427,Z3914⟩,⟨Z674,Z1586,(R u56 Z2869 56),Z4016⟩,⟨Z809,(R u101 Z1895 101),Z3318,(R Z4092 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4103 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),(R u37 Z1906 37),Z3324⟩,⟨(R u7 Z315 7),Z1118,(R Z2275 u124 124),Z3670⟩,⟨Z490,(R u84 Z1425 84),Z2439,Z3922⟩,⟨Z685,Z1592,(R u57 Z2920 57),Z4021⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4123 u51 51),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z904 84),Z1958,Z3424⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),Z2344,Z3760⟩,⟨Z526,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2484,Z3945⟩,⟨(R u7 Z722 7),(R Z1654 u94 94),(R u60 (R u57 Z3003 57) 60),Z4040⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4147 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,(R u57 Z2070 57),Z3491⟩,⟨(R u1 Z389 1),(R u84 Z1220 84),Z2373,Z3863⟩,⟨Z581,(R u30 Z1517 30),Z2722,Z3966⟩,⟨Z764,Z1753,(R (R Z3179 u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u84 Z186 84),Z1056,Z2214,Z3589⟩,⟨Z460,Z1353,Z2404,Z3901⟩,⟨Z628,Z1569,(R Z2803 u120 120),Z4003⟩,⟨Z790,(R Z1868 u116 116),(R (R Z3263 u123 123) u125 125),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1913 37),Z3339⟩,⟨(R u71 Z320 71),(R Z1126 u94 94),(R u101 Z2311 101),Z3713⟩,⟨Z496,Z1432,(R (R Z2458 u44 44) u64 64),Z3926⟩,⟨Z696,Z1598,(R u57 Z2925 57),Z4025⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,(R u37 (R u7 Z1974 7) 37),Z3432⟩,⟨(R u71 Z361 71),(R u71 Z1174 71),Z2348,Z3801⟩,⟨Z540,(R u30 Z1505 30),(R (R Z2511 u50 50) u51 51),Z3950⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),(R Z4044 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4153 u50 50) u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1017 84),Z2124,Z3521⟩,⟨(R u65 Z418 65),(R u57 Z1244 57),Z2377,Z3874⟩,⟨Z592,(R u30 Z1521 30),(R (R Z2748 u113 113) u125 125),Z3970⟩,⟨Z770,Z1759,(R (R Z3208 u94 94) u125 125),Z4064⟩⟩,⟨⟨Z285,(R Z1072 u69 69),(R (R Z2220 u105 105) u123 123),Z3619⟩,⟨Z470,(R Z1365 u28 28),Z2411,Z3905⟩,⟨Z635,Z1579,Z2821,Z4007⟩,⟨Z797,(R u37 Z1879 37),Z3306,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4113 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z891 84),(R u101 Z1935 101),Z3382⟩,⟨(R u71 Z331 71),(R u7 Z1135 7),Z2330,Z3742⟩,⟨Z512,Z1447,Z2464,Z3935⟩,⟨(R Z703 u94 94),Z1606,(R u122 (R u121 Z2977 121) 122),(R Z4029 u51 51)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4135 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z940 u20 20) u51 51),(R u101 (R u71 Z2000 71) 101),Z3443⟩,⟨(R u71 Z365 71),(R u56 Z1191 56),Z2361,Z3833⟩,⟨Z546,(R u30 Z1509 30),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3955 u51 51)⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),Z4050⟩⟩,⟨⟨⟨Z178,(R Z4161 u51 51),Z178,Z178⟩,(R (R u84 Z1021 84) u116 116),(R (R Z2143 u44 44) u58 58),Z3564⟩,⟨Z443,(R u57 Z1251 57),Z2382,Z3880⟩,⟨Z596,Z1557,(R u56 Z2768 56),(R Z3974 u50 50)⟩,⟨Z776,Z1799,(R Z3233 u64 64),Z4068⟩⟩,⟨⟨Z291,(R u30 Z1094 30),Z2251,Z3641⟩,⟨Z478,(R (R Z1389 u89 89) u123 123),Z2418,Z3909⟩,⟨(R Z647 u69 69),Z1583,(R Z2855 u120 120),(R Z4011 u50 50)⟩,⟨Z801,(R u101 Z1890 101),(R (R Z3315 u120 120) u124 124),Z4088⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,Z899,(R u101 Z1939 101),Z3388⟩,⟨(R u7 Z336 7),(R u7 Z1149 7),Z2340,Z3753⟩,⟨Z520,(R (R Z1494 u89 89) u94 94),Z2475,Z3941⟩,⟨(R u7 Z713 7),Z1637,(R u122 (R u121 Z2981 121) 122),Z4035⟩⟩,⟨⟨⟨Z88,(R Z4141 u50 50),Z88,Z88⟩,(R u84 Z948 84),Z2052,Z3469⟩,⟨(R u71 Z369 71),(R u84 Z1209 84),Z2369,Z3859⟩,⟨(R (R Z571 u28 28) u44 44),(R u30 Z1513 30),Z2700,Z3962⟩,⟨(R u71 Z751 71),(R (R Z1735 u36 36) u50 50),Z3158,Z4054⟩⟩,⟨⟨Z182,Z1050,(R Z2191 u44 44),Z3574⟩,⟨Z453,(R u30 Z1305 30),Z2389,Z3895⟩,⟨(R Z621 u5 5),Z1562,Z2798,Z3999⟩,⟨Z782,Z1848,Z3245,Z4072⟩⟩,⟨⟨(R Z296 u69 69),Z1106,Z2262,Z3661⟩,⟨Z483,(R (R Z1393 u89 89) u123 123),Z2430,(R Z3916 u36 36)⟩,⟨Z679,Z1588,(R u56 (R u52 Z2871 52) 56),Z4017⟩,⟨Z811,(R u101 Z1898 101),Z3319,(R Z4094 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4104 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),(R u37 Z1907 37),Z3327⟩,⟨(R u7 Z316 7),Z1121,(R u37 Z2278 37),Z3707⟩,⟨Z491,Z1426,Z2444,Z3923⟩,⟨Z687,Z1594,(R u57 Z2921 57),(R Z4022 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z905 84),(R u37 (R u7 Z1962 7) 37),Z3425⟩,⟨(R u7 Z342 7),(R u71 Z1169 71),Z2345,Z3762⟩,⟨Z529,(R u30 Z1501 30),Z2485,Z3946⟩,⟨(R u7 Z723 7),(R Z1655 u94 94),(R u57 Z3011 57),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4148 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z998 84),(R u57 Z2074 57),Z3500⟩,⟨(R u1 Z398 1),Z1222,Z2374,Z3864⟩,⟨Z587,(R u30 Z1518 30),(R u101 Z2729 101),Z3967⟩,⟨Z765,Z1754,(R u122 Z3195 122),(R Z4059 u50 50)⟩⟩,⟨⟨(R u84 Z187 84),Z1058,(R (R Z2217 u105 105) u123 123),Z3599⟩,⟨Z461,(R Z1362 u28 28),Z2406,Z3902⟩,⟨Z629,Z1571,Z2806,Z4004⟩,⟨Z794,(R Z1869 u116 116),Z3293,(R Z4080 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4108 u36 36) u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u101 Z1932 101),Z3351⟩,⟨(R u71 Z321 71),(R Z1127 u94 94),(R u101 Z2317 101),Z3715⟩,⟨Z499,(R u84 Z1434 84),(R (R Z2460 u44 44) u64 64),(R Z3927 u50 50)⟩,⟨(R Z699 u94 94),Z1600,(R u57 Z2926 57),Z4026⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,Z910,(R u101 (R u71 Z1988 71) 101),Z3433⟩,⟨(R u71 Z362 71),(R u71 Z1175 71),Z2353,Z3823⟩,⟨Z541,(R u30 Z1506 30),(R u122 Z2584 122),Z3951⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z3106 57),(R Z4045 u51 51)⟩⟩,⟨⟨⟨Z141,(R Z4156 u50 50),Z141,Z141⟩,(R (R u84 Z1018 84) u116 116),(R (R Z2138 u44 44) u58 58),Z3524⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),Z2378,Z3875⟩,⟨Z593,(R u30 Z1525 30),Z2753,Z3971⟩,⟨Z771,Z1760,Z3211,Z4065⟩⟩,⟨⟨Z287,(R Z1075 u69 69),(R Z2221 u123 123),Z3620⟩,⟨Z472,(R Z1366 u28 28),Z2412,Z3906⟩,⟨Z637,Z1580,Z2843,Z4008⟩,⟨Z798,(R u37 Z1880 37),(R (R Z3311 u120 120) u124 124),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z892 84),(R u101 Z1936 101),Z3384⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1139 7),Z2332,Z3746⟩,⟨Z514,(R u30 Z1457 30),Z2471,Z3936⟩,⟨(R Z704 u94 94),(R u30 Z1608 30),(R u122 (R u121 Z2978 121) 122),Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z944 84),Z2011,Z3449⟩,⟨(R u71 Z366 71),(R u56 Z1197 56),Z2362,Z3835⟩,⟨Z547,(R u30 Z1510 30),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3958⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z3116 57),Z4051⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4167,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1022 84) u116 116),(R Z2165 u105 105),Z3569⟩,⟨Z444,(R u57 Z1254 57),Z2383,Z3881⟩,⟨Z597,Z1558,Z2784,(R Z3975 u51 51)⟩,⟨Z777,Z1813,(R Z3234 u64 64),Z4069⟩⟩,⟨⟨Z292,Z1099,Z2254,Z3644⟩,⟨Z479,(R (R Z1390 u89 89) u123 123),Z2420,Z3910⟩,⟨(R Z651 u69 69),Z1584,(R Z2856 u120 120),(R Z4012 u51 51)⟩,⟨Z803,(R u101 Z1891 101),(R (R Z3316 u120 120) u124 124),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z901 84),(R u101 Z1940 101),Z3390⟩,⟨(R u7 Z338 7),(R u71 Z1158 71),Z2341,Z3754⟩,⟨Z522,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2477,Z3942⟩,⟨(R u7 Z714 7),Z1639,(R u122 (R u121 Z2982 121) 122),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z950 84),Z2055,Z3471⟩,⟨(R u71 Z370 71),Z1210,Z2370,Z3860⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1514 30),(R u37 Z2703 37),Z3963⟩,⟨Z754,Z1749,(R u30 Z3167 30),Z4055⟩⟩,⟨⟨(R u84 Z183 84),Z1051,(R Z2193 u44 44),Z3575⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),Z2392,Z3896⟩,⟨(R Z623 u5 5),Z1563,Z2799,Z4000⟩,⟨Z785,Z1851,(R (R Z3258 u123 123) u125 125),(R Z4073 u50 50)⟩⟩,⟨⟨(R u7 Z304 7),Z1108,Z2264,Z3663⟩,⟨Z484,Z1421,Z2432,Z3919⟩,⟨Z680,Z1589,(R u56 Z2875 56),Z4018⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),Z3321,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4105 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),(R u37 Z1910 37),Z3328⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1123 u94 94),(R u37 Z2294 37),Z3708⟩,⟨Z492,(R u84 Z1428 84),Z2450,Z3924⟩,⟨Z691,Z1595,(R u57 Z2922 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z906 84),(R u37 (R u7 Z1971 7) 37),Z3427⟩,⟨(R u7 Z343 7),(R u71 Z1171 71),Z2346,Z3763⟩,⟨Z535,(R u30 Z1503 30),Z2486,Z3947⟩,⟨(R u7 Z725 7),(R Z1656 u94 94),(R u57 Z3012 57),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4151,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1001 84),(R u57 Z2076 57),Z3501⟩,⟨Z410,(R u84 Z1225 84),Z2375,Z3866⟩,⟨Z588,(R u30 Z1519 30),(R u101 Z2736 101),(R Z3968 u36 36)⟩,⟨Z768,Z1756,(R u122 Z3196 122),(R Z4060 u51 51)⟩⟩,⟨⟨Z189,Z1060,(R Z2218 u105 105),Z3610⟩,⟨Z467,(R Z1363 u28 28),Z2408,Z3903⟩,⟨Z631,Z1572,(R u56 Z2808 56),(R Z4005 u36 36)⟩,⟨Z795,(R Z1870 u116 116),Z3294,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4109 u36 36) u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,(R u101 Z1933 101),Z3352⟩,⟨(R u71 Z327 71),(R Z1128 u94 94),(R (R Z2325 u105 105) u125 125),Z3716⟩,⟨Z503,(R u84 Z1437 84),(R (R Z2461 u44 44) u64 64),(R Z3928 u50 50)⟩,⟨(R Z701 u94 94),Z1604,(R u57 Z2928 57),Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 (R u71 Z1997 71) 101),Z3437⟩,⟨(R u71 Z363 71),Z1177,Z2358,Z3829⟩,⟨Z543,(R u30 Z1507 30),(R (R Z2590 u113 113) u116 116),Z3952⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z3110 57),Z4048⟩⟩,⟨⟨⟨Z152,(R Z4157 u50 50),Z152,Z152⟩,(R (R u84 Z1019 84) u116 116),(R (R Z2140 u44 44) u58 58),Z3534⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1248 57),Z2380,Z3876⟩,⟨Z594,Z1553,(R u56 Z2755 56),Z3972⟩,⟨Z774,Z1765,Z3226,Z4066⟩⟩,⟨⟨Z289,Z1076,(R (R Z2222 u105 105) u123 123),Z3632⟩,⟨Z473,Z1373,Z2414,Z3907⟩,⟨Z641,Z1581,Z2845,Z4009⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R (R Z3312 u120 120) u124 124),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z894 84),(R u101 Z1937 101),Z3385⟩,⟨Z334,(R u7 Z1146 7),Z2333,Z3750⟩,⟨Z515,Z1473,Z2472,Z3938⟩,⟨(R u7 Z707 7),(R u30 Z1609 30),(R u122 (R u121 Z2979 121) 122),Z4033⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R u56 Z2025 56),Z3458⟩,⟨(R u71 Z367 71),(R u56 Z1202 56),Z2365,Z3854⟩,⟨(R (R Z569 u28 28) u44 44),(R u30 Z1511 30),(R (R Z2643 u113 113) u116 116),Z3959⟩,⟨(R u71 Z748 71),Z1712,(R u57 Z3117 57),Z4052⟩⟩,⟨⟨Z180,(R Z1044 u5 5),Z2170,Z3570⟩,⟨Z450,Z1288,Z2385,Z3883⟩,⟨Z598,Z1559,Z2786,Z3978⟩,⟨Z778,Z1814,(R Z3235 u64 64),Z4070⟩⟩,⟨⟨Z293,Z1103,Z2256,Z3645⟩,⟨Z480,(R (R Z1391 u89 89) u123 123),Z2421,Z3913⟩,⟨Z652,Z1585,(R u56 Z2862 56),Z4015⟩,⟨Z804,(R u101 Z1892 101),Z3317,(R Z4091 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z902 84),(R u101 Z1941 101),Z3401⟩,⟨(R u7 Z339 7),(R u71 Z1163 71),Z2342,Z3756⟩,⟨Z523,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2480,Z3943⟩,⟨(R u7 Z716 7),Z1650,(R u60 (R u57 Z3000 57) 60),(R Z4038 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z952 84),(R Z2060 u120 120),Z3472⟩,⟨Z386,(R u84 Z1213 84),Z2371,Z3861⟩,⟨Z576,(R u30 Z1515 30),(R u37 Z2712 37),Z3964⟩,⟨Z758,Z1750,(R u30 Z3168 30),Z4056⟩⟩,⟨⟨(R u84 Z184 84),Z1053,(R Z2194 u44 44),Z3578⟩,⟨Z456,(R (R Z1335 u89 89) u94 94),Z2394,Z3897⟩,⟨(R Z625 u5 5),Z1566,(R Z2800 u120 120),Z4001⟩,⟨Z787,(R Z1865 u116 116),(R (R Z3259 u123 123) u125 125),(R Z4074 u51 51)⟩⟩,⟨⟨(R u7 Z306 7),Z1109,Z2267,Z3665⟩,⟨Z488,(R u84 Z1422 84),Z2434,Z3920⟩,⟨Z682,Z1590,(R (R u56 Z2883 56) u64 64),Z4019⟩,⟨(R u1 Z821 1),(R u101 Z1901 101),Z3322,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2367067 ok2367067)
