import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215058456) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 12544200349672429731860) (lf 1745077)) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 11068532859376786292748) (lf 9150593986187708924056) (lf 3244303)) (node (node (lf 117108525670547) (lf 138551887888456) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021037) (lf 6778806307) (lf 3342663)) (node (lf 981886983952621714) (lf 630851) (lf 109412288176133265261609002) (lf 3539313))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 119311441649815) (lf 17249018073)) (node (node (lf 1695903) (lf 1491023) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 68725987057741) (lf 3244315)) (node (node (lf 1252047976952643590) (lf 123159530176596) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3539285)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 7315497005) (lf 3441021))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 66526426882073) (lf 208915598770268)) (node (node (lf 14027071633) (lf 15033909344) (lf 14027071633) (lf 14027071633)) (lf 1378130076700524562) (lf 121510330736797) (lf 3424553)) (node (node (lf 48930482233365) (lf 138553766936676) (lf 48930482233365) (lf 48930482233365)) (lf 1630279) (lf 7047274537) (lf 3342687)) (node (lf 6509830161) (lf 647239) (lf 131407344681134) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 12215222316) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 123709622509769) (lf 3285391)) (node (node (lf 46731190509587) (lf 15301640259) (lf 46731190509587) (lf 46731190509587)) (lf 101717107875993) (lf 53332555735073) (lf 3522869)) (node (lf 6789122479188201341064) (lf 57729796874249) (lf 128108608659625) (lf 3424615)) (node (lf 11208532131) (lf 101553310987325458780586000) (lf 1007715) (lf 14362001415)))) (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 88255274414894044026257412) (lf 121510599237829) (lf 8121147479)) (node (node (lf 86321394720901) (lf 13893009460) (lf 86321394720901) (lf 86321394720901)) (lf 103915460059301) (lf 14967070875) (lf 3358995)) (node (node (lf 99516071190661) (lf 14362992726) (lf 99516071190661) (lf 99516071190661)) (lf 401441) (lf 1876069) (lf 3490121)) (node (lf 51129505521685) (lf 12175328519692063703106) (lf 1941613) (lf 3375481))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (lf 8412526040113757855876) (lf 118761685827734) (lf 1153058409375531192)) (node (node (lf 2214731789) (lf 15033876576) (lf 2214731789) (lf 2214731789)) (lf 3288703017) (lf 68725718556701) (lf 3490077)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 97926090784102505085681668) (lf 130857454854342) (lf 3473751)) (node (lf 10805829783) (lf 7315497029) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 66526426865737) (lf 1007711)) (node (node (lf 3422724115) (lf 16912957564) (lf 3422724115) (lf 3422724115)) (lf 1387137825643986964) (lf 1826911) (lf 3244331)) (node (lf 10330573011789929414664) (lf 98531217821735768159698950) (lf 8121032805) (lf 3490145)) (node (lf 123705863954585) (lf 1695943) (lf 7449976881) (lf 1491079))) (node (node (node (lf 79791760533807327459983364) (lf 109962706092076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 119311441666201) (lf 3416479)) (node (node (lf 29138736029701) (lf 16643981379) (lf 29138736029701) (lf 29138736029701)) (lf 136901614182553) (lf 12986944728738332016672) (lf 3440961)) (node (lf 7969822190145161576584) (lf 99135754527527676485877768) (lf 136904835899593) (lf 3359083)) (node (lf 1351717) (lf 1008921229322190992) (lf 811059) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 1761367) (lf 2039929)) (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 68725987057755) (lf 3227927)) (node (node (lf 117108525670533) (lf 15302516836) (lf 117108525670533) (lf 117108525670533)) (lf 581699) (lf 13134568226422340206628) (lf 3342667)) (node (lf 10478164980977407000588) (lf 1925325) (lf 68726792478821) (lf 3473785))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 1324114368157466630) (lf 53332287348821) (lf 1007723)) (node (node (lf 5435957257) (lf 16912924796) (lf 5435957257) (lf 5435957257)) (lf 401449) (lf 123709890977949) (lf 3359011)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 117111478853765) (lf 130857387475110) (lf 3359067)) (node (lf 1318945) (lf 14027432133) (lf 130307497500845) (lf 3539327))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 10920940892388331929608) (lf 53332287234073) (lf 1720442135784570974)) (node (node (lf 10134659219) (lf 1597519) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 6376087639) (lf 3457325)) (node (lf 119307280507029) (lf 8486466157489704943750) (lf 66527500738601) (lf 3375461)) (node (lf 123705863905425) (lf 53331750395977) (lf 1657385143260479536) (lf 1105987))) (node (node (node (lf 110510650499205) (lf 117659287601196) (lf 110510650499205) (lf 110510650499205)) (lf 129205167055019) (lf 119311307448473) (lf 3547567)) (node (node (lf 46731190509573) (lf 13422420040) (lf 46731190509573) (lf 46731190509573)) (lf 12617998490) (lf 9445746397716005191888) (lf 3547567)) (node (lf 155037179535378) (lf 119310502125705) (lf 1117020816129425576) (lf 3195245)) (node (lf 29140078338083) (lf 6107619411) (lf 2040037) (lf 16643981319)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 103367511432038939215151126) (lf 1693419988264484952)) (node (node (lf 148439304372230) (lf 1523894) (lf 148439304372230) (lf 148439304372230)) (lf 11879702699) (lf 68725718605853) (lf 3424537)) (node (node (lf 47830433718291) (lf 16644694136) (lf 47830433718291) (lf 47830433718291)) (lf 1630403) (lf 1892455) (lf 3391829)) (node (lf 103914654638221) (lf 1925315) (lf 7315693645) (lf 3219847))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 53332287348809) (lf 208915598884972)) (node (node (lf 9731940489) (lf 1523791) (lf 9731940489) (lf 9731940489)) (lf 97318457409680) (lf 123709890928797) (lf 3227943)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 125908377182341) (lf 57731273498697) (lf 3211615)) (node (lf 6509830173) (lf 15906611405) (lf 7449960551) (lf 10470088732))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 123709622509781) (lf 3162371)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 122610245099679) (lf 3391797)) (node (lf 119309428007063) (lf 44535120453641) (lf 7047028777) (lf 3506533)) (node (lf 2617548835) (lf 6510223433) (lf 1007735) (lf 1105999))) (node (node (node (lf 92919001391241) (lf 136350985551916) (lf 92919001391241) (lf 92919001391241)) (lf 26941055082509) (lf 136904298930329) (lf 3178765)) (node (node (lf 86321931657363) (lf 123158724870216) (lf 86321931657363) (lf 86321931657363)) (lf 103916399665325) (lf 9445746397715736690848) (lf 3211591)) (node (lf 120407060603027) (lf 8560226109437932765320) (lf 7449976939) (lf 3441009)) (node (lf 55528357437477) (lf 46734814781461) (lf 2072789) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 12483493912) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 12544182333624451366932) (lf 1135043460841767092)) (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (lf 11068532857727317475340) (lf 6376104027) (lf 3260687)) (node (node (lf 86321931657349) (lf 14227767375) (lf 86321931657349) (lf 86321931657349)) (lf 139100906021021) (lf 7181492323) (lf 3375433)) (node (lf 1286173) (lf 745549) (lf 16040960235) (lf 3359091))) (node (node (node (lf 1409359877) (lf 12215091228) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 122060287959238) (lf 17249018041)) (node (node (lf 1695919) (lf 1695926) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 68725987057693) (lf 3277083)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 68726792429645) (lf 3473789))) (node (node (node (lf 13221798021) (lf 12215189544) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 53332287332425) (lf 16980484317)) (node (node (lf 7674638256168252833928) (lf 15302344804) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 139103053717661) (lf 3457321)) (node (node (lf 48930482233353) (lf 136354877866086) (lf 48930482233353) (lf 48930482233353)) (lf 56630687899719) (lf 66527500755017) (lf 3375457)) (node (lf 10625756950164750401552) (lf 778319) (lf 131407076245678) (lf 12080021511))) (node (node (node (lf 40134926016521) (lf 12483657772) (lf 40134926016521) (lf 40134926016521)) (lf 163830185680930) (lf 136904298930391) (lf 3293443)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297257) (lf 12986944728738600517712) (lf 3350935)) (node (lf 7969714099905612644488) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3457383)) (node (lf 11476967587) (lf 123709085556937) (lf 1007699) (lf 14362402902)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 14832836821) (lf 974951)) (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 122060556427418) (lf 3178773)) (node (node (lf 117108257235077) (lf 15033172047) (lf 117108257235077) (lf 117108257235077)) (lf 21475229728) (lf 57731139018789) (lf 3195211)) (node (lf 10477894764999764770828) (lf 1695949) (lf 7315742821) (lf 3408249))) (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 999917878962077846) (lf 1024123)) (node (node (lf 3288473613) (lf 15302312036) (lf 3288473613) (lf 3288473613)) (lf 3288702993) (lf 68725718491165) (lf 3522845)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 97926681079912863791333380) (lf 130857454854310) (lf 3490135)) (node (lf 10671579287) (lf 5167947789) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 188423) (lf 109962437656616) (lf 188423) (lf 188423)) (lf 10920688686960707141640) (lf 48933972287513) (lf 974959)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (lf 169328347742228) (lf 53332690034775) (lf 3309867)) (node (lf 10330573015638421454856) (lf 127008023060679) (lf 7047258185) (lf 3514795)) (node (lf 88521223381137) (lf 1827023) (lf 7449747505) (lf 1523719))) (node (node (node (lf 79791760605864921497911300) (lf 11543371820) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 136903762043033) (lf 3449251)) (node (node (lf 46730922074117) (lf 16644595832) (lf 46730922074117) (lf 46730922074117)) (lf 1116994424628740264) (lf 12986944727638820388896) (lf 3473729)) (node (lf 7969822190145161560200) (lf 99135754527527676485861384) (lf 136904835899561) (lf 3391851)) (node (lf 24741763391523) (lf 5839167571) (lf 679987) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 52232775721031) (lf 1693419988264484952)) (node (node (lf 112710479093893) (lf 126455917625396) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486564) (lf 53332555816989) (lf 3277079)) (node (node (lf 117110136348821) (lf 15435874383) (lf 117110136348821) (lf 117110136348821)) (lf 680003) (lf 13134550210374361710628) (lf 3178833)) (node (lf 10478164982626875768844) (lf 1794255) (lf 59930565189677) (lf 3506553))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 48934106603593) (lf 1007707)) (node (node (lf 3288604689) (lf 1523779) (lf 3288604689) (lf 3288604689)) (lf 401425) (lf 121510733455517) (lf 3178789)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 125907571875973) (lf 1908841) (lf 3391835)) (node (lf 2214830105) (lf 15906513101) (lf 139104127393965) (lf 10200743943))) (node (node (node (lf 1237127) (lf 117659019165736) (lf 1237127) (lf 1237127)) (lf 10920940892388331913224) (lf 66526963769369) (lf 17249042680)) (node (node (lf 10403094675) (lf 1695939) (lf 10403094675) (lf 10403094675)) (lf 12349530278) (lf 12913153249393756520526) (lf 3522861)) (node (lf 101715631349911) (lf 1646665) (lf 57731139051561) (lf 3391845)) (node (lf 1008894837821505680) (lf 5436448841) (lf 1657385143260282928) (lf 13422362631))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 129205167022243) (lf 136903762026649) (lf 3178761)) (node (node (lf 46732801187861) (lf 13893173320) (lf 46732801187861) (lf 46732801187861)) (lf 103366643761306) (lf 8302034753247350751392) (lf 3178821)) (node (lf 102815008792731) (lf 128106595147913) (lf 1049465172316979368) (lf 3285391)) (node (lf 55528357404707) (lf 5839151123) (lf 2040021) (lf 16644104312)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 103367511405016791359471638) (lf 1693419988264484952)) (node (node (lf 1302673) (lf 1491011) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 53332555767885) (lf 3473689)) (node (node (lf 1252013892092182534) (lf 16912449615) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1613893) (lf 61029942616135) (lf 3424597)) (node (lf 6936696433977169445004) (lf 1925339) (lf 7315693613) (lf 3375485))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 66526963769431) (lf 208915598884956)) (node (node (lf 10805715085) (lf 1695930) (lf 10805715085) (lf 10805715085)) (lf 97318457376912) (lf 139103322218701) (lf 3309863)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 8412670172896167502018) (lf 57731273498665) (lf 3244383)) (node (lf 2214797329) (lf 8707854109071898083468) (lf 909419) (lf 11274616839))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 119311441764553) (lf 3195139)) (node (node (lf 29138736029715) (lf 14362894422) (lf 29138736029715) (lf 29138736029715)) (lf 101717107974313) (lf 1008928926708908190) (lf 3424565)) (node (lf 119309428007061) (lf 57729796874309) (lf 66527500509225) (lf 3539301)) (node (lf 2885984291) (lf 53331750363153) (lf 974947) (lf 1695879))) (node (node (node (lf 110511187435657) (lf 138550008840236) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416805) (lf 136903761928345) (lf 3195149)) (node (node (lf 99516071190675) (lf 125357748158536) (lf 99516071190675) (lf 99516071190675)) (lf 103916399665309) (lf 9445746396616225063072) (lf 3227975)) (node (lf 120409073885339) (lf 8560262138234951729288) (lf 7315742819) (lf 3457393)) (node (lf 29139809902597) (lf 51133264076869) (lf 2072757) (lf 92369177608216))))) (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 55528894275589) (lf 12544200348022960848916) (lf 991351)) (node (node (lf 9887797112474236461060) (lf 109963242962996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 104576584825608357357961242) (lf 3293455)) (node (node (lf 99516339658901) (lf 14228774996) (lf 99516339658901) (lf 99516339658901)) (lf 103915996946589) (lf 6913024035) (lf 3408201)) (node (lf 51129505521691) (lf 745539) (lf 15906726059) (lf 3391859))) (node (node (node (lf 2483101701) (lf 12483526684) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 927837191354318982) (lf 14228570196) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 68725718556749) (lf 3391773)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 8117414157133615890572) (lf 5436448781) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 12483625000) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 66526963769429) (lf 1153060608667254972)) (node (node (lf 1204243) (lf 15436562534) (lf 1204243) (lf 1204243)) (lf 169328347856932) (lf 139103053652125) (lf 3522857)) (node (node (lf 10330320810210796666888) (lf 138553901154406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3408225)) (node (lf 88521357631641) (lf 909391) (lf 7449976937) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 11543273516) (lf 40134926082057) (lf 40134926082057)) (lf 163834346430498) (lf 123709622509721) (lf 3326211)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297241) (lf 12986944728738600517664) (lf 3375425)) (node (lf 7969822190145161576596) (lf 99135754491495030974873608) (lf 136904835915945) (lf 3506535)) (node (lf 11476983971) (lf 123709085556881) (lf 1007667) (lf 15033171975)))) (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 121510330671253) (lf 974935)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 1810525) (lf 3227925)) (node (node (lf 117110136316053) (lf 15034081376) (lf 117110136316053) (lf 117110136316053)) (lf 1597507) (lf 59930162274341) (lf 3244363)) (node (lf 10478164982626875818004) (lf 1679555) (lf 8389501035) (lf 3424633))) (node (node (node (lf 4630618117) (lf 10469629980) (lf 4630618117) (lf 4630618117)) (lf 56627600613411) (lf 122060220711062) (lf 8389615723)) (node (node (lf 2214731785) (lf 15436529766) (lf 2214731785) (lf 2214731785)) (lf 401453) (lf 105180088500219139439820828) (lf 3178785)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 117111747322053) (lf 127558852591782) (lf 3539287)) (node (lf 14966579355) (lf 7315628109) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 319495) (lf 11274936360) (lf 319495) (lf 319495)) (lf 10920940892388331929636) (lf 66526426865689) (lf 974943)) (node (node (lf 3422740499) (lf 13423370312) (lf 3422740499) (lf 3422740499)) (lf 846777897163456660) (lf 6510338139) (lf 3391789)) (node (lf 10330573015638421438472) (lf 7896134315035445444742) (lf 7047258153) (lf 3539297)) (node (lf 123705863938201) (lf 1958095) (lf 7315726385) (lf 1523847))) (node (node (node (lf 84122371432581) (lf 13892943916) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 123709622493385) (lf 3482023)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 1116994424494424216) (lf 141302345490641) (lf 3506497)) (node (lf 1269787) (lf 128106595147973) (lf 128108474212521) (lf 3457387)) (node (lf 29139809902627) (lf 6107603027) (lf 13651140118577370775602) (lf 15435874311)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 52232641372183) (lf 206716307161192)) (node (node (lf 112711552966797) (lf 136351522422836) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 68725718605909) (lf 3326231)) (node (node (lf 6641530511650192507012) (lf 15436734566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 811075) (lf 13134568226422339960868) (lf 3244369)) (node (lf 88521223397517) (lf 1925327) (lf 68726792478765) (lf 3539321))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 66526426882133) (lf 2072701)) (node (node (lf 5436088337) (lf 1597626) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 139103053766813) (lf 3195173)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 117111747289221) (lf 7047274597) (lf 3440987)) (node (lf 2214830097) (lf 14832738501) (lf 1135037413930598604) (lf 10201653272))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 66526426767385) (lf 17249042656)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 12349530262) (lf 123710025195735) (lf 3309875)) (node (lf 119307817394327) (lf 44535120453701) (lf 8121032777) (lf 3424613)) (node (lf 1008894837821472912) (lf 6510223437) (lf 1657385142991847472) (lf 13422878792))) (node (node (node (lf 110511187370117) (lf 125355869110316) (lf 110511187370117) (lf 110511187370117)) (lf 1053937981860438178) (lf 136904298930377) (lf 3211529)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 103366643761306) (lf 9445746397716005191840) (lf 3227973)) (node (lf 120407194837147) (lf 8560262142083443769540) (lf 1117020816129196200) (lf 3375473)) (node (lf 55528894275619) (lf 1744981) (lf 2039989) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 125906229469349) (lf 103367511432038939215052822) (lf 206716307046488)) (node (node (lf 1695889) (lf 1597622) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 68725987057749) (lf 3490073)) (node (node (lf 10256777027746147745798) (lf 16913129596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 46734412161093) (lf 61029808136231) (lf 3473749)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 8389501005) (lf 3391869))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 66526426882121) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 14228602964) (lf 10805715081) (lf 10805715081)) (lf 3557187619) (lf 123709890863261) (lf 3375401)) (node (node (lf 18143619768329) (lf 126459138850916) (lf 18143619768329) (lf 18143619768329)) (lf 7822338331541218279556) (lf 8121032807) (lf 3277151)) (node (lf 53328528744465) (lf 1695823) (lf 909415) (lf 11275395112))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 136903762043093) (lf 3227907)) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (lf 101717107974297) (lf 1843297) (lf 3473717)) (node (lf 119309428072601) (lf 48933166948361) (lf 136904835916005) (lf 3359079)) (node (lf 3422855203) (lf 5436416017) (lf 974931) (lf 14227767303))) (node (node (node (lf 110512261177481) (lf 12215287860) (lf 110512261177481) (lf 110512261177481)) (lf 11068262641749675245580) (lf 9150593986187843240136) (lf 3162383)) (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 139100906021045) (lf 6913040483) (lf 3260743)) (node (lf 102815008776339) (lf 8560262142083443769480) (lf 7315742763) (lf 3482023)) (node (lf 55528894308389) (lf 51132995510293) (lf 1876181) (lf 94568200896536))))) (node (node (node (node (node (lf 548869) (lf 13087473688) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 12544200349672429617172) (lf 8121147495)) (node (node (lf 9887797121270329483268) (lf 12080242740) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390292645) (lf 14832853147) (lf 3326223)) (node (node (lf 117108525703317) (lf 14362001487) (lf 117108525703317) (lf 117108525703317)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 18143888187405) (lf 876611) (lf 130857723322538) (lf 3252619))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855906) (lf 122060287959190) (lf 16711884985)) (node (node (lf 1187857) (lf 14362787926) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 51132995575837) (lf 3440925)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 55531042021381) (lf 128108608413863) (lf 3424599)) (node (lf 10805829787) (lf 6241755205) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 53332287332377) (lf 1007727)) (node (node (lf 1543675923) (lf 16644522104) (lf 1543675923) (lf 1543675923)) (lf 169328347856916) (lf 9298167940976811344076) (lf 3195179)) (node (node (lf 10330573015638421454868) (lf 138555109113976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 98531217785703672605851654) (lf 57731273269289) (lf 3440993)) (node (lf 123705863954589) (lf 1712335) (lf 7449976913) (lf 1490951))) (node (node (node (lf 79790579942186610048679940) (lf 13087637548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 136903762043081) (lf 3350935)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 101716973658265) (lf 12986944728738600452128) (lf 3408193)) (node (lf 7969822186296669536392) (lf 99135754527523827993837576) (lf 128108608430249) (lf 3539303)) (node (lf 93469629776035) (lf 123709085524113) (lf 811091) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125901) (lf 53332555817045) (lf 3211543)) (node (node (lf 99516339626117) (lf 15301640271) (lf 99516339626117) (lf 99516339626117)) (lf 565315) (lf 13134568226422340206660) (lf 3260747)) (node (lf 10478164982626875817996) (lf 1794253) (lf 7315742765) (lf 3449251))) (node (node (node (lf 2483200005) (lf 13892812828) (lf 2483200005) (lf 2483200005)) (lf 1324080283297005574) (lf 1777753) (lf 8389615707)) (node (node (lf 3288473609) (lf 16644489336) (lf 3288473609) (lf 3288473609)) (lf 3288670225) (lf 139103322218715) (lf 3277089)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 125908377215173) (lf 1071984270166769830) (lf 3227993)) (node (lf 14966579351) (lf 7315496973) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 581639) (lf 13892911144) (lf 581639) (lf 581639)) (lf 10920940888539839889416) (lf 66526963769417) (lf 909407)) (node (node (lf 82814444134824463330082835) (lf 1695811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107859607) (lf 6510338135) (lf 3440941)) (node (lf 101715094462613) (lf 8486430125394151096454) (lf 66527500738633) (lf 3309923)) (node (lf 123705863938193) (lf 1712209) (lf 1657385143260479568) (lf 1597447))) (node (node (node (lf 92918464454789) (lf 116559775957036) (lf 92918464454789) (lf 92918464454789)) (lf 102816082649251) (lf 123709622493337) (lf 3514795)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 12617998506) (lf 141302345375905) (lf 3522881)) (node (lf 155033018785810) (lf 110514274869385) (lf 136904835670185) (lf 3539307)) (node (lf 55528088969251) (lf 5704933395) (lf 2072825) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 103367511432038939215151174) (lf 206716307161176)) (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 51133398294557) (lf 3408153)) (node (node (lf 1237015) (lf 16643981391) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 1062977070777794724) (lf 3342673)) (node (lf 121506840682651) (lf 1794243) (lf 8389501029) (lf 3187075))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 48934106603545) (lf 1711436586065690716)) (node (node (lf 5436219409) (lf 13423296584) (lf 5436219409) (lf 5436219409)) (lf 97318390276241) (lf 139103322218709) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 125907840311429) (lf 66527500755045) (lf 3277149)) (node (lf 53328528777233) (lf 15906480325) (lf 1957999) (lf 10469212167))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 128105521225897) (lf 103972048137830297584074776) (lf 17249009888)) (node (node (lf 84672462880915) (lf 14228676692) (lf 84672462880915) (lf 84672462880915)) (lf 101167352037526) (lf 123710025162911) (lf 3375413)) (node (lf 119307280507017) (lf 40136939708425) (lf 8121032745) (lf 3457381)) (node (lf 1335331) (lf 5436448785) (lf 1657384043480219696) (lf 1695751))) (node (node (node (lf 110512261111941) (lf 126455380754476) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 123709622395033) (lf 3227913)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550750362) (lf 9445746397716005126304) (lf 3342661)) (node (lf 102814874558611) (lf 7969930299079227113608) (lf 1925227) (lf 3408241)) (node (lf 29140078370853) (lf 51132995624981) (lf 2072805) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 94568469331996) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 103367511432038389123694614) (lf 17249018089)) (node (node (lf 1433759) (lf 13423263816) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 53332555767837) (lf 3522841)) (node (node (lf 1252047977019793414) (lf 117661971955796) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 55530505183301) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 8117414157133615939732) (lf 5436448837) (lf 8389500973) (lf 3416479))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 48934106505241) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 14362820694) (lf 11879587985) (lf 11879587985)) (lf 3557187603) (lf 139103322218653) (lf 3408169)) (node (node (lf 18143619751945) (lf 136354743648356) (lf 18143619751945) (lf 18143619751945)) (lf 8412670172895966150788) (lf 7047274569) (lf 3318163)) (node (lf 6509830169) (lf 663631) (lf 7449960551) (lf 11543085063))) (node (node (node (lf 22541666230281) (lf 98967589650476) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 119311441764505) (lf 3252619)) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (lf 136901614297269) (lf 53332690051105) (lf 3506485)) (node (lf 119309428007049) (lf 48933703852041) (lf 128108608659657) (lf 3408231)) (node (lf 87650737709102135901454371) (lf 6510223377) (lf 974899) (lf 14228185172))) (node (node (node (lf 110512261243017) (lf 12483723316) (lf 110512261243017) (lf 110512261243017)) (lf 11068532859376786292772) (lf 9150593986187843141784) (lf 3211535)) (node (node (lf 99516339626131) (lf 136352864600136) (lf 99516339626131) (lf 99516339626131)) (lf 103916399599773) (lf 7181475939) (lf 3293511)) (node (lf 981871590655615122) (lf 8560262142083443753096) (lf 7449960547) (lf 3506545)) (node (lf 55528088969221) (lf 12544200349672429731908) (lf 1876149) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e76507879c959f15242cb8a570c390dc6213837108592b3655e8a390c7527561ec861d13aa1e32565c0ed029918fe2f285e90c7e2b263ab8510958f0fac219832108062b164f2850e958711ec2b78ac180fe0dea55fc5030a0a259a55ec49d08012aee11582d6952f0c8454b4ab985922ade2f5840093bf08a435e46c393be1b0a55ac63f156728e42004ab18c72269c2eb49ed8686148a4f0c50f0eaf27b43ab469d93c21a7234fc5970c711a663c786988ce319c434f467f8cfe0262557c343155b13f428f4aab854e28f2554ca5f0c312a9e04a8294940328043614aa5888a2a72336c66d0d852a8e04c87130f2e19f2550c5b314ed2a7e11d82d2953b06e44bbc9770c392a6e30483eb0c32270c200497592ea094a360c78f0d8128f64bb8a3c92eb25d43604a9987b213aa386c70d07112a5e27e850e952b04b42144a938642152c28a4a91888e06fc0a34a8f81e62a3624f8a869517144c2f38402951306142024a8788860c842034a85825a0b52541c12d15030b8416a4a7f812a069253ec0ed080529ee2a1861892bb257430b43e388ee0f8a53cc23305a51cde4ae861c8e1f1cdc330c3890cc21c3a53bc095052d29d630e814714e71e4c538c74b0d3929be4ba869894db0c041368294930f07244c34a6b889e1872534c12d05ad299e22a861c94cb0d2c2af852c92bb25741634a638a22178431c4a61837e26bc31c4a5f92ba0b12391c0ed059508a63d58722844f089c008822894bb121c0bf4a5b8a92165c3098a5792c218e205fc0bf01491a2e00580f70cb21e5c3454a5594a629542aa882a94ab294c52a8a43106a295c52d8833069610bc299882f0f7215242ab8837103a14b411c85fd106211343fc807f06fa0f9c05284d70845296e21a88310a9217f441b4a5983d20b1252bc53d1071295652985330aae14f42aa881d107220ac52a86170c1220cc411834b132929562aa882b0a7a20e4217844508a610ec41887f9106614cc41487b9069627f40938a55003e14b411a881d0bfa154441b4a5580ea0cc41bd4a538c0a1852528c12d13f9293e3cc865a949b0acc1ef85d694970d442b3834c8b071e3c3d042a18b06170415082ee835b06b424484da94930fac20c4a4781da112c16385eb08052916115823b128613f430585209487181430b4a41811a28ca51fc5e10bca25be289896f058928f62ad861c947722540fe893e94731e8438dc78f0e35074e0d481d2946f16fc3284a358bca18ea519ca2f014a28c60b982f0945f099c1774a2d87da12542024a2b82ee035a385c70b071128a63158638944f17ec3ff46a985f20bc2337c66f0d5128962fd891c8cd319a438c8402944717dc4484a21888a185a50fc5f9111528562ef8616941311c45044285850a062a353c23705a115f6174856f14290a164b286a684cb09f4142857d04c925fe300880e8ddf0c2c377897f0c2d0f8e1f184fa943b10ec30b4a1b84ba078412f4a19846e029250bc98b0805285623d86289427083c12d4a118c022142352c79f0d49283e334878b0c2d283611d825a941717ec40d49ff8bea1ffa36cc2cb13fe1b62504c42f08ee11a449089cf1255281e34986fd8ee61bf2502c5bd0a41280e3ab8615140319b43c849ff8cd21b9c18549fd869610a24bbc977061527ee31585a50c7127e62fd893a939b273418549f7893e064a4fac62913e717bc32a49f18bea13be2f8889083a713bc0e949ef8b3e257e142895f0c7127b63be87a293d713f429b851293d3007c4f3c31706320dea4f2c7570efa1c724f1c23305a127863a587a493bf19b436e46ab8ce21aaa4afc7a30da31df4368475392be1d4a4eec5d70a2a276e3bb89d98f3e1d4a4ebc5f510b50ec61be837b07620cfa4eac4eb0cd719ac3a349d38946064a4e8c435139f0fac20149cd8dde25fc30a49cb869614b2366c79f0d991b3e36d878f0d9d26a64d487189393256c37349c788e203f40b346c78f321b1a4e2c5ff1081270e4b4878a938314dc30a48d791ae007a30dc53d0c3526fe2ff87fe937b10d430b49bb88f611c449349b98a7a18524dbc7df120a02923aac78f0ea922d645a87cd003d26d62fd8601125126ce23d8469126108762b682e7043a096a4d8c099071219fc3cc870a935f25ec18549ad8dda1d263a58748935713943ce89a98f3e1d124d3c9790eed26963d487748ec31e3c3b049a3893e06e427247a98f561ea24d0c78f0f19267e2b0852a933b1d743c4499b8b7a17424ccc1b30615265e2648650932b08ec29649938f5e26463c78726931f12f4258839c931b19c4370498b8e3e1b7a4c4c4a90c75261e0e880a48f071e0c2f64673813201ac33e87970ce51a1e04682968ccf02643338686930b128c272498383ee0b124c0c203058925fe338879492fb25943d0471f8cde1c7a4bdc6e712f31e7c3ce475d8f561d724bbc78d12eb1e3c37449738016026432d87990cfd197e005865d8cbe19724b8c51112df1b744b6c77d0ead25ae33886ee92d31e7c38c496780160e2432e87870e19259633586da92c718e430a89618f3a257e3cf878a92bb1e2c4adc79f0db125660e781c70149255e45b88c3117a0c841ff43998732007a4aac493099613924a9c9530876113c47b4953925610f447c4951923e10ec490494f8a7a22b24a6c8a7087622a24a5c5490a7a24f24a4c5491155) (ReplayFast.packedGroup 6 0x292e1f784009467007400d80130ee1275608780ff0ef923be07682c691d7166c54948e787aa26c2471c01d003622d246fc01d00361daa3dcc01d0f71236e00e801b0ef9235e2f785f5112d234e537814c91a307e412948cd894606e40c6489d926a154442a4883909a211c4b9486791ba242c3f289728d0f16344d845b585fe1a1a134c6670e81079e134820b0466079a091c0fd024a048c0b086a700f2029219cc339008616d414b4849921a114c406482982ee0bc23f5c7eb1219201e3c284410edd1fbe00f84530f091fae21d89088fc71f8c409845511f11f8e229844f10110a3e147828d00891f7e15e82bf0cbd1f6603780c28fab14043c147cf8b2e215a091c12302fa035a3e0c6410c721264255862d0e191ef6482826904da004c3dcc01b0f1d1eae1338269073a02923cfc6590cbe1acc38685a3040d1e6617f8a328f2f113c4ea401f8fce007a3c3c7f70f0d1e163da87848efb1fcc3be477b8f921dea3b8c7c50ee11e3e3ef88d68edf1f8c3b7476d8fde1db23b5c7b90ed51da63f587688ec71ef43b1474f8f821d3a3a5c7d50e951cfe1e48a4a8e6b1f6439a46e3808e1b8a18cc05706310c363e8830c86a30f241a8434d87920d321a7c3c9069d0e763ed873e86930f041a4434787820d1a1a2c3c106890d261888348868f0c441a3434586220d1200ec01d0739004e009839c8037006c1ce401f91be007a3c3c8ef003d1e16403801e8efb23ac00f477b913a007a3b8c883003d1dbe46d801e8edb239c00f476b9052007a3b4c8e3003d1d8e424801e8e9f219c00f474b919a007a39fc8d3003d1cd6468801e8dc71f3c00f4397872e007a18cc319003d0c36186801e871b0e3400f4317862e007a332c6e30cc91a56371869481331cfc04c400b8e7e002a37fc73f0dfd1cbe3c3872e8d731e1c35c46918f0e1a42346c7870d191bee3c386fa8e171e64385465b8f32196a378c7990ee119ee3cc867a8cfb1e5c33e46c58de21b12369c6f10da51c1e3c787068bdb1e7c2f646898f3e1a22340c79f0d011cae3a5872a8e131d2c38446b18efa1ac2399c77d0ef51cc63be87628b031eac2c046858f561a120efc7ab03bd033e3d580ce8bdb1e142f645818ed2160236ac76f0b011ac63b685808d131dac2c045078e9e141a242c73509091a1639884848d031ccc24242c18daa0b020efc6b103bd033e34480ce81331a1404c467d8cfa0262331c6810131002e331800a8ccb19940054afb88722c8a56fc55f15f52afe17f8ade94330b8450c4a9b862a2afa520c435153527562aa89d493cf0bfc52042a1879a0a821d8c9e7076119ce02486729597113456549bd8c1226f25aac6071371270630389c0931f213c4c74a6d8b5a29b2525c3191495074e06081d2843b01fc10e4231809a08c2117c04d045d046e025811a8a0f0c54283432b861e0caa269c3c309a50ca6187832880d701240354069809201a2033c04900cd0d260278348868f013c1a34345809e0d121f0c3bf07c104860258120823f012c08f411d8096047219ec31706790fa61e383e8826f014c09b413580a604d2121c0550485254658a895089b70f2c26d433b862e0cea2e0c3cd0b81170e1e685c286a30c641a8434d86320d321a7c319069d06b61e581ac96970f2c1e38b4a96a716f427e852096a30d2c2944ac186962b02341c6830131293e0058a4f0d1d2bae2548aea969f0afc15e81fb0cbd2d3605a85d48cb7196c0054b4b89e624323cec49d088a1e725a4c5e90a211e763ce8636968f14442f482c88f071eac3c14b4584d20bba32ec00b0cba1a825a1c3e709e51e363d487888b071e3431585829683194459fc4c908452cf621a844d10211c6609982d48dc31e543c586f10f3e1b8438c8b3b956e0b1a59cc63b12fa0b2a559cab30c7510960968424966f029459ac05300aa0b42572c8bb15c92cce2ab8a5296630bfc597c26d05dd2cb64b0863696571fec0fe88148c37181c30d4b298a9e1862593c4d113612c961fc83fe963f2c7c04c4b2389c60d5420b4b218892111447c4b1f8cfa1e5c3564aeb81e62baa095c12b09ae109258ec5bd0a492c6e315863a8d6b1e6435a442b869610aa3b9c05902c51a0e3b98682963311142268812962f07f443a43b98772131a58ac445086a24aa589c48705e12c4646084cf117d2c3e046819a961b03b43fc433f862e0cfa585c1fd15511c9e1f584350e4e185a584c2c90d86093214ac091042e0a521fcc5e707f2144a583c127084d2c161e683c90a5d286616a82d30252286236dc62b0db52c0e29e855511f92c0611d8a6510292bfe03f816895fb045c20c4afb869614a421589978b6e265a57cc10302d52bde10181f710ad263e424898f10392bd657a855b0a86216257ac84b0a8a23f2579c2290f112bc61f5841a87370e6c2634aef87b2175a576c5570c292bae36d82c695d318ac3028ae78f3a18ea572c7cd01491b6e36d85838b0618ea571c4c9084d2b86105823504d2079a265c3f10996105a56ec08d15b92b7e5198a4115bb072c0d246598f2e196400546f58f0e1bd256dc6090a92184a4e1c78d0f1e1de233bc7870ced1c9e4e183fe8cd7139433587268d7b1d7435e4ad9858e2b5e4c584008e23185c3c5879f0e3203cc55b895c87131c441c44ad583fa15341294ad384560b62568c4b908da103a507c3db06d1)) (q (ReplayFast.packedGroup 6 0x28a43ab8a9698db031c08d4c6b8d22046a1fdc5ef11920fec4018623085e17d42f8861f10fe230c2cb8a290f361e9c3ae86c518cf319c1a08aad118a0b4c115823b108a15341588c6983fa0932556c5350c1616f45564c678b2e28a43cd875d152a22fc30682d30456319c4628b538a6a2d4a633c597132a14a442285b70a9a0ac46174aaf8c1a16f455743fb8bde23241fd859718cb17c446143fb8bde23243e588b311720fec32087a70f421e8c4b5898d0e361ccc2f888c30be617d445e887f088e03b422582cb11de08142f587df080a1c54285832518c7318c159866298c70c2c2eb81bb07c131860df8b4185620c2a1fdcc2d0bde23243e588b3117228a43cd87a70f4231743d4898d0eaa21145a085f1118617cc45e843708960fec4778723092a129445f88b70bd20af415f82050a1e197c29a870d118a15dc1a58b62968317bc464862b085e1f342b78565116e0d3c462843f0c1616f45a088be98bb1e9c4b5898d17de31740fd81ed18bf317c60f82c698bf036c4b94c5d85960b140748c1e98b72fbc3314c598c561a7a596cb2d0c25315e2518b1a98ab0ac429985bd185d314e11f82d898a30f642744c4f83ee094a042c67d0cf20212210c4210a5926a64d483fe989318c46244c4d87d6105a625c0cd0235312631989b0988f179c28f48e787be239a622c5eb0831310e3ae851e96d707f45b54b61891e126c5b04c4187b215642ea4ac78b3617424f2c969080113c628f87650ec21cac3d7841706c7178c614413b8a7213f41f5843302760c84246850f13ca0ffa09dc4330686183c1f584fd06422b1c28787510eb208a4384841b082e0d8c1b384c9079e04ec278847910052dd60768b74987f0d0c4c94c3d8e561d9261dc2b114dd25d64ba830a8c7b18f44d385d29873262c16348d381d21b64185802511a530de10282c8986b20a45a2878686b30d642ea4bf583f62fd25bac1fd16ea17a42f38a1705912dd60fe8b749823164c6084c3385ba0b5a618c9af0c8130be51489a70ba12fe62cb81fd0e46256c4b286e70f422fe2616c5f510fd2da65b485a5185725b43d18638985318342678650971718e44d385ce87f3165c0fe863912fa0b120ffc443093a18ec3d087550e361e6c1908553150e309c61283ff0b4616442f585dd07de0fe41c48b8b03fe19925b4c5a516d1309e19085530a1e179c1ff4c2587da125460c863a939f10dc4e74c1b888e127460d863693330ac44cc4c23888e2af2610c9af0c752e062ab8b80983f1f7c3314c1d89522ba260dc7a10e36101a60ac445182930663d0871b07fd305624e8ae697e3242c5f84b81970218ac60a4c1787de100a60acb81117a200c226861d0f1625e431d84a5092a18e43ca896b117222cc3e5858d18272fbc4d84c1189fe2da2607c8c314ca22da606c4a31061302e08780ff0f1d30261e784fa980f0f842ea4c058bce148a601c22b05a5300638685010cbd2ffe3db882713612ff624e8ae897f708fc2954bf997de18e4320862d0c5e12944d84bf793b225a419381ff15152fd633f8bf383da196a5f8c7e511ba26c25f7c2af17db06ec1854beb906a0c14439470f88aa23d2256c70f09592fa641a80ff021e007a5f3c4a50b3a18da5f2c3bf0786138a5f1c313061e0ffa5dec50117792f865b78b9b13612f7e43587bf10ca26c25eec90f11c21fa44d84b81970221125edc54917b317dc42b4bd78c0a25725eac22908352e065c088c897a706ec3314bd196e2052a5e7c05b03fe094a5e6c09100892f2e2db8b5112652f262ff89409713094c0ec825096fb08c41284b7196e209422cccb7d171216643854bc78b32162c28683890cca0fbc06e840295472a8c1f04bc5923a0074009801b0f0d2e065c088bc89e70f3c27947b9920a1ee25e1c11715752f063048a48976f045c16a4b81976e2e025dfc7df0e192ef60f78510977703fc08788b4976f200c2fd887f176e17dc4614bb9857a0afc0fd8972976f1134521879501da2ed64c68bb383fa0b2a5d8cad304992ebe126802504a12eb607f810f0f092eae24784e49753012c024814a974f0efc1e285d4873f0e841cf8406974b0efc1e184e897470cac4e84ba187aa126c2714b9f88020e9c2014b9d8066196c35b4b97972e134a5cdc313061e100a5ccc05f037605325cbc3ed090610025cac4dd0cad2e4e267812097230fac1f78a4f02412e3e33e867f0de6196c1f7840108060e9c1954b8d878a0f0c3284b8b83de14041fc878297132df428a83250e152e1e4278013003a006c3b14b81970223225c2c77f0ba92e0e35c8230970317bc4634b7f8b7a182c3284b7d8b1613fc2884b7b822e051a5bcc5bb0b1617425bbc60d126127264e482c48f73004c3dc4b758a261d6c3ac898d0e3e0b242f58a7c96e7108416b4b718456045c16c48df8026237a58bc1f7162d2dbe025804902912db60fb86d896d713f429d8510946722245194b6983f214425b3c1bf036620d25b2c8a3003a004c00d877a93b7276c2e8477f8e921dfa5b1c5290a5a0a8c2e04b6181c6277607a8966932719444c9841685530aa42cd83d913b92d7e190851296bb123c24d838896b727643bb899a96b3119c5abc56313e92c8e33186fb068d1c1e38387789527154c1908a8a807b00f40d248e38026238a46dc01311b506f602f81bd029929be032855904a5) (ReplayFast.packedGroup 6 0x34862348a50841f15841074aaf8a6a2aba68fc609143930963178c24952f14e454b43798ada0de266bc2e3153d302e1748cd6978310d45e041138226302a5d6c1051759238e45d88e291b7246446d473f80ae1cfa1a8c05706a10d3e02b834e918f04ec4634d1d83ca090a68dc541056209323acc66716b9034606881688ea310cc1a183eb09fa14e419085130ea21d6411487090e3e106c1b38403022e016406c81669a3309b417a4d1780461a2a0e9c07f02d60df40e9816697e70b1c16280ef17e5345619182050a25344e01780f68c3f2214681888c877723ec681892c851b111c24e8ad68513165c30f428789fa14e42884197860e16b4322400f8116003c021803705120a1c14682f101860eec0cb817e988f08a43ae8c4708350ece2b6833306f20ecc28b4d1184763432687c1110ef934362b0852c869b015c1a64d0b846e0b4a684c74918a1341e101859b18ed34162cb85f11155340e29f85bd034d3406098842c87b70f6c0e084ea99ff0f6c2744cfd85fe05dc0d149ed8a7213f44f64cfb999e31ea67cc31f0646259a5b9c9950476015c5b9834c99ef18ac3284ce9906e043c6744cf5866a011266fc5971856337a037c2b700de085c12f4c05980a106a1bcc07706660de2679c23b05ad33c62cf8a28835703540d54cef8c1616f42cb85350ba21dd44d3c2d30eba08ac66d49978b2e12742e889a70c6d0fa61a58b51132e108a1d9c3b307d127960dc849f13c9171e218849d099e18ac3d087470f5e18dc27185c7185133b62cb8c2e99d712a45594ce98ed203fc41b4ce7855a21c21b1cc0306c53396156886e99c70ab443b4c678b2e319c66f43638c1a2edc1b14ce18452292266fc59718ef13f463b49e593ca13923b0c5970c561d8266ec60b16a51d8631b860b0ec11d9618282cc8ec316f4395c79b0eba336a1b1c4cf0b7a336c3b287610e561ebc1b1841899b713f429a852099b317cc2fa888a99af15bc03f825e99a306fc66841ab835604da66ac10708e2103a5b1c23f05ad00d60b2803502d113b62cf883e883f08a430684d10236107a19fc34b13fa2d44211852d16c6014c1e682a309ae13b41c880a506fa0dd4038833e99a7214442a843110a526a63158993894626aa107c21f041e0c6429648df905e237a278c9a909c5069e1a1860d0872133c27885e10bce264a05fc1a7017d14be2b3834b0a5d334603284510299333e31685910c71333620185e70a1d1d4e2ef85e90ea61862249c493099a1392600c4ff1801332e09289c6999304b422f8428990f12646434c8585960b1406f80ef0bca0af451a865f0c7212642558c84998f080c2d282c50bca18e2500c24d14021862662c6590de60ca2661c96114511d4e3a985109983111424f8710941b0b845064a158dce1ba44ad89a1142a0b1a65fc9a1197b152430a4cbb836a32e6159830a996f0b840948168996b05ac0d48166996713ac05b86629963037c32f4caf8fbe329a656c23b19570b841694a5f8bb617a42a881fd14be1852654c1f5040a1f7c32d8ca781be0b1a652c2c50bd2144a651c1f50cbd303e09d88c70aae303c11d8844981f04ec46385550a92303a650c0b1015a13a264fc6070a8a185264ec1f118bd326e0ec82c4993318b42ca8638992f06fc1854c9592f2127458d4c9383ea0b12343c2b30b3a1a1a0d7c229083904d60d7813499230c6c02c837a991f06fc223849d09c9323606e80eb0cb5322e24a89b08e0f175c1b5c70706d504ee09d889896eb18bc2658b750c7532262488c878c5e18ea63dc63b0c720eb4248870c947f154c0fe8321147e07fa632c1c1136114562cb8514985b0abc60dc1c106152dd64bc8724827704ec61647cd85960b143abc0e90fbd1c763ef80db058d119e2cb81fd15aa1afc4ad89d907f72d24162413b827617cc45e413b98ca1d5c21785ef1192165c09d88b708ce11ec23a88bf1006230463d849d0e361e84320413b8bde23242cb8757085e0c8409d846b08c6200c46080ed0e3a178c60d413b8a960d4c2f788c90b2e1d5c21783fb0f9a22fc1a683eb0e3a230423c880316ea211409d89958aca265238ec3210a960d4c2cb850907ea12744ab871d0e3625b43d0850f0bc218da56bc0ed15ae1e9c3d0898d0e362cea56bc0ed146a18ec47785e315ad32162c8870c96eb0c845ba47578bde23243e588b311721d5c17182e5108a200c2f88bf911851d5e1fd85ef119218a429985f111861d5c2b28563108a22dc62ac5970642187a3abc8c507f617c446186290bde23242cb875718aa21123abc5ef11920fec2f888c30b2e231431485330ade1d5c45b4c678eaa188a55ac0c106ed04ee09d88c48c471e845144621953e231230fc1fd0a2a28fc61543fb8bde23242f888c30bea21fc2f988bd0c3e188431183fb0b2e28a43d386c50f361d743e588b311722ad4633880298d315346344ab58b2e28a43d0871b0f4e26343cd862b01da1c8c477820503ea080c2f485eb057e1f7c55a8b9f0cca1b2424a83890b76098c2c04a17942e0b2a641c1e9059530fe1f884d10c1a16f461f4c7f8b1a31fa640c687136231fe316863898fb16ec4d84acd893a2b3263dc3eb01da2af24d5c9ab0c7531e64c682c498ef14d42884c75845614924f2c9e50e8931ce2cb854b156131c61638b4f059531be514863b17ce163424a8c128eaf))) (q (q (ReplayFast.packedGroup 6 0xaee46787d7077a06c415d890d038217c44d8891909221fac57442bb85762c162f889188abb035442783c9047613dc6868b05123224442998d7689ef0354427823b0aca2c1215dc635078e0f2c308865309f213dc217848d15d1084e08780910345035615880d50c56084c2ae89190c6a0e4c1ca83c707960e2c15d886d11c6181457686530f2a1e2c4b58979061618ec0d8848d05e213dc17f8d8a884b109448447db8b3a12ac32042138726028410987db02fd084e109839507260e2c47182ff057621b23edc55d12320e541c9838b11c61814576878b12f205dc3ed88de8427084c1c9838b072a237c2ae89190c0a2bb43c589790fb7157448c80d50aae35cc58d85970952353448842bb81aa167c5f94213872a0e4c1c588e302ee157448c860501aa2bb43c58979048a1f6c05180a1013a0aec51485890b2e167c488886d0426368a6c9c5970f3935de2cb8d729a9b17f44824bf38aba24646bb80d4969f1a545ae47ab899e292206ac91d0aba24642ab88a301aa364c30e8795131a25ac46787d7077a2fbc33185f9120a17ec44488ef169e369a06ac55d1232155c06a8a528d5f1f6c050809d097e07344148dbb0f5503563c887330f2a1b144c6896b072a0e4c1c588e31a9a0bc46d484dd0aba2464158855707920f3418580d5015a02d412885d5045616f4298891481ab20341c988cf0fae0ef405086630d0619fc35781c3030605fc06280d505aa0b744448d2717e6352e6a582ca9a9b0e541c9838b11c6157448c86050562155c46787d7077a0bf418183011112237c43681f70c2a1e544b5898d06160b2c4c181b51a9936fe2fb8910884b0f241e584249b5336a42ae89190aae1fac30e8795131a25ac48682b1119e1f5c1de830b0382198c2fc89051b4e07ec6decd270fbe038c1634dbb8122040c0d24db98bc62dfa294c529122936de2468b1a9b6b0fac26789e49b1f167c617455d8aba17d44444a39947218da3bfc5d70efe31420efc50103bd15762ae8db28b4316846c6455d856215742a085bd19da17c448847758c561dd43bb87a912f21944241863a8abb0ac446787d7077a24542ae89110a9a36cc31582890b2e119c1fc8ab1004e1f7c05886628abb15746c74db38bde24726d8c117083936be5a787229b5b323433f4dab83ee0b2a6d4c5fb1111084e11182130739369e46787d7077a360e6c186629b4b02dc4d84da385260a5c04887aa9b43198c6cfc2ab1835212602e8c1e8fd71fac4244d9d80ba094a649cc930cbd366e01887de9b33134c3284d978382199a596c217165936562518ae88077085c01d82969b270f241e5842f0882364a3f5c3c9079610bc21287ea996332c43864d93884624226c8c2ab1361280e29b8a029b1f0f241e685288d9f1b3c13f4d8d854e07dc13f4d8b921a128c46f4a5794ae327a6c4c4c5096a00724edc5bd1b12223c43982ad13b536262de861f1b16276c6c488709b170ab46738d899a0621a21ddc93d077624d2683c5f11281276e2cd8d070a6a276a4cdcd070eaa1de429a859b055a266a23ac47508c60d326c3c56513e931de2e885bd14a6250a5adcb5b18ed361649180ed1029360e1628d81859603d43ef4d7f927a07f44494a638dba25944b687a114c504de24a8bdc803308fc00c8c5305a6054c09b4d7d847e314c0a782d29af718344464b6b8f4217a43aa85108b8315345ad8b6a853b0a742e04d7985ca29a25f1cbe301c6196a5c1cb830cc5293e5278c6c9aef155c6b94d758a9235ce6618a529ae30bfc5a24d6f8b7a33b26b6c93f0b2e251a501ca0318ed35ae1bf83770ac60d426b4c6410f4e2634162863f1155359e158884098e70f646394cdf83fa337a6b2c2b110a9357e6ab854b10ad16ae2d58d5e9ac724cc4968c67125d35862d985ad0039357e2d8801c9abb215442588531a0621626adc85710ba319c42c4d599ab215342a0893c9ab3215c29a88589aaf15342ac88fa9aab24ec49a88550512223a6a9c46b08f60d32507c5d90c710e6e0318a0e87230e441cd4d5192b625e451a82c69a9f0c2c16582c5055e35363318d4b81de1f7a6a4c0ed08012fde0758bf69a8f03745254d458d6e08c2154c3210551350e29b86129a831f7c63d4d3f84021f7a69ec32108923332596c091052d08961128221043622ac43088430b4a15445964d3b84ce0a4269cc17b05e134de2298a429a6b07f43cf4d33818e0482698c6831a5f1a4c0904d2d8be2248a67dc8d512061f740fe8cfb0eae1b9c5f786630b461e9c695c98d0f9933ee0fe85e5058a25943748c608b4718ac6678a290c76168c24889b08eaf256c4bc82cb058a1d5c67d4d2989520fac2198ab29a4f07ec0f6865e963f2c7c0e148d18aa62342692c17b0345122e0bd848a86c710c41b144678a9a119a154c1f9055100fe19a803e824700540914b9186262e42393c6090e4d348e24e862b0c761e6c3d48c29086208a41f5860d099e105c3d0871b07fe1e943a48afb14920f1402584e509c602d433186fb0b7a0d1a659c2b319012e3e5cd8b8e867f118419f441f87e2107a19ccba519650aa62ac82a8807f00fc19c47518c1e1d4267cc30f19f131f61e28c7c91cf0efc4734b2787862c9a091c2e10245311e3078c468767087c1d94cc5861e331261fc633187d30d617f8c349723012c5c84bff905a2ffa441c7bb1105) (ReplayFast.packedGroup 6 0x249c46380110c0a11742fe893f04ea0b2442d83cb0c16250c2ef8463058e260406c80e510f220ec57084b905fe20a4517877d001a02444ac81a488c718142fe894712ca1e846b68a288797181422e82c910b622bc30589430c1a24c423a88ff0bba177c2fc85f7124e0f2c49f42758c0a1174164885b115e182c4a1860d126211d447f81390bba24e40df827508a224fc23189470bf2249c24080ed01421c8438d86710e8e2a4408b842709923142231c0110c0a1174164885b115e09d449f860b12861834498847511fe11440df87f111d2245c2ef864d0d62118c46382c51302128c07480db03ea21e441d865f15c20bfc414877d001a1e6436dc0a70cc50f2e22583cb014119360df86df12ca1d243d0864d19fe168a23ac23b0ace272a231c60508ba0b2442d88af037e182c4a1823b0bbe0b1c36f82d914e22dea22ec47508ba17bc458445d88ea1b6c30688a708ba22940768463115210bc3ab44758db610bc306860b08ea24bc22e8463124a24dc07687570bde25123abc5dd0bb22b3223ac6db059218343ab846308ea2654429475799ae17bc36d842f059218342ee85d910a6215442e845d10a203b4566438b84760b8c2b2838a8db7177c2f986db114a17bc45888ef12ca1e846828a288db717cc30586db124a22ec2f789450b2e177c514897d11dd1b6e30682c90db617cc3ab82cf0bde17c466b85dd0bb62144425885d10ae112c6af87cf01420c8456247578be617bc2f88757101b0b8c6c34757859217742ec885110aa2174076849d18461f3c51c46db99ae214a361c5df08431b6c16243cb931623ba1c5c42105ad0b26302838b122e23a43f882c90796249a164c2c90c0a0e2c2fe8563879a24fa1c5c5f3071617c448787e911c2248c1e5c2c90bb2177c47789650dd21e8463742cf8ac6118c1e586c30c520b3c4fe46c38ac617cc2f8833e89ef17c449a438b879a0b2627b860d0c1618142ed85df101a251c49989450eae0ac4467838b05921b0c36e89010cda25b41a585f10ac625042a68ad51922144a1c5c0ed0715233e4a381fd1a0d20362f7880c917717c449e46c38bbe0b243618c3a914717c4496480d8c0a2034444c5f9124d0dde020837690db0ccc18b480d8bbe23bc36e866d0c0a22bc09c824505860bb42fb893f0562300c63447d78bee24fa3abc9471276118c49944f78c0a13dc2238757101a0354493475789ee111c30282c30bb21f5c48b88e90fe2249c62e8b1b094212442fe8a3b127e1d5c66786e718251f5e27b84470be21f5c2f98cfa8faf17cc49146af8bfa249227bc1bf0272177c35781fd056213dc18586e712b60b1c2f887d689ef13dc35781fd0c0a249c417c5fd127d203635781fd0be225042fc89228faf17cc6c244f7856206fc07686af03f607f42ee84f70936325c37386e90dda25a434c874914fa2ea466881bd174a0cac37a86628e2b19142f7865689ef06fc2ee8d490e361d1c27b46b18bb219344d546af837e0ac421244f78c9a1392212c5df13920c2a1e6c5d90bbe0fe21e5c56313950f264a1893111fe299449f43c78bee248a1dec92d0b5e21c21cec4e5074213a21cac4c30fb90e4e494883d098212cc5e2438b8be624a215dc5a90ba109d62fb85fd128e0a3449341dd85c62dcc31440d58bf2251a050c32114f9004600880a11232182c48a84f71145028630280118022035448c80a1120a0774510890c83bb035448c83cd01aa2464050890500220774406844d0c25077606a89190142241400881dd11e6112430941dd81aa24640508905002211dc30988a3086a1092050c0d5123200440508a528023004448c80d5857636ca051c0270ce50046008888905762892008c2bb123a17e400840a18a9217f448840778d72198a008c795120a00444c6896b0576247446787d7077a22ec180830310da20bc15680f306160b1c16581b503ba0afc10089728023241406a83c9072602841e588bb002224244518d0115060bc4406817f01da1e2c4b48795131a25ac46787d7077a23bc39185eb03ba01dc0198c5f013b0acc5f6407788061014217844d088a12345a5880d039a2432008c905086a0fac15d88bb0f1625a43ca898d0f22247446787d7077a00442008b9f08060274051886d168a17dc4888077064e0e7441482ef105e098424b82c7059617942f487df0a1a1c342dd86b080ef0fac21a878b12d2100c1908549173e243447983c707920c6c06a807706ee11dc40680210f221ccc3ca898d12d6233c3eb83bd058e0b2c3ef850d0e2a318a051c795131a0aec48e82cb040636fa04ec98d12d6233c3eb83bd058e0b2c04b81dd057e00cc4b94011917603cc41780e301da004204bc1c11971004640680d9086a0aec1c5879512d61e24114891d014602741ca82ef160a0c2c0d88b55121a1abc25f8275034a004404b4b558fae0ef426781c11782198c3488c6c960b0aec177880d123a1f5c1de82ad056621b433186af0d22243408d87aa909f199438045298a6a35ba06ac0d5109d0f361e483cd0a6614f429447eb855a363a2aec60712c50aee451855d122a182c2de80d5109e0aec48885970a6a28a46b9879b12321d741718c0319b50aee2ae8915057628a43d089a116090aee2ce858d05761fac582cb5516091fae31588cf0fae0ef43c487950f161ea44b5897916fe0c2c31d84830d0d)) (q (ReplayFast.packedGroup 6 0x1ac443c898b83ee154c4c54d49847e0b4c0ac8c52935b0494515498b96d216942f4891880bb01743ef4337885e04b4235845f08d2225449c885b124e23fc55b833702b6343c41d849f1316341c4d64d0f81f2040c5b1877c956f2adc41d81b901e6127c4638d07128e0c04686c87916db0a9c5b64d0781e618ac57585eb15652ade55b8c9592de251a55bc7f111d2245c24e862b0c761e943a483db1a0a07dc43c82ff118d0cde235889510b624e423488ff08be249c3f888e9122e10bc64a8947093a18ac31d87a10f4a1c6c3a483db1a0a07a40fb8879118e2adc19b883a956f2bac0798ab6866f11ac23488ff12721fc448b88e908be249c4a38a3f127e1fcc0968d710c9a1ac464881cb033605dc0bd877d098e01b419b80449a0b18ac24e863b0f4e26346c14d018596032606482bd01ea25ca64ac46b10b611a447f845f124e24e42fb8c95131620ea64ac5f7025a325411388c719f71fcc64ec6b1165e286264acc95118e314c515877c992b1fcc6408c91118d32060e58c80992331bc51880a4990301b4044833b834a0114262833a98df090416c40118022067a631c5f713172254079893f14762a3c4c582ca98bb057416a4c518262035c0d68d009877083410d877c984704c45154c1382620f2c06b4c09896613045194bf3806a35ea5e6c20310e52dee07989e4811f023c0d24911802600744884a6b8ab629ac3c589790f2a25ac04b8c8096e7025c4d84b55898a2b72582c2ef05e2099c0b980a495ff040c0368af78396058a01ac6050069284e2ad8a6a93e72fcc3be433d867a02541da81a493c30ed426349ad8bee251a4c3c1031799244600d87848d8716dc13a464b820603e43be4629815a09422edc2331425176610f80890089158e62889ad06150cfe036833e887310e4218844311ed10e648f843911e91096036816a879b01ec19f438b80f6029219fc1cb02d509d61588c40806b00d44578563071609d4400846b079a0ba42b285f10be618a42f7833f0bb622ac45288b1084a227a1e6c8430bde22c42f883cd1155158e30588ac87171834453403584ea00d41c588190c1618341708943126208ec53444fb85c233ca1c5c2e3071613ec23c8563025a176459a85df9af22a5411b834f0bba2bfa2ecc23b1af1158e66b8b0489f709d42ed8af716e617cc2f785f1101e206c23a8815101210962cb891087170b8c13a8425071611ac096842913ea15942b7834e871709d457b8425071609d41718d8715ed1096582856504762dcc4068d530a5900d601a885b13c2251c212856289af2b4c1254425806a216c4f989e1128e09d440c860d12621194096860b12861fcc3f888e90bb2177c32982b1084a07dc0fd81ed10f217f4690892711fe2bac2ac883b039a135c16380d901c6058c32d80590d6e13ec2468b1b0f4e1b145be44fb8bbe073426b82c701b21ac446344d785621b744b287330f422c6c325848d18121752212c2b104ea2064306893108ca04b430589430fe61b0c5aa8425091a15640d888ff09ea13ec26b898696ab0ac42ef82c50dba19b45d849f3806a216c4f9894712721834498827510322dec4d9845f11fe249c64a8b5496f724e41e6893f0c1a24c4305894304ea206452888ff16aa25e45b2cb1b093a17f44934b5585621ddc3258c4093e700d442d89e18bee24fc1618a3b056209d440c860d126204b42ef82c50dba19b45698c6892df0c0c46340358bde182c01a894510b20f3445d42cf869e2a5201ac9f30bde18345bd85f3059e17c42ed896f006a214442588570f9e2446190854b13c2244201ac9f30bde18345bd85f1059e25bc1e689f30bde2d945aa84790be218345bd82cf025a25bc2f985d90bbe248c5758837039a059401a80f90ed22fce11f82d292df21742f9896e96f724cc42985f1079a24b25b9c60d102127ce4f985ef16ca2d545b98a8516092dce2f985f10a4e18344998853125624b448f849d03fa1b0a293c46b025a35e4314852708512d5613a8b5496cb09d42f782e516ab206c3fd83cd169717c440a496f8bb6177c4948941120207f4190855312dd2cfe56e8480966f2b7458bcb3509012c16305860d125d2bde3058816959b16cc26287148e1f1134387473f8a621cfc2954ac58202343a1f2c3e517892afe00a800d0ed928e625a84c516c9289615b85b30b69286625a84c511b5279e2d988da939712cc46d49c98aaa152447d40bb833e068c0d480bb03a9265618182f0930f29941f38241014925f6009801b003a1dba4b8c01b0026007400f496d8ab6154447d495986620c5a19ac4c1066924762fb88aa9233298c16249158562155c4bb433f867e1952488c5d90d3d243649084bf106124261568c96920b2bdc58b883e91cf15dc47348f386962cfa09ac1350845233e1008c9c802300446c44799802235822d5c0110b5502fe00880be80270044009401b8022006a091c01102450076008801c8eaf004450c471f80222cda358c011157d193600889e68bbb00444c3448180221e62052c0110149118e008895888bb25c41624181833606942438180879706b4213433582220cd420742c981da2a4213ac45d0c0a0b2442d860b1286183449888af08ea23fc11d82c30bba177c1e5894704ea0fd422588ef0c061b7c4b285610e3e1e8453e8a290636162428b820f02620b6213ac60508ba) (ReplayFast.packedGroup 6 0xed4154842f0c2e1e2c4bc800110a221742058a291b7e13b2000c2a9085e185c3ca86d3131a25ac3c487a9030604e46d18107081636fc6d382a703ee260c18582cb0bca0af415f81b103822e340d2808104ca1b24365868d0132000407b4dbf820e1ac46d9c0531b53015416c4da790f621a43df886510d6363a6d1c42f120623543ee88f51252363e5748d8b892212845354d899ae22c4c4d681a51b0f02443c749c38552270c183830310fe35de21786170f2a26343628845142f10bc43182a703ee22dc50b855b1b39270e4e183b5186717e445e49c3876a287c1548611190210bc1ca8617138630ca1cac6170f2a1b4c4c687890f52060c15381f713061bbc16585e50362070406c8b8d05de09846c6827d01020ebc01481a5072a0212619cc33190317e44284c33990230cc0968d6f8bf211f2619cb631866354e0838b12986731bc5188c32990328c40ad815918de30ce2fc86c391ea26dc4378add096a13143dc87bd0b5a1b0c2c343b58552184421783f508fa04b41da8bfd183f185c3ca86c5131a158c44b885d1202232460ac91b0fea23b417f887b10930a9c0fb8aab1306135c0e0884897fb0c1c1818b0b90fe211430b8795131a305430b8795131a22dc50bc8b30f9622e44318aab1306070460f43b5855218441fa847d025a2c2c50b83b516bf158c4644a17885e056c5b18bfd1af10ed658582a90c220fd423e812d18ba285c0af83b496170aa45af842f161530560fd8b6181ea0b2a585c5f7161621125afc61107ea11f40968c5d085e28c45af815b01f2040c5b18b3506320e5c26d842c96bf04b4629812d044f17dc41486170f16089c3b4874b0ec60c3437187350aa21dc4549c32113b225a40fe8a92844f17dc1fa800d1922022464081a5044e12d42628b2f00250ed630883f508fa04b462983f5135a184423e812d085e185c3ca898d0ac6225c47687f512361fdc3c38c910042029c04481a50336121c26383b5008a07a460f82c4964b195c3224b0b90fe0cde4b686170f16276419b85e9116e230c0fe8b5e8127024c0d24a938a262a3c54984ff0a022d82547c32113b225a45928a86942f0aa430883f5150a11f22b1c62b18290cde43f8b0b11850aa6154856304760cdc619812d024a055c61d8a0d0ace1c1e300847c8ac70aa416e842f0bea24e4383883b0372158c4d989bb099e35ba2b1c2a90bea1d1c47f893910b61fc447489170bf617fc4a38563127d1c1e15485f510b61c1c3a3c601124d1c1e15885fb128e0b7452c89390bfe1c1c69189b28e0f24fc2a683f5020a24e416e842f11fe11f41ec8321025a058402c85fb1ada1c1a2b1c62b03fd0aa665682a88a5b2a3c38d874715310cde11d8d530aca14b2154c42f066e158c17284730552285c447888d1116208426781b91adf127c2728d6f0e85285e154847308f610bc6bb892b10aa23e4490883507d613de0798a1709ed34a63158d28942f07f41908a169aef11cc23d842f147e35dc45184cf1a4620c46c1c1b9135135de2178473147e11ec6bb891f11ea20c426781b90dd935de21785ef12660d6c41e4ce191ee0d6c4154c55925a0d6c41b4a3f90a6214440e835b899e3272154c47308f60b94217835b147e223c420888d110a222c6918897060e217c2f882a9112128fe51f88551aee315251fcce10c5635ec4518d23147e21bc17f813a9af7214c691885099c335ec09d830305fe24cc670887a9af721746bbc30302750d6e239847b06b6223c42a85ef18ab24ec49088f90be224d46ab8c5486b711cc1ad888d1116348c46b435b88e60d6c42988510bde3526691885c86b70d6c09d4a5982aa0b521adc2e508e611ec2178a591a9235dc2f7890110f635c46bc89ad0f0e0244010892907d6246c3fa84cf166a10bc16a82d3022e04a40aa822b048229240d280a50e5a1c94114848d014e1b144b4874309ca19fc20083ff17c6138c18481ed06b609326bcc0f902061e1a6bbc5ef19c3133c47687f5123624a467086e51adf08a46b0cbb71491338615384cf0616070416a8d01022e33826a4c5ef1265306e07c81030edd2966239847b0c56228c6918a3f10de35c452c8b1381f2040c3c74a599ae211cc69187dd11aa240c315863505ca26b43c7802101220b54169812902aa055c12089b7034a029c2468b130cc618ec26387df0f4e0ed44c68a59008928fe47a898b1a59228e3f0890711b223dc48f8a3f1145158e19b842f1272216c49884cf1836352441d81b91a1e26a4238894711fe158c43c8301118d35264988895192a231c08387f111d2245c18182ff135a35244a388790efa18ac0108d4d0dce256c4bc89831a8332646a04d4d83ee0a9c18581c10cc61f7c16289650f4233c264ac9271a46325260dc939066e24c4267885b085e306c41d81b91a1e11c437688fe8ac706e426782a70ac51bb65a08d090dd9343e44a8927193b0fac5bd4c1b9836056c0a88d0e9837225442d8939066e35344a385f9112a0cdc463847d1272216c6a6894706a61fcc60d8c9d10f1306e4938931099e1fc44748917085e0a9c6b0811714921cb4114896b183634026b0c931124e0fac26787f30fe223a448b8519085e32440538d0104522c8c20b4d5f8fe635c4240877d039602340bb819a9a0307dc36b8d01130535364988d231376249c47f88c70c561fcc2fe840b127e)))) (q (q (q (ReplayFast.packedGroup 6 0x190c13585870b6e19442f189569bc30c0c6bbc2d903ca0bba0c0c00108d20d3c2178af50c3a1e4c3a48795131a25ac3c5845f030217dc21684db099206e42728ba5093e222c3ee88d5124607f46a74a6b90fe29ac45e44db9042209c3db882d106220ac54988368303056c0008469069e31440ae8181060628c421681ad09b612d40cf418182ba056c217846915ea18743ca86c5131a117c50b81811616024445a4b0b88d2117c2178b0b1aee222a0c0c18105b2027c1214a17885e2ff41838a171115131e16c82ef05530a7c1214001898e0aa42178de1106a290c000878b12f217ec49d8df18c5618ec2548def8c0224826f0c2a91bc237aa4c9c62b099e06e44c94deb885e290a6f0c2a91bc2131c0008789045217ec6f58117085e18046064ded899e2f02606c7ab15d2158c60647ab92661eac4944deb80020b7416a4de5854e0c2a6eecb731061131e00082a9085e377411f84c714861e2c4bc88c10bf624ec08282dd05f60b344d685ff003e24d41108dd793f621ca263cddd055200042178de11bca0d4c23884c71bad213e6bd885c898f0b7411484c705aa2c4445f88bd022e2f02263c23f045617ec08282dd0a3210bc17d82cd135a17fc0f484c7022e0bbc130884f1bd3247c6f3c5631265213e11484cf08322f0420e85eb06260fcc3ee878f12460d1c0ef8021109d37966f082a9000218443834de38f1625e4464886313f6230a6f0c0011bbf0b7454244c785ba296408281610bf62cd417d8c91135a02e403681a5071a0e5c2634ddd80020b741694ddb8f12184a6ecc1030ee1375e3c48a42800332b40004dd58c2e1e544c68dc91b96198a0dbc1b719fd374e06689dd8d061a4a1a4c6170f2a26342f583f312ba0b140fd81ed0d150006154842f0002223c48588dd0fca215430b8795131a0d24490847113ba374641a8dc91b9637343778dcf855e198a6e6c1b50cc5372e6938aaa9b930afc06f895c93bb215409c89dd1aca1bba4eec1830c2e1e5447c855b0d8a1f944858b1f055e018c12981fd0bfa24d2473c5f912750d26217888f0c2e1e544c68855069220d438880f309520b2c49d81fd06d317dc49a4349885e223c30b885507ea1e2411487e51216184428c8139069211f4495835306d21bbc157866316461a440668af086d3060c21786170f2a1f9c3c589790da626343f288dd121604e458f80a7055e02a4460836912762ba425284950dfe120443946ff83ee260c64c82cb057a0afc4ee43698fce0c0c24082ef10e609840fb827c8693060c21788550fca242c09c841108d223e41a482b10ddd0d262ad86170f2a1e4c38486c5163e0abc03180b5171209441b4823106921bfc35d400185521464217813900020d4c234847111ce1f0c4408887111a222c2678dc787d6185c3c4879304521d24625cc4d17820d1c37c87010d2a15fc4e181c11645270e272839d091e1c2a2bfc7a90c6230a42bf8c4b0f05239e000847108d20d4c1548519085e04e44738a3f140e270c4184a078c2e1e241148cc1140e20ca473c2a9085e0004238846906a6146409c88e71b83185c3c589790f2a25ac3c487a91b82247c48188d50fba24a42678dc595d228a4276c4ed19ed370630b87890452158c503893291cf0004154842f0c2e1e4c3a48789045211c423483530a32370448f88d50fba214445e84cf060628c41ca886f1ae228bc58989b715ba029c24684b5098a2c8c27187b90996239a6e0c2a9085e185c3c4822908d20d4c28c81391b82214c503c4cf189a2f041a38a07019b31b408d80cd12b9370621784690552185c3c48229182a0d4c28c8dc11b8e1bbc1578dc49b8f30540e08dc59646313445f4dc1855210bc30b879508d21e241148c15131a0d4c28c83031b861bbc1578b231b8231346c04dc3860630541a981c1164631345668d80989b133c6264d8191b23602591c3c11645360648388710cc607dc6c089829b831e4c3a48789045211a42178acd099e2f042728117091a0b6416a805502b61ac2566c99502f62cc4566897c9b4f16cc38a4da389020054006876e982b012c0278af10fc10ed6318870c80030aa400083b51829363e44b8d95104130562178c151a9721746ca881c982b10bc4e1842f1056209c3db882d1b1e20f25faccc116e7158c41e4afd855a1bba555cd4b0589212621786170f2a1b144c6861107ea330423e882b103a209c3db882d103e04b44244a8d855e2fd2535ccc110490ed600082a9076a208450f88850372127c3cb46cb893e25a45468a8f01c203c40f7865e876b10bc30b8795131a25ac1da85f90d95270e0dc89148d97240c46a87dd10a220c40dc8d4f03fa0f1a364c5f910610ed621786170f163304415881d104e1edc416855b152617dc41b4001855210bc1da89c30d92000417f86cb0f8622044438841110a225c42f855b0c562ba44b18aab092212842ca8c648d9710bc30b878b12f20bfc365845f14d62174678883e94d7185c3c589790f2a263417f8da7130617ac67886170f2a1b144c68789045224044998c15099e2bf2365c6170f1625e44948cf110dd1b2621786170f121ea4464862b15d22e3424884a111661f2c45b8a6b108900064e183b5055210bc00087c31102221c44b888b0c2e18ac22f87890f2a1e2c44687a912d625e46148ae9145213b624884a1081715e45b940019386) (ReplayFast.packedGroup 6 0x365449441af802200042178139035e1f0c44388931082225c2a28deb0f121e4c1148709176222342678d89111611c44428343082e0e6c20e83f318d6198a6c4c49d03012ec644b845f0ac6222a0d7c011000210bc09c86170f121e2c11487a912f206bc42c884d108e2174315856310a2117c23888531096133c61483430b7e10741dccc7b0d2203320d7c1af085e185c3c4822907721f842678da08773000400881af0772060c2178139169e11c457a8bb1078a244c4838d77834e23c25d8c139085e00040c183b9169e11c430b8789045231743c589791762307c47e894518cb362c58d4c1f8c2e1e24114878b12f21ea40c18139183e2c6c2468c511b7e2c42628c62b16fd307e62e8933183e24025d8c6170f1208a462e87950d8a25ac5d888fd10ee251415381f71b3a35325d8c6170f2a25ac3c4822918ba1e2c4bc8c5117613176188831311b2133c20b4c519636124425082a910e221a460fc4cf1bf12ec630b8789045224cc476887b099e0d244248418969f185c3c589790f121ea411489251252247c48188d50c562c6c2678349185212842488419154f16fc3858a9d8d1e03321dcc42f0c2e1e241148c1507ea04e42b189451266246c46487f70f561514424887b03020bfc6b8848d1af22cfa0d7c011085e185c3c589790f2a25ac096845f035e24a448187dd11aa2c6c45e848d0942124462e82a910de0e4617f8d88855332646328de4835f00442b187f50022158c000846915ea06bc217812d183e185c464842f0f1623b448d846912022a4c4a0834f08be04b46b88c5d1af231443c38091044606940cd839102f6004c16c83b905522a9a0d7c12d085e185c3ca86c50ac621ec15381f7176105e60e2819a80230004217801100a604940a88179111e242c46e87e510aa290c3ca898d1ba210bc52187950d8a25ac42a89370a8a1f944858139030637fc4608873060612046b88add003e12d42628b31002505e66bb8011025a045c000842f02f221644208853147e133c2388a4310961e241a181ae82f300440968117000210bc6f68001002204b46bb81790252014c08b842f14861e241148a9d02ea29ac2678301145e368405280a7169d2a7621783f508e22bd454e8df4969f290c3c4822902ea133c20e8bc106220f046ea883082f310bc09c817907ea11c457a8b4e9aef00440968117085e35dc42984cf148632043c48229178135de008812d022e00042178d771bdb224c4468545099e18743c48229083a2f041a1888b08e222126bbc42f14861e24114801102a204b402981171aee17e46f68c150fb937b63c48229085e37b445f8b11178222f26f6c3070272120456e848d096a13142ab8acd166206043dc4d77885e290c3c48229027217e450b826b182a06b250bca1710c506b652187950da626344b587890f5208a40c1830304d60bbc13081ad1bda21c2008c001085e0044447890b11ba1f9442a8a430f2a26346bb8dd09bff0a9c0fb8de504a637f60568b1e9bf70c1c6b884c69aef2304585c3030997378426340c59aee131a008c011000210bc06284cb10b2210442688470f7620744298a3f0372133c52184710f262bd44258749036e069c4aa839d0b7e26c2265c0c500220004217813916160fd42388af50c3a1e243c982290e9237d42678da1153a22044438893110a20840d38343036e06e42df84cb0cce0e741c44a9d885e2bd430e87890452133c6d087930e9204e46fd81b91b922a745d282af0cc637543488311023610726fdc42f15ea18743c48229099e368409c8839104e20ac6fcc3430692105a6fbc839068620aa6fac61d0f2a263444687e1120e23644198dc9153a37ce6e58dce969f18743ca896b0f1208a41ca84cf1b422d3c42f8821054e2a726d0c04b009e10725a7c61d0f261d243ca86c5131a2d3c15381f713062a741658253057a0afc4138d16969f133c432881f10d221ac587c1b71ba90e56419839510e12c2e2178aa495cb06e418582af1ba92a960bc8a6b0f330c042bbcb45098d05e630b879512d605e4418886f072b06e46f2417982ea133c30b8789045230546268bc1078205e4449885f104215141538aa482f33304424881e82eb22344198cc1123d03162fc8011072a21143088001085e04e430b87890452285c4318307118a2c4445f87cb117a15145e08181091a317416c82d502b6031456e819f047a2b940ba87991649031624688b3117204e40ad815d034a067c0488095116a03140bc801b023615dc5a74a178c2e1e24114887f11722c4445f87cb117a21245e043959bc20e524eecc490d062e7c3498c6c84d70c0c135888a92af00343b1458784da161a424ca430f2a25ac06686911b41190e168829f05dd0e2e028838a872b000418184c6802b00540bb8b0f014909ae1ca886e835b07dc1538de513063634165827d0382179407a83af171a02120c0c7930e922f943c48229099e29045e084e518da07044ee401185aa117c008884110a2330440e81811bc221120c0c42f08be004442884691082330440e8bfd0002131c4224011800211a42178af50c3a1e544b5845f030200445358d77060206b40dc8de510de212442f41ad88d2117c4108849106100460c0815d02b610bc000846915ea18743c589690f2a1b144c687890f520d3c22f8de1142e2c2c2fb842d099206b40cf8011091a)) (q (ReplayFast.packedGroup 6 0x107228dc6170f121e543c582290f5225ac4bc8c5d0a361fb44898dc51289146e30b8789045231743c987490f1625e43d48cff083210742f585e307e60f041a18651120216fc28d8c7b15521cdc3468d1299ff241c49987e111ee2ba467b84a1092216fc4d881c119fd341e217846908e2247c4928929099e18ac30b878919c31ea45bf4c6b807a000421786cd022e04b46b78471123e2494267861b0f122dd611487a914b336e420c461f8c3e224a0dbc1b711fa20e40dc86171a121e4a0dbc6170f121e4c11487a90e9231740db8da1083210742f183f1078237dc32881b90b7e1bbc274839d1b4906de47b8833037206dc52c4a37816e312451b89b094b30e745d287e11066312433384930ca216fc1c445c180f2072c0b0403d802200f42e089471a462a0c49845c1807a00042e086ed8ac625122e0c03d085e170423489b31bce133c376811717822bcc30d49b387ea05d45b98cc11a46225a376c01100fe0b844f18a5902c20a662b18d78807b0fd400882e1000210bc2e0807f0d9a045c0298125025205440aa8b75128626cc2678d0f149220ec11489910e861ebc46383030dda029411b82ef04de0a64138877d04b2286401e46ed899e1fc44748917014e1bb25bac42f00221704366805302520004234811713ae2cea5a6c1e904b52cee4978abd899e2f04579861693af186c3c482290eba30544eb84cf07860d4c1708d0b014a029c2de853d0cc60b4c37d822b068a14924ebc2e113ae277e68580a493af029c3c4879304521ea43a48c5d182a2f0448386ed96fe2e8462446cd9502004202ecb3500b917062e080108cd7224c66088388b830fd4541847c80bb1a9c052401180ba17d4008405d80ba215400080111bde24e421789370a8a18742fd893b0f1625e458d84a9106a041424687e70bfe24d44fd88730d6223020d3ca851255017600881a713ae069c0088a11034e0fd402e885d093a35ec000842f08d22bd42c18612834f00442fa81a687230d0c0dc849f0cd631320d3c0110002069c2fd83910e8e133c208842f1bd61e2411487a918ba368430089251252240c2a28cf715d216fc250849113620abc0e08976872300440d383910c02247a1c8cddf0021069e008805d034e0e44271cd23128d0e4626782dd1bd61e2411481ff976e2f020d3c05d0022069c48b88e90fe2251c4d9862b11fe07fc123c5ff127d069e00885631bbe24ca02ec5fb00230044000805d111e24e449b885505ca11ac23d8473125623e449083430a8e091c49d88c7085e21541e88835034e0e4443943d18952341a1c8c42f1ae20bfc52c82d5022e04940a88af1003e1c9404889791b6e0692123c5ef12710176008800100ba2254449846b08f6187a02ec0110002091c02e41a7854e07dc16a82d3022e08ac3668af080bb17044dd842f02721bb4172846b08e61a0442889251252240c3ee88d511ea133c1a185471b06069c41885bf00ba21bc1e8848d118e29641c843d18c56133c58d89ab16ea1e940e0874913620f4427146ed9376249c47f894308be340c498405d899e18ac15381f700ba105c20e85eb07e6046c162869112ca1e8463d405d83ee1cb4392898d0d8a25e44c1825300ba31ea366c9df049917061fa86cd08d6213c366847b08d610bc2e08ab70dda348c4804ab79a462512376c42f08d611ec68185c18fc2241c46c88f7126612742e08b1a8d9b10bc48b88e90fe2216c4a38d23093a26cc58d88ff0b831e843d2871b0e920f6c2bbcd050cfe198c0f681fb1a4e2f8c1f78abc848f0044000824710b611ac23d8d5c848f004400082470aee26ec36686ed08d611cc2e086808ddb06e44dd842f124e23fc22f8931099e1bb2366c83b08e620c22bbc42f0aee0b94235847b19c22adc36688c6956f133c1f58b7b1a0620e2366c833093e03cc32b86e7072a0c045874577885e20ec0dc849f01e6231c32b86e70e8a0c2c27282a710f215dc26789b28aef0fd4217847d11fe04b455b85768caf256c4b48b3a8b87340c67042478022000432b82471376170c6b74681926211cc48f42478cae00441fa824708f626cc64a88c700022d321d7c4cf054e0fac3738725061629240e08d010cc6199c34887df0afe31b45ae8ad8810307dc15384cf0d9a256c13e8d8d130602041d785e5057a0afc0d28c290cca12342df868107112d362658159161d0f161e28942961f0bbc1698aa7853e347232bc011000210bc235845f08d223fc4938ab7118e04b426545c388e611ac4dd891f0b8324942c3cd0311e90f1632b8a2f056217dc2e1893f0b82162432285871431091e1fa85ef08f906be56e80a480230044000842f035e223c48588dd0fca215449d86170f2a26346e8842f0c2e1e54362896b15d2123442a89370a8a1f9c3f2890b0272060c6ff88c110e60bfc6b883c5048e24840838b3e848f24ac48587e50a8a10bc30b81830c561e44399855d15d20eb446e83eb092a2a9c3278247055e2d344bb42478c2e1e543c4898d0eba151433189b1163e140c37787830a421f7c1238b60954f2ba424a86170f121ea4114862b0ca22a9c52443c5825a131a0d7c011000210bc0d78d8f085e352c2178bf5176211c457a86170f1208a422f8c5d1bea2c3c1e28d7712252c3e30b87890452133c6d087930e921ea45878d9518a220e2587c4cf107a2c3c4804bb19062) (ReplayFast.packedGroup 6 0x421483410c2e097466085451039019e00080670722027c46381950332078411e409f8a32066404f812d02e60b6468e82f6847b146409680590ac6185c3ca86c5047a1e243ae809f00020b3c16c822b04862a541b7824b06d6230c27e85370a450dae28b85ab09b20dc2125c8c90bee24141b9423d813e0b6411582431ae2378443d885d054e07dc125419980021464167819500ea304c096836c832b07840008519059e304c0968163038a072c2148057014a06541b589e8832b10a402b80a50332216c46382d904560a6c14f8195047a21e20cac1b103ee0a9c6f286e90d82093429d8195127d06662148057014a185c3c482d904560a6c14f837f032a066411ec09105fe0a420ccc6170f121d744828199155a215a0ccc6170ad61e520cac333008a06640ca82f083c3000428c82cf182604b411e8075152a0c640f082d886db10a41b6838a86ff21142a28150847b07a428c82cf182604b40b181b1038a072c2148057014a0f4c42d82d9045608f418c837f0e9a15ae3628d1a87a7015c05286170f261d241b6837f80860dfc1e78ae309d10e461a08a9486e70e44422853b1185019e0008519059e019c1b98a9487231b14127884480cf000428c82cf182604b40b181c5039610a402b80a500ce0db618c836b847a0b6212ec1510f11019e0d8842906da0d0412e8045012214cc03381510f12184c42d81f710f105462de815084bb07a429980678b7a019c309885b05620c2c372815185b21d7463a40678b7a1e243ca875d131a147c2f482c4807b0fcc063841a8023082c12c82b5056e0292000c01105c200f40338001126e054416a406f87d615ac03789350ebe0c84334415188d624ac23d88f9068611cc49087e511ba0b842178117024a055c578872913221cc439987af00de0544152853f0b7a147c2ea85e10a060f741e9821f964e2dfa0a8ca1b04ba097c00f822b043e27b449a406f8ad62abc49a4067807a17d401e801105c20004033815113c611cc235842f00de224c492892f07d6133c5bd8839020603e43b6406f88e611ec235842f00de0d6c2e1839086b7040c07c8c6a80df036423d846b0c2210bc340888d11ee306c41981b9093e2a6432b874480cf1b3401e847308d60044000842f00ce0d6c239847b08d610bc1c885c302ae049423d846b0c220b84217868111ee20cc0dc849f06d629e43b7806f04be0a9429f83d90b7a2e1454c436b88d620cc0dc8473085e15ac6848cfe80cf00f4239846b0002019c492892f0bde2ada033c6cd007a11cc23d801100ce161c267815502520494029811708f61844170842f07d62924392822912d21d0c4638d0b014a029c53c8d231a061f4c478874b1202198c010808906061bd40d2848d06c62e8419583fe80cf055c092805308f611ac170842f0c4a29e4033876e80df085c6a14067804223dc3f0890705c2091409c8757014e01bc0448d4304be0114152831b0cc614fc1ec85bd0cee1754033836a9a87087c4ed4391911a22144458821099e0e42689c3630b0d342623d846b0c2210bc34088f7106614b624f852c8b87170c2c3435b91262494497835b1071341e3b8876f0f1e0d6c3b54cff912231544914c6b9a061d2a4edc9db1259282611b8258878704244f1801e807b00f41e18939085e17ec2ff893b126a18ac52d46f7859a17ec2ff82f91276375c49a43c3807a24e43f288dd1216000449b8011085e223c30b87890f2a1e2c114896b131a1aac4b483c3022e04b4092815102ae0d4449586f708e224841f58bc109a231ac41a80f31b9225741658a09057a00cc32f88670d4237340b8830b0156062a635c2e118d610bc2ec4c6b8a6614dc49a85db0766007a2ecc6170f120b842ec8a79003d17663ae87e511ba0914010864f0c920ecc49a84fd0f06148415e82bf15790ece19985d907651bde4958939085e185c3c488f90a860d0c2de8c46878724e421786170f1625a43ca898d0f121d743f288dd121624dc1228a8312560f0c06c8c6b06a611c4504892107d610045cf85c10e0e20d46e4849712ba0b2c2f482bd0066197c332865b0e1a1bdc35b85bf065608bc29b85208e0f040c38345c185c2278a1e1c92b127210bc30b878b12d21e544c6896b0f121d743f387e511ba242c1708c6b08e201fc490816107d606c435383c3106a03cc388830b141225741658b9f092e0a9401985e90fbe07a4168825f0e1a08ac29985bf0a410f0e2e083c298d724ac49c842f0c2e1e243ae82e111f2150c1a1841715e7193c63a82d0957b196c35b822e8e0f03e400f403d807a004400086cd022e04b409281510e0e24c42fd8601128e348c4934707885e1c1c2388af31376133c55e8831037226a44da49bb925e26ec48f4af385c217ec55d8abd15e60b3417d88bc95e7083410d878e957724bc55d82cd0bfe0bec182892d1bc6350a55dc20d04361dba271c5fb09c526ee419849f0bf624cc315863b0f42268430985370bfe24b239bc7930e92268c691883c8bcf17ec4a2441784521d7420b85e71576148a28dc073020617040b083c3838a029201ec03d0786249c22f86810002250c4dd8d0311fd137e2df8c28878700f4000842f027231ac68386cd022e04b40db83c3099a133c499892f0fc2236447b862b0a86157457484df0d0e1bba0dbc1b70306146c4498885111a150c1a1861315e6))) (q (q (ReplayFast.packedGroup 6 0x17e42fe8947127e28ec31584fd0a762da443c81ad107606e462b87a712d626346a7414f829e054442281958002327c213812d0329109e3c487a9119218ac5c687cb1166131c45f4151829e00dc619414f85ba053c01b888711021f0c0a8812d111a109c2638896884f0b7450f415185ba053c4208545006e222c44388810f8600040a88897193e1e243ae8427098e2232213c42906820b64115852309fa17f4448415185ba053c01b8a1e829f00dc0a788510f76211c426800102a220741ce8853025a17e4213885d099218ac265cc5719c21e6a1cec1b9099e10ec68f86ef0f121e4c3d4874909d20e744aa8a3682a300dc0a788510f76211c42685f910ba131c429812d02a1131e267843b1a3e2ba43c487950f26128424887a912d61d2467b85bf1362070418583d3816e13a20a8c519035a20fc1e987a1134227040a843d393f605462fe8856829f00dc2a28c9f0f2a1e2c4b5898d0d8a25e40a880d9029e0db41e9837f058e0b2c41387b7105a0af415f81fb0cb630b433f43d38a32151464f8795131a1b141b6896b01b20b2c0fb86c903721e64163886b061621943df82bf1be50db609c8183020e23545898d71077a21ba0a8cc9f0f1625e43ca898d12d61e24114803705ba04e40a8811700a604b41b683d306fe209c3db8833099e10ec1f8c34908310f4e1ca8117193e1e4c3a48795131a1e243d482290a8a37d462e84cf1b42107420c83c10bc60fc41f98c290b7e0d246e581b9073a1c321b6cc9f0f1625e43ca86c5131a151409c818306e20db421d89511266236458d83bd091a0f166df887086db060c64f87950d8a26343c482290a8a146409c8c5d06de0ef41b58b3106d90ef615381f71306094c16582bd057e012468b437186062654177817b06e20e562fc8950872316144be437186060b742fc826b0f7a2d542404151993e1e2c4bc8795131a25ac3c487a900020dc40a8837f107a065419e883286ff06e418582af18ae246c47687f51a9e198c0fd8caf1b95065664f81950f1105461b880010a8a327c3ca896b0d8a0b3c3c4815106fe14643cc437f872a207c3df886b10ca10ec57243738bf221ba1b8c5191616092e28c8001035a092a1b6c78b12f20db46db8dbe86df1f745a7436d830624a41c98dbe8497151464f879512d61b14167824b06d50b3e15381f71bca0b3c129436b993e1e243d4887b10e20cf62678c508497327c3ca86c512d6092c17bc2a703ee379426b82cf83621dca125cc9f0f121ea443d8ae318a1066600a806d0f1d00de0cc88c705ba066444a885b0fe223a448b8037029e036428c81e1107606e412542438862343a0f0c7f111d2245c08180f90efa35c443c81531bc2251a0ccc037029e0b741fa819914d6040c07c88b510fe075c22286170f221ccc3c589690f2a1b143c4875d01b222e442287cb0a8a0b6411585bd1a360ac42ea8c4119b607ec1ef8b8e83330b7401b814f033221042b18cc110ba207408180f91bc21d8a0ccc2dd088a185c3c98749006e053c1fa80010272090c16781e1104206640ba42cf85ba053c08180f90ee2378412ec563112d090e2228037029e000409c8cc100ce090c4198545088a185c0a88788848711142b186170f2a263401b814f048603646bc824f9ae236ac43d42438a322c2a01bc2dd0a3200dc2188445122e23a43f8885b1262225409688c7048620ec0dc80f30497127c5b688790f32251c3158b1b1aa22bac3d386e7057e26346a78a8d0615090e01b844505ba10c4498812d118e225442d87f111d2245c28c8b0b128e054c43c81ad9ae20bfc26341538c56127431d87a712d607dc6f281c11a0902061c58af6806f0b7428c8037099e0fac0d6811702a610643968725045226444c687430f121ebc4d18d230c2e251c48b88e90fe2216c44a883b118e25bc17782f104c205b41e2887903ee2d8404041ad806e133c16e83f5027206b40f0823d9a1e20ea0f0c4cf08220fd428c861713661e4c3a489a3154a20720d6c03707ea14640d68c95118e348c265894680cf185c3c48229189a0f042678bc11b42104462e87930e921e2c4b487950d8a1ea41f585450302019c24d848f03c232844ee84df13610786247849b0a8a0d0c1e084cf04a609440fe81fb0a3a19443188b5d0e1a1a5437a8c6d174506b601b82dd1a4614640d6887f1616225a0d6c6170f1208a462683c11a46133c5e08da10a3204e442481ad107e21746fd8844835b04e430b8789045231341e084cf178236843ca86c50002151403381ad02c606c437741ad80b22b4c1284067855e374a01bc3f50a32019c42989310a8a379c01b811705ba05d445f8303111a1f8456681ac806f0b7449883f510a622fc6f38175060628c430b879512d600dc01cc1b10396379443888bf1ae2368a01bc2dd1262185c3ca86c50f16379c1fa8175111a23643f0890710a6000409c8163006e08f45fe88f70aea07845498277125a0ef428b8039067908f602c82dd02ea22341c582d904560a6c14f824f03ee07f443883bd060e0a4a0f0c93102ea132c50b403780b207a401b8253117e0a9c1818871145e00546b8876e83332b8c4d1406780ce000416e812d112a185c3c48841032b15140a8c4290682054204fc4cd1755019e096851900ce027c42d883b037203cc24f83d10cae251c46386e71bca1e6443c409f825a) (ReplayFast.packedGroup 6 0x1ec11343c5887617e43c48229099e368409c826b189a29241e080cd0d261bf43418347055e070451e42cf860628c40008893124a2cec08b82cf10ee35c45178abf0902072c57f80150ed90b3e0008de5059e370c57a41ad8f261c243c58979006e00040d68839104e1edc4168833025a0f145b9883d106210a41a0834b105617f4227855b0736168c41b43c58bf20dbe690824b90621114415855b0bee136a0d6c78b12f21e544b58001035a1f0c4408887111a04b40d3889714522c6c2468491075a10a415480570d62217a0d6c0370002092c3c589790f2a25ac0d689070fc223646f38933123e28a458d848d09220eb415483c4835b1e2c4bc89d90f2a00040968c13035a31bc17b836b0ac62c6c246836f081e10a418d8057069617f43588875120a25b452f851286df21bc6b882ff15ba1e3c4db8091038a06921b5cc6f0fee21ec6b882ff06d50bde362896b05ed0dae3c3817981222bfc052817302f106b6096878b12f21e544b587ed11ca244c4a281ad14522c6c43b826589220eb4154424b8f2a069c2fc87e1131a25ac48f824b10e237940e08d8084970c0c56641a7860628c40968b0b085231bc02b80a50396058c05c83cb033500de01b88c1006e24e412580d910aa1514132888f05ba041408688351242069c52084a913f109962a287e511ba242c09c8c9f0f2a25ac4c686c502a220d46ff87071ae221ca125c8c110aa1514125888f0bf624ec30a878b12f209946f8883484cb0b7428c82fb161d092e2a287e511ba242c09c8c9f0f2a1e2c4b5898d0d8a25e40a888351bfe21cc0cc81951275066617f87e71636123459f419585fe1f9c2408add096a1314598897082a300e40a7cdcb057e329a01ccdcd1b9e0c2a01bc039118e00e401b814f150a109c0ca8d1f10a500e601c815101b204340838199122e23a43f8885b09ae22520ccc03902a2041c0868037029e2a14132843b0332092a132c85303c2258464f4151807200dc000815106d6251c300826486db132c41d4265950a0994498433d8fe61202132c85b04ca0cf21b5c15100720fd44444151806e2a1401c814f02a2214c125c85d0f76211c42684c682a318040a841e19266315c4194151950a327c3ca878b12d626344bc8151033210ec446837f1065066664f87890452151462e8df5099e36840f08c9f0f1625e43ca898d12d60dfc41e882d098d054664f87950d8a26342a28001150a0fd409c818302a210ec4a988d9111a0f341de8b1710e1054664f878904522a1462e8151099e36840cc81e1912e221c2634199993e1e241148a8502a2133c6d08c5d03060fd409c824b022e0fc20a8cc9f0f1208a462e89ad03061e54362898d0a8a0fd4000813912661f84446824b15d20ef4029848d06d6103c6b88959183d053e2fc8039806e00e40a78a850ad5053e01c8037118e2a144a888bd027217ec42288bf00ce21fa01cc03901b200dc09c81510332249c542814f12622254267843107d604140f0419982a200e401b8139150a053c4a885850272137c08281991a92214a0ccc5450c2a379c267873682a300e401b8a85033224c42fd815083c3279441d4151924e10c4267885b0fe223a448b88951a1e20ec08180f903c21df408b8d71149221e4396822912d605420ccc037150a00e44a8836f10a2151430e8795131a1b140cc85fb11150666428854503320db4418436f8bf600dc54289510072290c3c4879304521d241b7888d099e29244d181171042040c07c8de10ee10dbe52187890452305409c836f109a28fc429810301f2133c5248763109235c441f436f94861e544c680d9027215140338df5183635c46d58870807300dc01c836e8ad722f44648d23117d0dbe542836f150a25442b5858592061f7446a891f098e24a22b5ca850c2e1e241148de7099e358226fc7c31082223444b85451b12185a0a7c14f06df249c4a38d231261053e28c819912a2053c1b78850829f158c6f3806710b900e601b80010072053c19fc5fb10fd053e2fd88950bf6222c5428951150a21044468c9f099e1e243c982290e9229244d181171042059c0b2830300a207140a74039806e00e419f88c689b32a14498433f917a04e42228a85108a019c45f4039858600dc54280390332249c121c931099e090a0ccc183058633040ba89030fba23541ce4039800200dc54282c30072249c428883112a20c0c1358a31145e35c44db81cb033205aa01cc001006e2a1401c891711d21fc442d87f3107624c41818a31099e10c40a7811714921cb4114896b02a221e4240833f1abd05466f281c11a01053e0b381650c8602f40524039950a11145218789045200e440e8853060628c42678c4d17820d0c08b884b02ce190c1c54039888a290c3ca86c512d62a1416181390a8a019c0ba803902ca05ac029812500b2053c43882a7189d053e2408d7100da1dba01bc14f118e00dc0a7892705ba225442d87f111d2245c0a880d9020e135e41d81b909ae251c62b87a712d6263418582cb058e0abc5dc44d7912a03645a084cd8dce256c16585f71475054601b814f124e0b7442d800102a204b449884cd099e251c3158b7f04cb1eb44ec897916361234207831b0bfa24fc51d84fd0a76144a0a8c037029e249c16e8150805300a413244cd829e00dc44443a9875233120a8c89510b61fc447489170a32)) (q (ReplayFast.packedGroup 6 0x216c44a803712861fc44748917124e00644a38d23093a2c6c49887a70f421e944c6871b0e92348447f844307b6341433f866303da07ec3ef8be3058d02063f98d7118de0bfc0bc877c8033015c42d80371286020441d8019020603e46be877c8103249c0408d21048502064938c6311fd006602b88c700ae216c44a87f3006e250c00081a7060628c4040899510520bbc0bd877d04de09cc00c80a51432023c46d4081924e24c421884cf06061fcc01080810dca08a4524811715fe3242040c927126210c43f888e9122e04e404088791bca0ebc0e0895b0cc61f7c4c14081860633ea02bc0370002015c06c808110b2092c16e80fb020a04240868227103a21444298cd31b69092e01b808110b2015c127885d0ac6214408580fd0495093e0408c810102210401b885900ae330440e810301f2092e6be87628103015c01b800101020b7407d8105021204342fd80b9044e0dfc4a8878904522edc6064227825a10a45b183188103015c01b8081044e2bb41258b5f104a041c45e422795da1e54125896b131a093c083810b01fa089c6be876a849f092c6ee824f04ba222a127c78b12f21e544c6896b049e1f7446a890312522c4c5148b1b1ae20eb424882a8849f03642b1824f053102e6376892481032bb404080b900ae04e43ca896b131a21fc1dc88b90f9622cc08381511049020657685f90101089e3f688e51226224c0a8883881031e5405c805701b200dc113826b11160204418426b92a205d426787930e92268c410826b0bee315219bc66b1249089e08180f9044e17dc19b8d7d0ee10cde07c810301b209ac6be876884d72ed43ca422792a2249459d876d022e378205cc5f9017106b63ca8614817304b402b803715da02e4535810301f222d462988c48173015c01b8795035a222c49280b910622c4c6908d7111ea113c13541ad825a00dc00082270cd60cdc0d68820866f1e543c580b906dd089e09680570002040c07c84291bc20c6203dc4030642288a02bc07b00ae0b7454288530bf621746918a1080af01ec3dd8847109a015c42984cf1a3e1e243ca878b0f5225ac4bc822710ba28a42768b1a844f17e403d805710a610ec42288411a3e1e4c3a487890452133c423884d006e2164000813910a228fc62683eb14920c0c08b8a3118de089c425834707161be438081630d2a06c419b42278876133c68f8789045229243c987490f1627644b487bb108e2134113849b091e17dc42b83210a9e274407180f51802144c0fa865b1539089e1f58afb0e4d015e03d803710b2000402b8617089e29444254057825a01ec42080010f2a1e2c4c68979108a089c42e856318ae2c6c428881d091a10a402b85fd0d62215c663883e844f210400081a7103a3304640407b95da01ec11385fb1192158c30088bc844f1e544c6896b00f6089c0dc830b055e22e43e588b310fe053c33142278f121ea4114807b0272089c43f83c511922d7c3158b8d0f9622cc58888bf08760d241cd83cb9ba610621e2c07b044e21fc09c85f9077325443c48229117a0e6c60a88b9162222fc3418a490d2603321cdc2af03821bba19bc57f1385089e03d80370002089c5af88bd118a294419b844f116d0cde096842906821e4c384878b12f21e243d488c514a217f4464862b171a1f2c45988b71186168c4b6839a844f17e403d88bd088a01ec43f807b000204b401b88c513fa17dc19b407b80f60b7454282270c020dfe4a88a42844f0b7454285fb0f161e4c4bc8749044e060c0dc836b099e10ec39b898513690dc617c887a86d7060c0f042278f1208a416e8a85044e133c21d8da118ba0dac300879512d61e2c4bc82dd0bf620c4481892915d2123424884a1166a1ac4154c2a910dd0dae267878904520b746b042278bf624cc31586010bfe247c6c9892c80f700dc03d822715d909962228a42844f06e400087890f2a1e4c114896b131a1d2412582270822133c21d8da1134631745d28151143d092e3c589790496315c44b424b8f1625e43ca898d12d60dfa113c7950172224c446812d143e06b63c98749037211144d1849f099210ac54c8884817333042fc8081931a25ac48187dd11aa054203dcaed006e04e43c4878b04521ea44bc81ad0822133c21d8da118ba01ec410882d01022dcc05c883c81032084208843b0bf220c41258353140d01ee0d684110f1208a421d8c5d099e36843c589790f2a25ac3d48037000201ec04088971a46222c1138b31181236fa113c897110e217c51482651635020609c8227082210ec62e84cf1b4202041b5811717820fc21b5c27706e226b46df8db706d50dc6208843b18ba133c6d081391b820dc44818c6512510dc613b856314560daa167c0a70901020621d84cf131a04e404082f71306045c6224081882210ec62e84cf1b4221ec435862b0ac60202113c411087631742678da11226224c55b8945017318ac040ca2919ee0d242bc83b9083101ee2088789045210ec2678da10f2a1b144c6896b006e000409c83030bf20b3c03d826b078a313452481170f8a324405381cb02c602e459181a50ab612340c0407b806e1e24114879512d626343628411087617e416783031462133c3c88733000209dc517807b022e014c5e084810d860dc41e6407b860628bc13b8a3100f60c0c3618081136d01ee6d48d71060610ec24081cb02c6) (ReplayFast.packedGroup 6 0x2e600c8cad017105d63f382e1196a0b5a05cc0b91272223c00c8001126e078449d862b02ea0aa4541835112a601fc11e837f126905d600c82e10002290c3c58979145205d449081b700fe0a640968351047a165c49a41b7926e23e41a7824f199224aa0bac93715d21f9c00c82e1000212a441a8a8312560d441f581b7049e05d447c41e1817224e4447801903c220d412585f905532a0c4a8424b926e24e43f288dd12160064122824b0bf2248214cc07f05c2059c4e3810b0b82007a127c0290686150c5218789049e045c3278c46849f1e243ae8af28497290c3c589690f2a26343c4875d1b9203cc388895d0596129c24b85e90bd60af420180330cb2199400587df0d660e2435d8dcd0b7e08bc37785210cc614dc155820683c302e449c801915060e542fc800100322a0c1a880b9125624dc49c888f0fce24841f581b703c205d60ba824b126905d603f81750252290c3ca898d0fce0b8429b824f01b21c1c165823300222f32127c07f05c204342ec41e18002006405c893912420fac52187930e121e2411488f90a860d0c20d811702ea01641b3832106d105d61708174836f290c3c4822905c200a452488f9022e01fc0bac1670b821c1a05cc17500320b8400080b9153e251c3158943150624c4267836d128e348c49381070fe60b840db816b00f21d5a0dbca8102521fcc17082988173006465681750032000415483510172093c0db843b12a624bc0f0807f047a1e8449689a1138106de4d98139073a133c1d7807f1502045c0db43af873a133c1d78a430f1208a43c987490f2a26343d482e11502045c20c85eb0bc60b1c61480d902d606c437785cb09d10ebe4108d83112d0e764998d951065093e4d98951049e222a05cc17505520d4400c8001017210ec4a88953126624bc03f823d0c5624b41bfc53706df165c4b140b982ea0aa400c82e100022cd405c8a8102520dbc03c89de86df2a04094810705c20b5e0b582998396277a05ccde9099e0b8405c8a430f1208a462e80291b420b5c03f8299022e1eac20e83c1098d0a6617089e305310b5e480856311e90a660b3829916250aa6541801884e7271c0858318849f2fd45d8420f847615841078a0c82eb0064656801902ea17e449385f7127e250c1708a8306c624c20bac5f70bf200641708001049e09cc0ba812d152a0b5c1a0822b055109ce4918891198220da127c5f70bf200640008a8312a2093c68f84cf0bf20b843c482290f520b5408b8bc10832178c5bf8924849f24b4446891f05c22cd445f824f1486342c18188f70f1628c419089d9014a09cc03c81cb1ae2306c0b5433780fe08f6197856d06f507fe3f9893f0ada0dec2ed886c834f24f42b6837b0bb60ccc3b6417582ea133c0d38927086208f20d3c4cf066e254429b8d1f0f1208a40d38da118ba0f041ce81ff10610bde4ce861285530cdc27e85370c2a2674291424f85c201fc497891f117e342c1818a31014a072c127816884e724bc438820313d509ae03f82e10ada176c1bd833300ae27a20bac1751261093e08b89d684970b8403f810d0ada176c4f48a8502060d441d9410d824a03e40b340298a86290c1a181a70f11006600c85f5021a00a400c82e50002092c5ab824e84bb18ac15389fb0b4a257c3d3896b061602a458f424f8be6248442a85f1126a23e42a983211aa9092e08680291276223c42a862b003224dc2f88cdf1269090e2f285e108b9089e35e8524821b00642fa810c834f08a46d88416821b00642f9810c832b0c0442f41798b7a269a086c029032a213c000801905ca0434014817912522d5c31585f1124623d41588c7282f30654000801905ca04340148b5702f2225c691888c82f310e417285f102f2069c48d88ed0fea24cc48084cf07d6154c5498725176e10620d3cd231145065600c82e5021a00a432a8526821b00a400c80d5109e000400c82e513ea006401480d505ca04342b481a7032a224c44883631119069e4928923125206661588cee832b05e40fe8d6306c62ada0bcc9411a4624b2086c0190be215ca06ac2e5150900a62f78019803224e401486011bbe24844a88a430f1625e42fd893b01aa307441a40d585ba060c082803710e62fac16682210422007c02bc12505a900de4fd85ff126900a600c893910aa00dc49b888f005224ec02b892115da21543f288dd121604e43ca878b12d62634362897902a220d408388c1033221cc6ff85fd1139015e02b8b211a422c5202bc7e511ba242c5218ae907a21e543c58495094a20d44c689790dfe21cc4608d710e0e0662014c01912722154576888f10aa1f9446e890b02721e544b5898d0d8a054441a88c1005221cc6b88707032900a649c88550fca242c6ff85f71139006602b80190c02249c16e84e309b1006601b805710b61fc44748917112a0064014883b01aa023e62b87a7010325ac4c6815080532254463810703060fd44a18001027226b42fc8947010224c4267802910f2041c4d68d710efa0cd417f833d165e272c56e40298c56250c3f888e9122e023c010877d00521b9437386e90f52256c3608651077a16dc2998bfa805307dc1538de5038219fc36380290f4e33c2014c005131a1b4c01482ca811f07dc3158d4d0dce256c4bc8d41058902063158107135a04b4528808111fe21e44c582f7127e1e9c5b2401980ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c45787c711362284458862b0bfa22ac2a881fd14be18544b187950f1616444c689d912f231ec16282cb1b36144a0afc5f9003104762de81b68033000400c8842818f0fac1f7811c811f038c52540198032031c00088a111361f1c2f788b1011e057a111c945127a18ac1fc4153860620a2031c1771a32006a00cc0c70002229441180630032132400084cf114e2c1c2f7815f1162127431588a111361f1c31d87a712d604ec0a988611ae21dec0108c2d039718ac24e863b0f4e26343318dbd1a09006600081cb0862110c453889f0bde057c458849d0c56228444d87c70c761e9c4b5813b02a6078c4308d710ef6006445581fd185a34120d7c3030f920bbc4ca826d04ce05cc51c81ae839700042f7815f1162127431588a111361f1c31d89ab0f42070438d857682bb0fbc56c40c987fa300428940c78192000445788a51982111443e8c1d018d010e1d8804306f5006603a801881930004452882302ba348c45888990bf60c0c41480c882bb000445288af0396000445388231132078c2fd80c98002226418188a5108622bc1328795088a1f24450889b0f8e018c175887d02ba17dc45581fd019221845a2877b00ea040c65a83cd145e02920f1c0f902b5018e03181e308e611c41118855106a24e447c855b11ba242c3f28939085e18743ca896b131a05440c042238002210c000842f03c611cc22f847100c6208c0dc83f5115e1f1c44d88a1114e227c2678a130f2a1e4c4b5898d0e9205444c289b510f9078e03181e3106a088c217847b124211ac49583eb02ea23e442a84f71241088e0f1885500c620d449087e511ba242c21789390c2e1e54040888f043b30744fc41e38002210c031842f0002078c23585ef104622c44c988a683c7018c000842f115e1f1c44d88a1114a208c1328cc1093e1e2c3c9887d0e92268c26788a708d2227c2ad83db0cc61b2c0cdc5ff1155018e000806311510606300888e80c7018c000884303061804239845f07ea10bc09c88af0f8e226c45088a710fa37ac267878906920e6c11483ca82eb17d4447406382b2018c000846b114a229c2f78d231161057e2fa887c819325ac4c68de5058a0b2c0e080c880c70004031884280cf040c07c876280c7018c2178001113222bc452806710fa041417d82cd0bf622c441482ef0c5612740f182250ef5019e00088af114a09943c987490f1208a4450889b0f8e10bc09c815d06a611a445384cf07d6019c625415d915e22942b188b104ca1e2c450889b0f8e227c2ad8a931239056e0938a2a80c7018c0acc001115102ce05a8b1e80c7189c031406f81660f4a031c001108601bc28c842f000204e40318411099e11f41a988af0f8e226c4508dc71149018e00082eb02b2057c0ae815b085e226445788a70f8e226c45088a505f628ac2348265113e1e543c5855b0d8a17fc455806310c235c43bd822102e9018e4ec82a703f230444688a8f00c61d620bac17501220cea0bac091034a066c022848713c101be00088ad000210bc0378843099e04e40ba88ab115e1f1c44d88a1114a14dc4e0839b07d606043c486630cce2d7411486910afe2922037c001115a0004037889f08d2229a037c42f00dd074e45788a50397158c4584175800217fc175406f8002210c000806e818f17ec458406f8b7a09d43bc89a10c3622ba028c2bd057e1a2a00cc3330446261a000c06f0bea0064000807900a21d5a000c06f00321804656800081730b8407d837b07620b8410e85db0666015418b4001818e000400c82e100de2cd4541835104d602e449a8939126e14f42de89510c26269c3c440b986a20b8407d80b903a6072c4a181a7124a05d456d41d3887610c449341cb899e0b840e581d3124e186c0bc878883a70b841b141cb85c224fc4a585bd0c360b4c3c4822b036f1d743d485210bc22dfa05cc93112a202e44dd41759342171c2f340c7869e000400c82e100de03ec54a80c7127224dc49088f9125625442a183430c261e241148af1022e0f0c0b340c780020064170834f152a01bc21c85ff0776031c2678d13124a23f41f5832107b213c424e85e6818f24c44978537018d03ee07d812502cd031e21c89310c261e2c4bc80b9106617ec1b540b985c204142fd810d157501be00080190172203417085f1036e23743f2888f126a24dc541892b00de016403f88f9018e17cc49040c7868614e409c83eb08660c843a8836703ea08143818705045225a45788403018e293a037c001003202e440681b7111e17cc170892100de072c47c406f901a2a0c49582e1126e10cc4fa806f01b205d40798834836f06dc00c82e10172000454181cb0c3d06de05c85f3000200640e9807f069e2a5403981b705c210e4540812514f2341a0e9c1b7003202e4000823d0be60b842f88a8306a2074c21c423d817217cc0db801905c202e400085f115060d4411e81d38afa15bc56181d300820ec211ec019017217c40db8a8319fe08f4419891f11ee06e4296423d899e170c4928c9d107106de00c81b700f200640f0c2e1166a2a0409489de836f000400c82e1017206dc0e5c56f13e906de000801901720b8459a8a83036e04a408685f11a1602940e5816b0206078411e8a790ed908f61708a7906b5078609482e1125e306c119801113b506de170810d06a2059c4f1810318361db418b8ac306b5) (ReplayFast.packedGroup 6 0xa3631580ed0e461b644b281bb0f422c6c5f381dd98fe322a0dec015040e072c076828d088e23b43fa891b116206f442e85f105c6335c4a082d505a607744a241bd837e0ac464b86d911a61b9c37481ed12b61a640de8c5e83bb045c11585bd0592336c398869a83971954000880b100a1ecc409881b1002348c24e881116361e9c4b581dd0ff6025c0e58d0483bb17c417181dd102a0b4c40b822b0ec1072e0fd81ca83bb0b8c5ac856503b90a4e4778d3f0e450a0e2d6826d052509f624d83d509d502160fb82ad0cc61f7c4c186dd0da209f42d0808484f717c459542078bde0052050cc49136231f427f868880df27645a3401580020054050880f12421f7446a8903124e24a40df84531a6e1bbc5d887950f161e4c152898d0ce225e43a488bd145201bc2c4827b03d221bc17f82930b6a099c51889b68143005400080a11026242c46e87e5127224ec0768b190373257450a8ad70c2e17ac15e82bf092a12943ca878b131a25a44bc82cb14fa28a4019850d0fbe196438686b31932316c10340a1831e0a34076844711da1fd44a386170142126c370418f9032158c40d40af8476267a00ac001002a206449c8927118e063c246849f0936123c41d85f7127e02bc10181b910f102be49c81bf118e20ec18185f7127e111c07687f111d2245c16586d90dbe1b7453886d11522053408b80af105222bc4d881b91bc20bbc43c877d04c2164c0108085050506e61818d7110522cc44ca877d02f6369c009418f8002005440c8939124e111c07681bf0fe2195c37386970e8a0c2c54884e50672133c3488121011f0afc0ae401580020054409890b11ba1f9449080ed1632185c3ca878b131a19c44b488c112ba0b2c2f58a7d00661f7c0478b670dde05340578662811f1f9c3f2890b0bee24d41018663059e21ca00ac00102b6185c3ca878b0f26263433889690e9206e41ad8015011e203c48181bf0dde22f4152806f031e20c4072895d029a0af4127c0af004a317a0c7c3030bee248c0fe820310a20dac437406f837e0b1416587cd057a0afc07486630cb602bc037868f1726052a047c0011982126c050808f0ff1028630b87930e921e2c4b487950ce226343c48229037e2b2c477872305921bbc12480a10655023e246800110060c0c2fb8815011e080c1b387fc811f000430b880b10061e544c682c505960af415f80f50cbe0dec1bf82950ff50056000815b0c2e1e543c5896906b619c40dc87930e921aac4c68be5002a023c4078831037e37243778493031d023e6608b0d0dc10056000815b0c2e1e2c4b4835b0f2a19c40dc87930e922f944c68015101e22f40df83030dde13ac1528339016e0f3c4ca817b049e21bc46787cc802b00040ad86170f1625a41ad87950ce206e43c9874917ca1b8404780ed01ea200c1bd87fb002a0da414ac7fd06060a541b3436983e2197c1bf40158002056c30b86e101da1e5433881b90f1625a41ad87930e922f9404780f506f61fec4018303131a1e243ae82c510021f7c518837f0ffa28bc14a8369002a36121bfc66303820aac377437b8c2e1e544c6839b0cc60db669387df05890dae6b8899510520bbc0bd878f0f7a085c55043698b5e2c92195c5eb057a0afc53e80270cb6196434786f306560d5c6268120814317ac15e82bf014229f4193865b0cea1a3c0358b9319410d9e598899502f6369c488424f946228bc4db8d71166220a417787b90f1e16cc00785b4802b35c44b4808f17ca2ae412780d901ea202400a81b103aa139405384cf1022198c32784750df6197c40b83450a0214dc28f4015802a06940488784852b35c426284b500c624443c285ad04da0a521b1c5790e190d6e189830f11aa29f440241b980961f7416487b282b7114c58c880e82b304143b2415381c630e40e2400182b2054c30081530be60d6c000815b115e25341b1415b800221f40a9800106b60d9c45888af06d2113c44f815b1046128c0dc8c570f4e1e843d2896b131a26843a4830b06d617f4455436b8372228444d87c70676270405b88ad11e6139a0adc44f113e18ac08385fd11560dac66a83311132056c3bd8d7110c227ec10185a50f36258c50187a90a660fa4456436b891a2c6c3d089a1129218521b4c62b0bfa296c455436788be10bc1b1c7c71136228445888af114e18ac5748617094212443c487950f161ea44b589791852102c514435b8bf2054a1a4c2b3067719fc3318ca91555063e2758339016e2aac341867d0d4619e40b8818d031e03bc1d28279010d054e0a980011149054e19d8153000200642fa887d0692110c1ad889e8693000400c88b106920d6e32a857c8693000424e8b1b0f421e943a4871b011e1e9c4c685f11156228444d87c7113e0c8454383db07fe03d42f58c930cc50cee0a9800103a50bae06c82cc85af085416642a9912e158c44a429980e6059a132c54b0a1d093e222854f151d0576071815c844b26d444541c581c6305a0a9c5ef0002229411e8001115e1f2400c8cc1044a208c4308307113235c40a9877b042e040c0488a6d1472069456e81c5014a092e15a8d3a847b17ec43e4225915e228444d87c704ca1e544b5898d0bee22ac10182c505960af415f80f50cb6367c33f41b78fbe07c41624019803205620afc5fb111d006600c85f30032057c000860110f9057e000801902be)) (q (ReplayFast.packedGroup 6 0x1e2c4bc8215118222a416d85fb0dee24ec60e8a7917d1027e1fa8015001605d203dc1770176035a02dc0010016204c1fa8015111e230402d82fd05f20bec49d8873106a2d9c315809e80b70fd400a800b111e000440985f512722c6430b87950f1625ac4bc805b0bf601ea02dc00100160fd400a888f118217d449c8b190c2e1e2c02d821d12d217d449c8b1903d2091440988dd0fca1f9c48588351ae22fa42ff889d126a19345fb81ef1052120400f80a70cfe219c64683ef1a8e100c246831b034a02f4022405b87ea0054005888f00b617d449c409f854e12a4610405b80160fd400a888f0bfe016a03dc93b10e62ba45f78c99094a072a02dc0011632002c1fa80a11276204c30b878b12f227644b487950ce218ac12288dd0fca242c44e893500b62e6454583250c7612544d884ff0b22144202dc0011632002c1fa80a11276204c30b878b126a091444e8bf713b223743f2890b01ba016c25284950191016e0008b1900160fd4050893b0b06185a005c3f5002a00040c781d300b6225c3ff81bf088e092444a86170f2a1aac005887f06020c0c377885f104209e407389f68017016c1fa80150552210400087ff088e092444a86170f221ccc3c589690f2a19c40df88870f86074c44b818f03d221fc19c8821063a217c0058147029a00942fb889103e62e4403d84030ce6142c2868a4c8017016c1fa8015031e07a40e988970552210443f80010ffe1f0c4438249112a111c30b87930e920ce4410831d10be06fc04f878911020374075812109360fdc2fb889103e6300432f800b05820ed43c14121910e1f0c090431d85e22cbc18e4339893e048218ec7c502f612045128a3285530fd400a805b00021ffc2238249112a185c3ca81bf048a0bb4338818f0672045c154424987ea00540e988d6821f043c41e405b83a60d84000818f03a617d418e805b0bf6081e45882db10b9016e0c781d30bea0dac2fd81bf040e111c3fb88ed1236251c30b87950ce2016c12480e701ba20f42ff894103f207bc43d865f0db61202124c1bf088e185c3ca8671049205321b5c00114150c7618e83f50bf6206c1b5885c86c317ec464431d8bf6206c4a3831d176e22c218ec4470c2e1e5433881bf0553052c124c2490ddd074e18e800107ea00540e987ff110e1f0c24e82a9112a0bb412281208553074c1fa801510fa0c7400087ff031e0b8c1548840863b00041fa801503a61ffc223849d063a2ba444a431d87ea00540e9887d05a6063c00087ff0552210411d8893045612742f8876111210aa6443836083a7063c18e82a90bea111c24e863507ea2ba40e9891705b6216c1b0c447037e12746918b1b0f4e1e844b586710e362fbc64b8d470492012c0a5431d831e17d418e82a884fb21e413e883a863b17fc223849d07ea06fc315863515d22c6c4d581d3122e24fc3cd87a70f4a193c16982d50eba25ac3388749022e325c275814b016e0094124885b0ce60d8452242a98bea1274000881916322ba2025c04b1a61063e1fa818e80b703ac02d418f831e005405085f5112e1274000887d05520b8c2f882d3112208ac11d876111250aa644b87ff1082359c1b484ee84fb35c44ea418f8002005405082a9063a09f40c7836b093a2c6c3d3896b12110dae22389471162232452182db0f121e54114867106d62edc3d5436b85b60b5453c811702622a443c380d901ce086c41e82fb059909f61b581bf040e09f41bd8879118e22bc10a82f905b60b3406c82d514f21aa408b89d502da2a4441d88cd0d4a1a5a1bdc49d0c56111c12286170f121ea45c6812084fb21ec13e88b11192085424f82db05f220f41668d7101fe043e087878686d7206c40c87fd1002200c58c8c1d042a0b6c17c87f906570b346b88bac863b000400a80a105520c740df82070656217442d884d093a048213ec1bf040e09f44a3432b8656127458d87a712d631821b4c49d0c56165c2a68637132e1e943278749191d0cae0df8447122a251a18ec81b103218ac3ce85ff0b2e2052134c26909a501ae1878027056231f418e806a84fb111c0df8a210f261d245d281bf088e245409040a18bf60282103c4470fe22ea45398a20814317bc1038015111e06fc223889501421bbc43f8301055a217a050c015111e081c0df8447112a34dc3c98749013e1e44399878b0656221c44087c304fa21fc17782610242123438a85f70b1222442a48a4d014104860df8d370f2a1e4c3a4878b12d219c422384e509d6351c3cb84cf07be198c34881210296051c011867286cf12d4245432b8bde0caa19cc2d510f90cae00a888f040e2254000824505da09142238d670aae2804601887c840f00540008a26837b32646c84015837a00541038001101e248449488a50c56240c46a87dd06560d9c42882e30be20b4c4918cd70456165c19c892486cf0ac40fd8c9714c21b9c2c6895b12f231ec38e8d26865718ac48188d50fba0cac15986630be21f3449189650f42168a195cc9714c21b9c2c6895b12f21f3463d41cb892a2fc202dc05b029906f61038015037a072c49d88a9065617c41718cd7126a0b4c49b859704560ce62de872b14510cae3f288dd121621546b282cf851a07b40fd82c914521e9c4b5898d17de317a164c0ed0b3a163414a86e717de317c4d88965092a1e8458d429592b635441638495177d) (ReplayFast.packedGroup 6 0x1e843d186c50e361d543998baf04a2175c034835f184d010602085f50be202c2090c95b12f20b1463f8bbe816321f4455859703fa063c2a681211ad101061588075006e1374020812f05ca20141b58179006e04bc17280b10a9a2d2a058c8050a32077407a80e3016212540ba895b12f231fc1b6870c816300dc26e80b106d60ac4315863b0f361e9c4bc896b0d8a05d41bf830b07da193c0568685171219740b741dd900a18ac28c81dd092a05d44ad837b03f60b2a0bac03709ba02c415886e70d7e05d41bf830b0b7602b43858b891a89077631d87a7131a09ec165412f8562137459a82d505a6090411f812f0be204a405280a7033a0dac0588b1f094a1674618419d861e23840c7c54d051104be15884dd100a0dac0978179894a16746188b1f015a119c5a5412f966a20141b587f908c604ec169822b05aa0ac426e80b1014e029409781730f0a05e435f8c69169505e601088050c5625e41bd8cf10c7603643fe848d012206720bac6e70d7e18a418540b186d618ac11186e712f2077431d404180820b7c17287fe80830ac43158075006e2cd416a82d3022e090411f85f50ffe11e42f88129025a04942ee8891111a1dc42cb854d02ea2ac40b583cf01b2040c0208d6b031d01d603a80b110ba1fd4476891b128a22c416f82e5112e05e440d41ed9a722f120bcc0ed0b7a1504158805f0cc607b436e87330ba217541d18c4902f107b66d788ee80bf06ec5f7805f0dd21a643608b71028905e601b84dd056215042de80ed02f207b40fd81fd03ee198c33f86f11a4e1f7c62f83ef0dae1b743c187330a060aea0bcc2cb12b605e2058c075006e137405887bb108e213442c85f510820ebc131c5bd0c5609a415986630cce1d041c1868704c628a4252879b15ae1ea421b84d316fd098e34382b30cfe1b1c1568cb30e161e6c3d385030b02263413182bd11dd0e0e076849507662ce2134c0ed0b7a18ac1da8383094a167456b8d510c7a10dc3d683d704d22dfa1dac28d01da0ed40dd830b0dce1ba44bc837b1aa21a6463f800311a6009424a8661086e34bc0a243b5851a16f431586630cce1c5c1d989b10b1a31fc61787a30a7e1ccc1f085d2876703b424a863b0f4e1e844c6871b11de28b41d8c0330fbd0ebe3fd82e510850e964c68bef11de2ee439141d386161b6437381fb052902c603a85f503a60b9405887ed122623944498817059f0ac416740b180ea17d40e982e501610e762a082b104a60e6e02f8065154505e635f877714de094c2ea805f154502c631582b10a820b240bc80b085932e344d28ba6844f013c024804d044e09420bcc2b10a5215042de8c2f0be20ac444887e911c20b22058c2b10a8216f4617859d0b1a18ac3ff87b3100a202c1bf86e70dd625e4399863b0baa12544d8870d016a02c40bc8974872b12c425e806280eb01d44588075108601d42fa81d3915a0ac42a085bd0f8e228444d887d185e0b2445087c711360dac41185bd0a820ac43158037100211e40e6837f0dca1b9c37587a912f21ccc5bf81d30c750dfe1588c2f0b3a16341b5803709ba0c2c11180b5015a17543c087770eea1b14386825302f307ec69380e306f501d603a81790bea17c41bf438b8d3a051a1bfc84110b216f442e884d108e1eec6ac87cf10ae356c6178a29040a07d415987a7131a317a0bcc07502f21fb448988e5128a17d44498bf911750dee4bc8c7f052905e603a813b06f617d444b80ed0be205e44a0437b8be20dea164c28d03f607b4164437b8a8216f43f5862b06e20ac4677883710ea0bfc5874371933225ec4c440758be201d2111c2b1163e0c2a0ccc4bd034901d62fa807510821eec426885d10b2215c6ad87cf0a5207d451482b30f361d745a9807780ee08ba03ac5f500ea225c4a28941056216f4169822b19b61af4634417983fa0b2c0bc86d680eb35642fa8075112624f46bf82890446165c31f812194c60ff416540759ab217d401b82b10b7a04ec0cc8cef08f222443f488e1121e30bc16a82d30b3e045c0968125045621d4496812111f60dac41b8d710ed2073403a8af886d718ac04087a71311066640d881703322052124c62b049105663158cf1131221840ac882286c30fac219824885730f9c15c433993f616943d08755152d0a6e1568ac6808717c423c856f00fe2b0c02183b11816096c020829b04f10c9623c812d0bbd0c5629f894285d703e46ec42c1953e17d44a142a981b20414675881c84f311dc2ee816502d604a41c54185830a1002124c4a91832262210ec3210b2e30ac28a40b988ee01fc2b680b881d714ec0754159842a056210dc2b1086607e2108c311062a147a106c1e905d507e61a185bd0a7e30fc2ea85d10a3e0e8c1ee8503136107be01485430686193c3098c470f11074e2ea84c9091a13ca0e5c121120103463e48239046a1774068877a831f2084694888482eb08ac03a806d110a029412088930a8e16f4090c43306862bc461e852481d707e42cd8b5a81bb2cd43ab807903a205aa064c2fd06e102ee1f380a48143200c17c87fc813f027c10a820d04361d3a04fc83f044208443b1405b80ae2cd4166810502120b5416982f105de04a40f2839702fd00de02d800b07ea005444780010bea24e458c86170f1625e401b89f880b7002c1fa8015111e016c42a8873013e24e40008b190c2e))) (q (q (ReplayFast.packedGroup 6 0x4b4115893304a210d45e08af1015a193c1ac8b22800f001c08288410bfe18ac020885b089a296c42b4105800e18ac02182b1026e041457685570f2a1e2c164896b0ce225a44bc862b17ce33c4226837102720fd448a8b1b18fe2fbc0d8848d092a2f845c08bff17be036417f85ff025d04de0e58aed0f2a1e2c4b589790c562f9c2268bef159e2ba463f81368397010401b84dd127e02c648b816e800f0104003885b108217fc31588570f9e15244b140078c56010c01b82b10162041457685570f2a1e2c164896b0d8a25e428484dd000d03ae075812e800f18ac5f38cf113120ac41858b1b18fe12540c7825104a62e2411886b70d6a1c2c0038208831f01246fe410580820342058c62b0162155c576878b12f2262404eccf10c56258c58d8597115612344488815106e21d416e88c3020a0272058c041006e137444a893f1ada153440c89170fe20ac43158a29156222bc3d382dd12d60c2c05a82d30166198c11584a90cee02c2021c043031e072c4e285bd0c5601042a082b1044e0b240688aed0f121e543c587910eba25ac4bc873304222f9c2e8858d17de322c58d418f8086063c0e5c5ff112d063e0c78042838b17fc43e418f938a16f43158041006e13742a082b1044e0b24068810d8c2a1e543c5879112d625e439989890baa02cc18540eb897a28ca068c5ff1129010e02180d10a323564020803709ba21743fa88ed1236251c4a082b1089a18542de87890f2a1e2c3c8875d0f521b144b48bf70e662d4c2ea85d1045a0e8c0758633178e0e72075c3a3089a2dfc1ce850d178e0fb424183fe81a314646ac862b008204ec49f8857089a157457489150b1a167424a81bb17b9010e02188b10a32356409d88aa808714646ac80410ae200dc021885d128e250440d8897056218542de82dd01d61e243c587910eba25a44ec873316a6175411588c9079e03240688a6912650346556834107d610d4557890108ee0dd418d89eb041a100a021c5191ab2010c09d88911bbe2052021c62b0a32356402083f50086180c1f5862b008216f406887eb027624fc43a843511860b7459a810d183a2ba441b848d0d6104ee2de8ced056201da086c10501b218ac1548ab3056212a4294883681a3206440a8b3d159d010e4298931125a165c52b40418be217bc2fa8041006e137406889410fd2238448788910086098c08640438bea22440208043021b24f466b88aa808720540208037027622ac2de851905d211e41fa8b35064a342c49683510bba010c47d853f08661fac1e88875106e35c42408079021a05ac081876881a301040c781c5031e03442fa80410c56165c51482410f361e9c17187a912d626345c682d3047608fa0c7c18f116203442fa81cb112d07763fb8481056e28bc231864d186a2cc469c83e50fb1072e02082e3123623b43fa82d304562d4c3b3896b131a0772068c041039603440e2c94519ae22c2068c1cb008200dc315859704d228a43cd87a9171a09ec4568565100211e417488990b2e28a43d087550e361e9c4c6862b0f8e226c144882301a201cc03f889f0a9608740e28203114e21840f18ae10ef503460e6816b01b2040c16580d116990a262cb84a906760acc0da8c30838b0fac2cb81c484f718ac2cb8a290f361ea45c687a10eaa1c6c020803705c62cd466b82e30b2e0fd440b87ed11ca0c94497835107d6010c47e81c58642152c10e8433184a0ffc28781c5040a129460042698bea072c44985f50082335c43e41cb808200dc1fa85190b7a14d40c787f710360ba4458832505aa0b4c1a88933022e08ac02181ca8483165c3158a290f361e9c3d4896b131a2e3443e87c71136077211fc7ed11ca224c0eec72311de08140fa819d8fbe317c5e98cb8831f010412280778a6a16f42cb862b1452319c2948b8b0f360acc1df875d16a601340ec807682eb1ae411740418bde010203ac7210e3626343d088ef0e4628a44fd8ccf057a0afc102879e80db18ac210863b0bd21e843aa851280bf06cc073838b131101060ba806d0082217403a85f100bd043e5c48b7c80bf22c448d88ed0fea14644a081fd0a9a03b415887230212017c36b86dd0eb6198c33f866d0d7216646348bcf0c660fb411887df0fa903fe41e80ff021d01b6020885d00ea206c0ba803708f20ac43fb891b11da1fd445882e505a617c416a822b048208fc4a08129024a31a42ee8787014a1afc360806d12b61ba40b58151020620f20bac04111ad04264b583a4813b0bfc59b4041808204242fa88410be21f3c42b8a290f4e25ac4c688ef0e460af415f8205013a220a084c62b056204240208075006e05d428c84dd02de17c40ce87e9059d05d6020817500e905e623181a082eb00dc26e851913e205be2cb82b10c5618e43d3896b06162fbc3d087550e361b142a68bbd1562050c128804d1705050e0248143027e0e7c1cd40418c56010442682b102130b242a685f1121d010603a803700821fec23c88470f7618ac42182e5166a0b541698129024a090411f8763014a177401080a700da198c0b581090206210440e87df15d504be6b881a5033e02440bb8770808f05dc1ca819e80830ac43158075006e0104024804d008e1ecc3e3847905ca0b5416985f102520494120823f0fd21b8c05285dd0a9a01b4128816b0d7e040c4bc89890f6d02c62cb86370f4e) (ReplayFast.packedGroup 6 0xdc26e81090c2e1e2411487a9171a04841c4870b01f61a5437c87390aaa171406683470ca22bc42694121900a32b447240fb8c5603fc5148597020a042430b87890f522e34114809f0f221ccc3ca896b1636125463f8be7071232cc4d88695061602d406685d50b6e193c52480fb015f205c0578814820b2c6c24a8c7f0c562f9c01b84dd0b7a14f430a878904521d743d48211171a2dfc385873909a6104421a8c151966041207fc7a11342185430b853d0a92042204ec0430c56001c0208653006e13743f988e90fe2245c46388af013a20641318943047603fc43c8121145226242c48d6d1076267c10c82ff16620a743268296824303b448b87f111d21e9c3d0896b131a1c6c4778723021a08140198a47139e0f22086c2bd033903fe1568cf1051a1e9c10081f112d626345f68c5e813b231c02088af0fe223a43f98245006e0b845418a9f12620d444a18077127e027443c81e7021a03fc090853f11fe11dc13540ff8c56262458d883b091a073417f8b311a7203fc46d41218b7a18ac3cd87a70f421d743d4898d0e3602845bf410d81b203cc41d80eb85fe019a050c3eb058e0b2c2f482bd057e147c2908413045e2e74201409d8b7a18ac1568cf10b3e1fac3cd87a70f4614fc3d4896b0e6623fc5bf830b0ba611dc26481b1079e13e2033cd710fe634e4177882904ce09b43be8463021a236a021c043000e02742268c1d0c2e1e2c4bc8cf100ce226443f882510c60b6c1828215059a29e45dd4067800e010c04e844d0c2e1e2c4bc8cf10f1208a460e80670a7a15242aa80a110fa224c44888850476344453282d90682223408b8af0814302842ff894881430b6c0758a9f10ed019e0038043013a028444087c30c56113430b878b12f22f9c3c487a9171a2ba463f8067092a1bbc0dd89b0821b02440cc40a18c56113430b878b12f22f9c67887890f522e3460e8a5b15d21254050819b01d70be410a82db059a17fc53c8ce88143185c3c5897918fe1efc4328bdf196606ec377409d848a010444a88af05b62a7c4a18077048d013e41d82fb10f209f416b4043800e010432980430242028408686150f1625e409b86150f1625e458d84951452165c3c4875d013a0424027804d16390286315803709ba185c3c487950f1608a43d4896b12f22e34678813715d228a4246809f025e15542e285cd0ca20c2c26481b1163e13d405380a1100611dc45b40a180b6078405087fe813f1ecc5418c1480b7091409e82e100ae208442f81cd1a72079c59882eb01d5015e02d8057013d04f63ff87f90ffa0b6c10a832a825f185c3158a5b15d2125404ec78b12f231fc3158be70f121ea45c6812f013904de400887d05ce0562097c2b319662f742ff8880813b1e2c4bc862b0f121ea45c6879512d600dc26e830b013a2c7c05381e1137d048600380430c5630744c487a113421854086c53d0a9204240e288aa821310d402a80fb85c22a0c169823b125d01562248817167a2c044044043848a010447487f1122e225440c88c7115e0b6c542893107d6010c17c82fb10f220ec1568cf10b3e12a43d38c310da6373402a842f08660b0447f851900ee01fc1a880fb03fd0156254862b04922acc01880e1030e197c4af81db0501010e16d805b00ae30ea003c0070086217402089470aae18543ca88c9006e1fd448d88ed01021b144b58109107a246c3fa84dd103637fc0e6887b1ae22cc417f8d79026d010e00380410ca6010402187bb108e213442d805501da11340dc405580862114421804110b6213442387bb006e1fec02a82ad107e019c29e85490aaa216442b884b021a20740e682ff166234e44c783e3170d019e315861512c61e2c3438979092a2c6a02ac0430ff6210c422804110b621343dd862b006e1374082885900ce14cc2a4855510ae212c23b81210362043458f80a7025e10d4429834b16a2299409582a300aa0292097c62b0c2e2ba43c4878b091a1ea44bc84f5145213242e28650821b00dc23b804110b618ac60e8989086a04343cd4121806e11dc020885b06161bbc3728435021b1ea4429812d15bd019e020885b0c5618544b187950f16167c4b58979107e0c2c4c48b1b0362207424682ff1ae22cc469c8b87012a019c0d241058c5600dc26e85bd0a7a0432054c0b30ba9010e31580410562010c07680a915da155c6b9844d142a1e543c582c90b1a167456b8bef0ce225a424a8be0815323a43f88917059d010e158862b006e13740218aed0aae35cc3ca878b0f220b242c6859d0b3e25ac36289790e660c2c4c48b1b031e1254128804d01662c7c2ea80a70b7a043c35b870b0fa2209c43284811165010e158862b008200dc26e88e90fe2245c463836b1076010c58f80a9014e0cf443c81f713dd03fe04a864b0349010e158862b06161b9c4bc8c7f16362f9c0e9849501ea038c3868d270241001e0218007020a217444b88c90082251c22685570c2a1e44399878b13b225a43ca86c512d61e2411482b1128a246c3fa803709ba26645f7830b0cc606c435c80ff10f604bc4a0810f00ca050c09e8901164617542af8af1179504be2cd812e81ff20f417d8d71165e03fc09bc1ed097a29fa097cbbd0bae08c40a18250820b001c42e88970086206c02089470aae18543c887330f2a1b144b5878904520ac43fa88b105ba0b54169830b022e)) (q (ReplayFast.packedGroup 6 0xaf44e88405080608bc24b805509a60472042c557010206b2033c003000e019c19f8a2705c22a0c54f85fb111a224c4de879512d632ec4de87910e661e243ae853d086a221c3e18881006e137404983090109024e33e87130b7a07e42e885d507460f82042c7c3110e19fc33d86630d2226f43c589690f2a1aac4b58435166a00dc18582ad10be0c0451782f102da00b406c8c6d04f207bc442402d886a0fac4e88b9f031600b40434067800e0cfc00180070bf621046b385570c2a1e544b580cf144e17ec44387c30cc61ae434886770bf621042ab86150f221ccc3c589690f2a1b144b5878904521f0c440803709ba0c2c0d8806710be0c040428435012610d41f588870f8622045208b9f092e17dc4d88b7911210216178816d1082155c30a878b12d21e5436286ab0f121ea44d088870f86220426e888d08ca04b406282d90a3208ac0878baf00b201a40b1844901b2010a033c6910cee155c30a87910e661e2c4b487950d8a1e2411488870f8622040338435010a024e07880e1031231b432f872715e22e241ab8068810b10d41f58a41173e125c63e89b10b1e1742033c6770aae18543c589690f2a1b1435587890f52268444387c31102223409682d9045609441268baf03d601a432f844901c20fbc0c2804280a7014c09980a480871a0c39e80b9172e19440338c7d094e010c203406787da125c2424003800e010401b8819118e22bc2fd88950006216c1708a9f1286021441d830300ce21e44cd87d680cf019c0f3864a810b010442d88c7115e0b8454f89430b7a2a0c1a88931000e17ec44a87f111d21fcc01b818301e6021437286e70eba1ea44ad896905960b1c0f485e516fe0284299831511fe11dc03f809304b60df412f82370571021602088c7115e17ec44a82e1153e250c5418931006e031c65d8084819f06d418540c783060b8454f894315060d4449887f3085e10cc47f807f012621e4156899b061607fc0d8812502d1024e03f82e1060228bc17885dd04f232dc069817f014a29742448b42810b01043f889170cc603cc1f588e9010a179462484a715b102163f8891707d623a40428721131a0cec3eb408581e6245c3f888e9173e100420184971362140c01c86d70f061f7c19387d680732aac1d882c6800b26343558aab058e062c01587de8007010440c88c70bf6225448b87f111d21fcc01b84dd000620ec25f8995039a0c0c0bb817302f60bbc1308005014a029c33182230dce256c63880d901ea2b740428878800b09bc138864b0efa024c46d4003808217ec44a80f3099a01043f8891700721a440018005023d010e1d581908007010445785fb112a1fc448b88e902a21b7433682b106161b5c01c800301021c8401b84dd018e0016020800308661fc448b82b10bf6225418581b511d2054436e866d00721ae433b8081000a15343eb40058082245c3f8867d0e260ac4021810f00d200141188bae80871e543c082b1008214642de8c7700860e8c2ea40c78e5e03cc40c87f111d224c422b812d0ab20b641158251049a2ebc1ae8d270fbe0fbc54480ce800701042fd889501e6133402087f1122e20642fd889511d202043c0872101e60ac40a8803906161b5c34881b5017203ec08d80c70012000c15f815d173e1e0c24b89b118fa13fc2bd8b8f0ab2174205cc5e3017103ee02087f1122e0ac445785fb112a0c2c0da88e902a21b74336808101e603ec498812d05b208ac63487d681f7010448b87f10cfa1c4c3c0872d0e420ac41f58af108322e7c201864f00862c8c2ac83550ba9010e3c087670562010448b87f111d200dc26e85410436301a003c04300ae001c0208947123623b43fa80c981da113430b878b12d21e544c6896b12ba1c8c2f5810d0066100a012c0ed089a185c3ca8671131a25ac0d98acb12ba1c8c012810c800f010c003889681732e7c6244007800e010c02b8041128e113430b87910e661e2c4b487890f521d74114891b0fea091401b84dd119222c41038a9f128a16f429e80c90172194426880fb107a03fc43d829b179103fe17d81dc81f70fac22686170f1625a43ca86710f121d740d980e713a229d40a68b9f023210540138a9b0a3d032654f89450b7a1d743fb891b11da1fd449987191a160b4c052822b014e148408e86830cfe141439e8c8d172d02ee03f8a6506960df411c812b0175015e0038043103601044a3891b11da1fd4122803707ea23244588a8305c224cc54f8435137a25143c487910a7a08a43ae87a90e66015c44b80a9815202e62de85e10c9214845e18a58815326f43c887330f1625a43ca898d0f121ea43ae853d0b7a10d41f5803709ba194405080f501c603cc04e82b30cc61f7c32f85050bd90276054897680af0b8454f89450b7a2a0c1a88933123623b43fa824500ae0ab414d81f90baa250448083cf06f202e202bc0c900ad010e021862b07ea027407d813901da11344ae8ad70c2e17ac25287890f2a1e2c3d4898d0ce225a44bc8b8d0e462dbc1ad840318fe00cc14a40fb813a010c315800701f62264450889b0f8e1f2407f898919e22f9c63f8b1b1046218424a82ff1362029c58240ff800e010c04e80fb100218ac3cd87a10f52268430a89bd0c2e14cc2aa8949129e229c217889f1582299456f8333046a049c3bd40fb81fe041458d84951452165c63f862b17ce) (ReplayFast.packedGroup 6 0x5e44a80410c16005a002c02501e6001401a860b112a005e43e8cd71125001600181b301ce02c407980370082137444a87f111d2245c18582b3055a198c33388790e820c04178816d000a1ec42fb893f06761b7c538866f002e063421b84a7092e312463e8d98802f0acc331800301ce06cc00287b10e42199c3a0867f0cf619dc156803709ba02e40a68147004e2e5c0258651011e005c24b806a804f039c1f589cf173e00e401380870509009600180f301ce06cc07a8605089a185c3ca878b0ce225a45d48b9b122a2104426802481eb02c400180f50bde03fa07ac0b10dce256c2f780fb000603cc07381b30272225417687f111d2245c42d88af01ea31c4517866305e20b540538053035503fe4cc885a81f7000c07980e7036602c418085ef01eb2254686885a81e717ec05840a3889a29d40a48ccd1a7a06ec05140f185b633ca021c6050006113430b878b12d2039c5cd87950ce206cc5d486ab0f121ea401b84dd13420acc02140e385b60b52070c44b00ca2f4408786b917a503762cd827e8163001c01a860b0c0a02c444a887d1126037466b884081bb001c01a80b10c0a2254277800700060ac401a80b1110e225c305836902dd02c60038605016217d445740b1800e181430585f5128602c442d80d184760b6c16940b18bea001c302803501a2000c15880070c0a251c305893f06d202c206ac5ef1129000e06e80030c0a00d406a889501c222ba06ac0dd000600d42fa887d01aa2fca06ec0030c0a0372070c5f51bbe2dda06ec03513fe206202ac59b00a9003e1c7800e813717ec06e400f8136003a01cc30f00710376183831c81a70b8406e40cd806a1c42059c3bf01650316305811c815300d4554404785fe011a00bc2bf02a50036006851a8023005c00840a18c0e280a04fc3010505027608089ac8127183c4f6406385fe018a046c3050425021601a8cc080cf00d4576405b89ba056a02ac5fb1445012617e81948007001c01b84dd000601540248801113222843e38823097e0734181805b108602843ca879112d61ccc042886100ce17dc4a4408590522d146dd877a80cf0ab418580b30bae166c48e405b8aae18543ca896b0d8a208c18188290f8e228440084dd0bf621f46ff8861168a06bc081877a8093000c003804900b6200c17080670a7a1882033c5fb10fe019c3c487a90eba08a440182e10f9622cc45c8245153e2a1446280a9117d016e02480550006001c01b805b0a7a152404282e115062a7c1a88b03107211dc03f83031052069a042c5f71029016e30a87890452016c3d98a83013d016e30a87910e661e544b587890eba016c122803709ba024c1708a83166a2a7c04e80c5054a0ab404280cd1052023443580d2811b07340f385f7090201e456e808d0186040c60d83e70eda1da4557874a81a70ab430a87890f521d741148ce719c6219405440cd8c2a1e243d4875d0452209c4168839106602a621a80a8818b137404982e1166a2e9c1858b1f015f029c3ab409d86020c0c416881f107220cc15685bd086a0272049c7f9060620a469c8a3101261ff45178b4516621e14488800d042e16cc05282b714ed024e40582ad061602cc2ea85d70b6e16f42cd80ae80b700dc51382e1150617ec54f88211126031418185bd0a7a1e4402d87330536288a024c0550006001c31a803709ba01243e58067108a1e543c885fb12d62634362873310fe155c06380cc810b12fc25d84af103e2cbc46f4049800600dc003805501c218543ca86c500921e44399898d12d6010426e80850126031c06940e18aae2f6a069c63509ba033440e84bf132a0c0c0bb80d3055a20fc5a28763001a040c35840d3903a26540bb8303109a0c2c58f80b3014e175c2fb88570b3620fc2408b4512ad03361588ba7061637fc059818f0baa175c5c48ad504a2094c2de85bb046207ec35b865b0de20e042d440c781c602ee15f82c681270b0c40587f90ff60bb44ca83030aae2cd4169817305de185414f8795014a25ac0538222810b01540018007006e137451380930f2a1e444b587330bf6359c420830b0aae221c41087c5163e02cc05385d70902217c2cd8a2280ab000c0038055100202142fd887d01421e544b5898d19761f1c44d88a106762472050c7c9006e18544de86170a6615544a4894f114e10bc05d889e810b22843e3889b1086021411e40678c2a26f429e88bf181e231202ac00300ce015405082e115062a7c06287890f2a08a44b5809f1976031a04fc09f086a1f82063c05505c22a7c06287890f5203cc3ca898d058e17945c682bd0f1625a43ae82450cc61ae411780c70a7a0484497803913a1031e07982c70bd2031c01c89d1140a24ba063c3110a460482062c615137a14f449740a181e6001c04987890f2a1ea44b5898d0d8a0b1c2f28b8d009232ec0504049809201343dd82b10aae0942050c0f3131a0b2c050884706762f62050c08103fa0e041c283870bee2f72049c615137a155c29e855510a62164690884a80ab1ecc402880b010a1fec04982b3036a0c2c37786e91342185429e854900a9024e3d98805101602143fd80f3006e13743318691012614f42a48555102e01545918815101208ec30b80cd12ba29943c485eb17aa2042049c7b310161a0c39e86b90ff6201407986150f121e543c5898d12d20b1c01c833b0bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x21a02fc00511e9013e2f78006802b124400a403b875a12b200ac5a70b2a0e22003c0150bfa001a00ac02d010d001e01688af118e00ec02c802d11fe001c49c8451037e24fc4a389170fe223a409c805f009e225401a801500ea21e4030883b1ae20bfc070809509822b1461181a3034a1df40b981d5017a085c67a4061935203242648117085a00ac1a7404f85b6013a02fc03b00b200b447f8007127211444a3893f122e1fc4474813912622ddc23f899301aa00dc41d8895124e01d443c805580aa038201dc02d115e00b44a3893f000e24e442d88ff0076104402c885b122e1fc447480650aa611440df805f0dce1ba44bc86990d82168c1578bd080bf019422881bf185a198c2d186910f4e19c46688d33029500ee0168059128e24fc003893911fe11440df8931099e00ea02acd710982025419a809a800f231c01688af005a24fc02a805f01a6225401a894711fe245c3f888e900b201d443c80d1128600ac570811702621df4030883b01c2001c493845906690186010805911d21fc448b82450366039404181f5011e1a5c0a2806118be25942cb862281a300b44a3893f01a6225406888fe80bf00b40698895128e017c47f40e185fe2cc469c88da80bf016447487f1122e0914498805f124e10fc3f9813900ea21e406889430056045c0d580e110760bfc25c8b311a720bcc46d8267012a05e2070c1b301ca051c34b895b011e0b2a068c0350a7204ea04dc77d020233f203ac9fb04061e9c04d896b131a0c2c3e68bd280bf10fc19083eb14fa309403a404f81a2250c07181170e8e18ac02c844b0672017c02740d581a2250c16d87470c560c8419c8361009d0156016885b127e251c02a80d3805a00143a34055912a28ec02a402d8be200b2064c0e50716315a05cc5030a3d02c63e68d2701b631c2057c22b19b9028e08881a4813727ec15587a71a56198a047c1f5040a080c4ad8979058e28a46678c87057e1e7a041c5970a9601065148b6b123100b62f9802c8077154c2cb82b107b21dfa016c03b006a0104494892301062144016892519ae2292041c035008201ac491406d800a249202cc0890bfa02242fc8059004a01b449f8a3b10b620644a3802d128632b4457406d811217e402c88af00da020c04780591032009444a803500020224237833705c22a0c54f8350811f01644a3893f00b220641708245153e00b44a1408380da009402c8895128e022401a88190002137448b87f110b6023c41d8107118e2b4404e832f066224fc3be825d0105023e012805910b6251c31588950112245c3f888e901021e9c514863b190e0eb44178ccf190a259437489b1055e033a036c08f00b220640128895006a0004044846f115e01b441d810701a501b604485fd00b223fc0478819115e2a0c49882e1153e250c1a18025112a251c3f989170fe223a449f853900da1264255809b199e02bc4d8409b8a7213f401a879b0f4e1e843ae898d0eaa147c5558363050d01b658d806d08421e6c18f8323057a0afc31f87df0cb61644386868f083d023e02c8089105e016442d894700b20094035889481130164043c005124d020e6b8887880b317cc02c40778216109202cc059006a01044528035008234b401a80410bde24a40418cd700ed020e01a80410bde24a44928083048a00b2041c035008217bc494807790a201ae0fe805480b30094002888a80ab18ac2a683f90b2e17a45648a2880970bfc5988d391221012603d8043898212cc031403b800a336201cc5f9103500b63058076804b00143a382c319b1005e4bf8005800a03cc43f8025118d001600b8025000900ae11d82d8804b000c302844d0c2e1e5433880ed16de04e41fa878b12d20d6c4c687890f5223bc01280c8800b001405880f310420c0c414802b005a217c6b8809b042e1dc2016c02b048a005c07980b10c0a0014410830310fa17dc448854905e21f0c44388810006113430b87910e661e2c4ec89690f2a19c409c82ad00aa0a6c2eb85b70b7a224c11d82d9022e06ac051852f110a23ac1ee81f31b5900ae00b80f30162181401b8005104212fc181887d0bee22442a482f105de20a451887c3110e1f14001844d0c2e1e5436286710f121d74308813905da359c42082d304562a9c14f81e504a23374231871f0ee20b540708059011206ac44281a508c20d2c1f38376804f05cc0d04017816203cc00b803501a9005e00280b101e6000c09c80370082225441d80ed060628c441482ef0bee098449f80170056009c43c82030b361b3c1654027860634e441487f3090235c40758b2f056e009a015c3031a7220a415282ad10f235c40758b2f004f1df44f3803a802f24fc457891711d21fcc3f8889510b60bb41588a3b0a9a0b4c1158aa7053e2c244f980a5057a0afc01080a712e5001600180e7000a113430286170f1625a45cd81b30f2a19c45d487890f52005c0648bd7004b17945c6401781e6221c0018005089a06cc30286170f2a19c45d4878b12d21aac07380b10dde0acc156867f009219ec178816d005a010a002c0f3004a005c00180e7000a1b9c4ad82c7057a17a42f280c70e461a944b580350082245c47487f1036602c4013887906020bbc178826102da062c0c6802b094e125c33285f7071224fc2dd858b0da9009e06380e703660a4c35086630106062c0c9849702e1) (ReplayFast.packedGroup 6 0x25943d08ccf007504863178035000a1e3c09c81350c761e6c3d087a91342185c30a842f08aa201c29985fd0e96034c090413580f600d4002878f02721cd4371830d062e12340a38499085e11543f7876b081e17f43a580d90ed201d43a7807d12b61e2c30a81350aa21d8a03ec07b071a0e5c1cc8bb311c61d8c240864d039e0adc1f3807c807701ec246878f02721cd41868317085e114c20781151452060c01d4135806a00143c781390c2e185407087ef100e14dc3a5812b0269022666780bb198e28d431d8641058a022431781f51a69051e002878f0bf200143c787870c5617f45678768826b0c6422c8135085105163c2844d0bf21e3a015c6050041002e015800a81e303c40054143953e002a09ecd11001504ee107800a826f267c005413389f6002a097c73f001504ae23a800a824f2b84005412187d2002a08fcb51001504761a5800a823708ec00541058ace002a081c531001503fe295800a81f714641a840ed8a320d3a06fc5190ae903362a485d4811303a461b407b9b661f22036c0050f1d011e29e855c8017231401080fb128a011c43b8ce30016040c0448183020a224c09c87ed00da03b44a5406d8b3e00d430a87950f2225ac39980b30615011e0058937020602240e682ff00f635c4023876d0122069425c806c811303ec4a28839020a224c48988e50fda022442c802d1286019c3ca878b131a25e40a78c8718fe1f6c3864089915a20e40818a83125e02240168942811303ec4a281051126244c47287ed019a249407f87950f1626344bc85fd127a037c04440cd895210d406640ff820a03fa086c7950f1626344ec80da81ff224c01a80fe82070414449802d1286205c01a891311ca1fb407d894501da24f44a580dd01aa165c3ca878b040a07d44b1898d13b225e42f0862f0c5a02ec2878641074e259a07dc5f900d9036e4c082030b362d22030c409081a05aa005c061001620e407d80208017036c4a2800b098601b206dc00b091a00842298ae88017002c010406181b6205a005c105112600d4081893d1296018441c800b08a6113c222881711fa24942fc8cd5128a0c6c2cb8cbd010b1e2c4ec850f0bc2258a005c00b124a04340828893006a040c4a586130f1625e462c893c80c304144498061010a249207dc45301f50186081893d021a041444980350b2e128c03086408207002c35740f988e20cda01bc035006d002e26e8105112600d4005407b81f2040c03d411988a600d40df8afc81b7137408280db112503ee08280fb1125043e16382bd059600d40df814d049e1bba07fc0ff0c2904362fc89448213180402a41058c0201b2051c0910145029e30a87910e661e2c4bc859f18fe258c32085d70c5e138405340158c76005431c40ff8bfa252a07dc91311ca1fb4079c1b301ca00d45218bd70dde1e5415e898d0ce20b2c127814c81db001435740eb8b2e099206dc035000102ee06d80ba819f01fc22f82e1025a33244f1827302cd023e63f8c870fb626c465980ce810f1524043404b8c1a2dd200bc0eb0bf2008407580170bfa03b200bc81b002e1ffc315802101d6181440588050f6618544b187950f1626344bc8b1b075a012c3fc8081190e03cc4bc8c85199e08140fa8cb1011d012e075881b10061e2c4bc842f0f6a17f440a89fb0ffa0bfc0258d7110520cd41c640f593422cca032c60501d618ac30b806501e717f440a4039807203aa076c549102903ae002880e81c717dc2fc8054816702cc2eb40b98b7202e206fc0ef01be00d42a485970c2a258c3c5824312f207d432f87c080cb01943c540e188aa2ca206ac59701a9037601a8cbc81ab00d42a4824312c50126080804881a714dc3b440d183a20002049c43d0c0e0bdc049405980b208043e640c986220c4c20d404985fe0122061c4b31a4900fe17f8091008a00fc13682908113022416340ab8b2e248a02cc7df00b1029e1d084ac80b30b1c06d80588137081465140898bca1a7a043c2030ea602a2041cb8d0c56246a03ec07d0185018e67e809500c501ee6b8876c80b306dc32f405580b21374010860500aa00144078923117a17ec445807b121a20c418182ef04c2020c437820310de152430a87950da6339406e4083946228bc5a289b71aa62b7203dc00500aa17ec445892311aa1f7448180210c0a152430a879512d6263465d833a80c332fc3d04059804218140008037101d0156010860500aa00843028003125218ac02bc54906dd015602b8922804b310c3c44021800e17e40444007811217f4016893f000e00b402c88e90fe2245c4a38025112a01d443c808900c224e404188c700aa20ea003c02d00b223a43f88917128e009444a807510f202240308939037e18ac0038139085e116c49884cf132626ac41d88c7091a35c417f8087158a01ec19680950efa068c0d2802102e6075405380710b46198c02287a70fbe07a463c407b805a018449c8947132620ec2678059037e18ac09c89ab091a01ec463406180c217f40444061805a016447487f1122e24fc4a38025112a01d443c8007011211b44638055005a016447487f1122e018441d4087805a03844634083837e020a016c5ef0059020e07284a318ae35443d386e7131a1aac185833b0156274a032c9790d3d0186315869f0f4e26344b581b306920c2a027c00510dd001e00385f9009e)) (q (ReplayFast.packedGroup 6 0x1e443ae898d13b21ccc0578cdd0b7a00c40f481f504b20a944e680cd016a05d40784031858a32941fd82bd057e00c41d4402f809600d4010883f001a10f42a786190f162764432802f0bd20af415f8d1500be0134049402f809600d4010883f001a10f42a786190f2a26343c4822910ca0b1c162802f03ea017c0498343007a013202fc0d3107d017643287bf0111012e42f80050c0221ba024c87b00d6217a022c47106622ad403b4041801a0624025400d9506003449685fd014900360108549008a012441981390a1201540c5888d117e003443880410bf224ca006c107001a027417f8d7102521dbc0758091066a085c596829101860e42022c049106604e42848055020e00840c5888d05c210bc45f800d013a05540ab808710e20bfc6b8876f0122085c05180610089012609c804902122232024c021014a012449680cf069a04f429e80c9085e04546ca85f712650126052802111b21f84024842f022a290c3ca896b131a025c0bf404980421524064400d85c200344f1818c801b0b84353800d022a059c0b2807902650036170800d02ce01e402f80a8801b00340248832801b0b84353809d001a278c3b7404985c200842178d951266278c0c6804902460584039806c80930b8401580d100920172064c8bf014a0b84064812501fa048c0b380bd00bd032601a80a505c2032409480d70ede0634039816b01a2342c03e40d7806a185445f8795131a23643f081e710e2035c67389cc81af075c0d880d701b20b1c16582bf0402061a06bc2e102d6035c03c807c81af0b8468540c985c202a64f1876f031a0a62052c005123d01d63038343087a01d43c4879504522634064841b0bd60fcc16380ef0452181c052841b009a17ac0ec80a880bf05f406b404b8c0e012c02f80fd024a035c17088b7024603440bec17d00b9062e09c81098bfe0422076c2b51411012e29e860705c2001447a80ed11ee063c3a580730216294c3c4804b01a20b4c1158237031604ca025c16102d6045c2178115099e012a0bdca530f221ccc3c487a90b7a181c0bd418f800a23d407688f70b7a232c3e9853d0c0e294c3c487910f521ccc45b81e710d205ee15685d5139a17441d180b50b1e05ec10f418d81fa042c3b7418b899e03120c4c43d0686150c30380a51bb5054e494810b0f0d0006000813382a601f2067c07f019e03e407d8132830f197c0b8408d9ae202320c0c07f08e205aa020c5a504060102018c03300620b2a0a6c0350a92026c0c080f102930acc4e6413b8bee24a2099c133024a04ea012c54300ea0d0c012401f8c2a1e544b5801e825b04b403e405b8946016c5734113936a17fc49180210a9200840558d72811b354c0a4407b9ae20bfc0898d390292018c3c78221011a02440b9814d00f60a5c14883b704ce0a3c05e807c80f728bc03d414d96621ee20a4cd71033e06940bb8d86810705340a48082830b0cbc0a38cd4814f0ca437a8136803f0c2c2cf878b12f2283c04780a6800f001c00f4089800e022200ac007002903ce00380f2814f001c053410f800e043a047c007011d060e00389b08303001c5e9417f800e0cea0bdc00718910206003808082f3001c6cb4171800e37320b7c007163d05b60038cf882d3001c62f4163800e12b20afc0070cfd0266003809882bb001c33e4137800e1c32078c0070cc502e608d81368107006c00e801300d900de003873b0e721bec38583450171001e01b815d000e181407880830f1a294a0aec5fd121e15242f98916800f001c078c00501e100a63058028809b013455e40878b36021a03ac60f00e9024e29c809281eb03d4486415b89ba0752000c1d1000105660e3800082a70724000415189aa00020a6c4af0001052e23b8000829312ec00041478972000209ac1cd000104b60e78000824312fc000411588de000207ac4b7000103c62fc8902806f0014481401f8c2e2ba43c58491094225e40de4019874e1902000c8c1005a000442a893901ea00dc0008d65022a215409a802b00322ccc409878b12f2266441a82ff003e0c2c58d81b1091a028a075c2b7056a01f2024c1a905a90006016893901d6204c00080350c0e1824447892b115204b4078400181d6000200fc1351ae2012400f40eb824224d401b802d12720014490890b11ba1f940758353030202262a48597000a00d406e80d512c61e543c5820503ea17844c689d912f2143c05d8089074e3312075c02d1272048449a8549006e0014490813912161f9447c87e314ce1e543c5898d13b225e4300888f01aa02ec63f8acf03ea17843178cf901d505163158962826b04d40908934826b00dc01689390a9221cc2cf8d72824317f408a411f806a26e207ac0f50dd100de49d803702bd03b606780ed199100de4738036800300044094115800a248201bc0371241034e1708142817f04a403e40a584521d74602407b80f602fa03ec07b014901d621e8a7a80db17e4036403b80f60e341cb8399027200ec3c3802d11b605140a3403b800a1e3c01d86010ee100ee010807508aa00ec3a54075828e008201dc03b004200d4002878f02720c6421788070bfa18ac58d84230f361e8426487a91342194430a85b70a66034c08f403b80f6008409082c3000a1e3c09c87350dc60c3418b848d028e10bc22a87ef081e1d2c2fe80d9022a1da403a874f00fa) (ReplayFast.packedGroup 6 0x21c0a0804a8017002c00e89290042181446a87dd0bf6038c1e3888b0366039c2a48023829201b2005c8bd125201dc010800b00be214430281210bee0f1c03d8549111618543ca898d009e008c04a80cf019a03540268026804722f449480770046031405040239a7222f2005c929004622f41818113111623542fb80551246002c02f87dd004234dc3ca8671131a25ac3c48453037e0c2c05d810f016e03a417780f1005e05a43ef8261029a077a011c02302760152011c01d004223543ee845301e600aa005c00b01ae0894011800b027601540108611124623543ee82c3172a0acc029801d01ce01b2029c929117a017c428813b1246008406e8795131a014c02782a5010601dc0678d390f7101b601080dd0f2a263407880bb01360b2a027c07700aa07a4037807300da021400e817705ea013c054804d0341021616180e70595020e05280a080a70b0c09d8055054a22f404189288047002c09d80550042248c15288bd1252044c01580d701ba1e544c6802300a6020e04180f5013e039c64140538046002c09d80550056248c010892901ae22f403b80dd0f221ccc2a4805f10a223543ee86450b12027415080930b9e1ee42de80ed023603fc097810502a20d9c38780f30039008e005813b00aa00ac49180211252035c45e807701ba1e4c3a488d50fba06fc22980f309d613a400e848d0992031c322809306ce1ee2005c021001604ec2a489228017017c4288929117a008430289b5111618543c487950f161e443ae898d13b21ccc2eb85d50b1216dc2de813b1246036c03b80d10142013c45280230236002c097810301fe014c098831904aa095c0458084814301dc177405f936a0084308813b00aa04e4491824511160bb402f80210c0a18543ca86c5056231a411582d3114902262cb8d7480af214448f88a5023a04f2024c0050c02248a01ec1a5003900ee6618a428073263401d40378c5618140248a1c80671c3c01985f9120100ce09c870f0066180401c40338e1e17f447d88cb0fa6022200cc60708aa113409c8037007218042ff88d5003602ac65e803d0142015c3c580330c5e18b44bc8019014d00de220845508a6047c3c4878b0eba1ea44bc853d0c0e18ac2de8d7316fe2c6c108859d090600da073c0e701ca222a076c0051149018e03980cc8087010c03140eb826a007205fc107003900fe088803e80f3051c00e4001800205ac0b28079017d00264ad800881c3181c29e8059855a007a01dc16f00b203c200ec005106217e42fe883d106e00b441d8a550f1625e462c40138166019469c801d0025006e00289228027006c009803b0f09018e69c8062800703b4001407b80f6000a046c08d0005018e031800281bf2d1400140d784ee339206ac0eb0005034609380028147028c00140cf9542000a01fc03f0005033612580028087010c00140cb965a000a04fc09f000500460088002819335c400140c7832e000a007c00f000503163de8002816b079c00140b39662000a057ca77000502b651780028117022c00140a98516000a052c26d000502762d68002812302440014095812a000a04cc5b10005024e2d98002810b0a5c00140778602000a039c217000501be105800280cb0bfc001404f84ce000a018c7950f1626344ec80308073013c3ff402b8226222a004c9790011005e15685491399005601c8021002e0192003c02114861e2c4bc879512d618ac0158007002a05e4185406b8c560084015896280d3008429e8d7314a616742c687890f2a1e2c3d4896b12f2023c5bf8b1b0906058a030c11102021da202fc5570041017610c8002809f00b444a844d111617e40168895112e1814226888b0bfa224402785970289013e0168549112901360ac812c80971e543c5898d00dd01263c68c28808318bc2488ae6807b32f42cb85490109000e0018860806f00dc2694023828602bc16940098fb6321c0a78c7f026d000e010804b006a000c57687950d8a26344b582b10aae21943df800904a62e240fd802317de05a2011c04b0006008401a8aed0f2a1b1415885570012094c4c6804110ea21943df87fd007a21a402480f10046349a024c021006a2bb43ca896b168207040da881f030a013a01ec04b0006008401a8aed0f2a1b1415885570012094c0fd81e912d609445c48b410f221ccc3c98709008221d4122861110ca1efc1a9803d0cb6197c35b815f02e208c40e080b50166037c2ea85890a3a145c18d8364807b012c010803500062bb43ca898d008221d4011c0c7007900260258021006a000c576879512d62d043c88733131a1e241588557008221943df80ad01020014078815d013219dc3468c710d5a008c09f81c30fbe03dc0348009019609d457785790b7a191c283878280830014437800300960b0c2fc80488007008402580350f7e000c3fe804110ea0134434854f01c21e543c5898d13b225e402e887b199e02ec34f80d50b2e178431781f502da143a026c04d10f601760028372809b0d4c020887500061ff4010805d00950106002803d8bfa21ba017c0bb009a0af464d4003807a08ac41f800d082200bc43a80d301f604e4010804b006a14f44dc87890eba000c2de80c510de149420a80f9008100f6655883e805f20fc069883f005e21a403f850905c204e4010804b006a1efc29b805507ea18543c487950f16))) (q (q (ReplayFast.packedGroup 5 0xd447087e915da0ac42ab878b00d627344bc859d0b1a07046448182802b01244488005102a03ac00d8079017e230c012802b003a00f400c8014804f10ec00640238c6a002a00ac0230ed1004e2cf8046801f272449f854b11fd002e010802f0c0a0fd4013803f0fea23b44a08897000a206c46480330c2a22c400a885d001a0b84208802909fa03ec00580130c9e003a005c2e10fea0fd4480803108e201fc0f482031996000c05a81530f0e32d4005807c802b008430286150f1627643ca898d000a07f452f8081002a345401840338a920082014c0d31161009e300802e802308cc03f801102520b42012c02b01bd00760cf801c8047024400e401982ee0072009c43d0051003e307802480030b84000400b80e20112002c021000a002c2fe800f004e003c08c8012802f23843f489c900b1004e00788e10fd20064002800b0bf2250467880330f4e06ec01c400f80320074002800b002e02240078147007e232403280c90076010c3c380a3015a0132007c005001600d40df84531a6e1bbc3ca82a5131a19c42fc8453037e2ea400e8005001604e447688c9021e019405980d90726004c178809502e606940ad80c1017a003c177401780320074002800b006a1fa44708023037e114c69b86ef0f16230c152897900ca00fc064894100c2005c514804310ae162406587688047006400e80050016051c47087e9002e215c46180650192018402187690122028c031804c8033001400580230fd223840798441003100ce67882ad135d008e0d980e5007e008a00cc92d11c21fa445580f308aa00cc2fc894111c21fa400c812b002e215a011c0350112152447687f5004500fe2fc802e801f032401d80430f0e024406180a5178a003c01f403b822204043c3402f800a002a015c0650039007e1538557003d009e2a48035021a185200ac2cb00a20b12005c021001600540448922802b008400588d50fba00540158017004e167c070804b0075009e3ee88d500160054015801710a2017401088bd027218ac30288a5005e01a405c8027003a03cc025c44100ae1c3a013c0650166004c14e8026805f04e402d81bf08a60074377806500260a94013c099015d005e0108b330f2a25ac4c68bef016203c200ac015001618ac010860511aa1f7445e80170c2a258c3c487950f16167c3d4896b12f2229431d848d004e27340d8808f003a01940464027801616742c6862b0042181446a87dd05620acc2e488510ca22c9c00640178042155c29e885101a62292005c8d50fba017c428800b002e00544528021001a034c29e817a802f002c4da888b0042181409d89230a920374101859b002e) (ReplayFast.packedGroup 3 0xe0038049112223843f488571aae00d4010808103590006665814b002a004400187690216000200ac06f00e61da2007c93f0092224447d8005102a00341708245000e003c0a182d5022e01d2004c06700121e2a003c021002e0064455801500462504024889111c21fa40028007004e205200bc0231282008400c88ab002a01244488035003600141fa881501d60b8405f8181002d006642b80491122008c4a08015006a23843f4801b00420fd400f4015802a008c4a0862b004201244488005102a00d447087e91156006442b800d1a3e00dc21d87950b762b9c020896b0942025c0c140198042012444880231282)) (q (ReplayFast.packedGroup 2 0x4005808900410006003802312820124448800118ae1e844d08009000a008468f88ab001a2052000c001115600240248891000a205417080210046250431580130285000600188ab001201244488005102a0b8400d807f0001002642b802312820124448800711c21fa40048020800722ac001802d001d) (ReplayFast.packedGroup 0 0x2f0bfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h56 h58 h63 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3943 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,Z881,(R Z2140 u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,(R Z1100 u30 30),Z2275,Z3385⟩,⟨⟨Z473,Z4112,Z473,Z473⟩,Z1535,(R u57 Z2497 57),Z3651⟩,⟨(R Z651 u69 69),(R u37 Z1874 37),Z2722,Z3832⟩⟩,⟨⟨⟨Z35,Z3962,Z35,Z35⟩,Z907,Z2205,(R u122 Z3090 122)⟩,⟨⟨(R u71 Z331 71),(R Z4039 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),Z2343,Z3445⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4133,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,Z1726,Z2616,Z3715⟩,⟨Z702,(R u37 Z1907 37),(R u56 Z2769 56),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,Z2233,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4058 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1256 u27 27) u29 29),Z2373,Z3510⟩,⟨⟨Z559,Z4156,Z559,Z559⟩,Z1765,(R u56 Z2654 56),Z3757⟩,⟨(R u32 Z778 32),(R u37 (R u7 Z1971 7) 37),(R (R Z2856 u120 120) u127 127),Z3902⟩⟩,⟨⟨⟨Z159,(R Z4000 u27 27),Z159,Z159⟩,Z1023,Z2254,Z3324⟩,⟨⟨Z447,Z4091,Z447,Z447⟩,Z1428,Z2450,Z3570⟩,⟨Z593,Z1837,Z2677,Z3787⟩,⟨(R u65 Z840 65),Z2033,(R u57 Z2923 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,Z889,Z2154,(R u57 Z3002 57)⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,Z1107,(R u101 Z2317 101),Z3401⟩,⟨⟨Z480,Z4117,Z480,Z480⟩,(R u32 (R u31 Z1614 31) 32),Z2541,Z3658⟩,⟨Z665,(R u37 (R Z1888 u5 5) 37),Z2753,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3967,(R u1 Z40 1),(R u1 Z40 1)⟩,Z916,(R (R Z2220 u105 105) u123 123),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z336 7),(R Z4043 u27 27),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u56 Z1195 56),Z2348,Z3456⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1734,(R (R Z2641 u113 113) u123 123),Z3721⟩,⟨(R u71 Z736 71),(R u37 Z1911 37),Z2778,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z982,Z2237,(R u63 (R u31 Z3227 31) 63)⟩,⟨⟨(R u1 Z395 1),(R Z4063 u29 29),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3521⟩,⟨(R Z570 u28 28),Z1791,(R u56 Z2658 56),Z3762⟩,⟨Z791,(R u101 (R u71 Z1997 71) 101),(R u56 Z2863 56),(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z163,Z4005,Z163,Z163⟩,Z1054,Z2258,Z3331⟩,⟨⟨Z454,Z4097,Z454,Z454⟩,Z1440,(R Z2460 u64 64),Z3616⟩,⟨Z597,Z1843,Z2687,Z3801⟩,⟨Z864,(R Z2061 u120 120),(R u57 Z2927 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z2170,Z3052⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,Z1123,Z2332,Z3425⟩,⟨⟨Z484,Z4121,Z484,Z484⟩,(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3670⟩,⟨(R Z677 u30 30),(R u101 Z1892 101),Z2758,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z943 u23 23) u27 27),Z2224,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z341 7),(R Z4048 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2359,Z3477⟩,⟨⟨Z535,Z4144,Z535,Z535⟩,Z1753,(R (R Z2646 u113 113) u123 123),Z3733⟩,⟨Z758,(R u101 Z1932 101),Z2798,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z995 u28 28),Z2241,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4083,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1388 u89 89) u95 95),(R u63 Z2394 63),Z3531⟩,⟨Z576,Z1817,Z2662,Z3775⟩,⟨Z802,Z2022,(R (R u56 Z2881 56) u64 64),Z3913⟩⟩,⟨⟨⟨Z180,Z4009,Z180,Z180⟩,Z1064,Z2264,Z3339⟩,⟨⟨Z458,Z4103,Z458,Z458⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2482,Z3620⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1853,(R Z2695 u120 120),Z3811⟩,⟨Z869,(R u57 Z2076 57),(R u122 (R u121 Z2974 121) 122),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,Z2193,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R Z4034 u27 27) u29 29),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,(R u71 Z1158 71),Z2339,Z3434⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3708⟩,⟨Z692,(R u101 Z1899 101),(R u56 Z2765 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3975,(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,Z2228,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4054 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1232 u96 96) u120 120),Z2368,Z3501⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,Z1758,Z2650,Z3752⟩,⟨(R u32 Z774 32),(R u101 Z1939 101),(R u56 Z2807 56),Z3898⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z1017,Z2250,Z3317⟩,⟨⟨Z440,Z4087,Z440,Z440⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2421,Z3564⟩,⟨Z582,Z1825,(R u56 Z2666 56),Z3782⟩,⟨(R u1 Z814 1),(R u56 Z2028 56),(R u57 Z2919 57),Z3919⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,Z1088,Z2268,Z3372⟩,⟨⟨Z467,Z4107,Z467,Z467⟩,Z1531,Z2486,Z3644⟩,⟨Z632,Z1867,(R u37 Z2703 37),Z3828⟩,⟨Z877,Z2126,(R u122 (R u121 Z2978 121) 122),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3944 u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,(R Z2141 u58 58),(R u122 Z2998 122)⟩,⟨⟨Z261,Z4021,Z261,Z261⟩,(R Z1101 u30 30),(R u37 Z2278 37),Z3386⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,Z1536,(R u57 Z2499 57),Z3652⟩,⟨Z652,(R u37 Z1875 37),(R u101 Z2729 101),Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3963 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z909,(R (R Z2217 u105 105) u123 123),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z332 71),(R Z4040 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2345,Z3446⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,Z1728,Z2618,Z3716⟩,⟨Z703,(R u37 Z1908 37),Z2770,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3982 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,Z2234,(R u122 Z3201 122)⟩,⟨⟨Z386,(R Z4059 u29 29),Z386,Z386⟩,Z1288,Z2374,Z3512⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,Z1773,Z2655,Z3758⟩,⟨(R Z780 u15 15),(R u37 (R u7 Z1973 7) 37),(R (R Z2857 u120 120) u127 127),Z3903⟩⟩,⟨⟨⟨Z160,(R Z4001 u29 29),Z160,Z160⟩,(R (R (R Z1044 u5 5) u23 23) u29 29),Z2255,Z3325⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,Z1429,(R Z2456 u64 64),Z3613⟩,⟨Z594,Z1839,Z2681,Z3789⟩,⟨(R u65 Z843 65),Z2048,(R u57 Z2924 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,(R u122 Z2155 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z285,Z4025,Z285,Z285⟩,Z1108,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨⟨Z481,Z4118,Z481,Z481⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2557,Z3663⟩,⟨(R Z673 u30 30),(R u101 Z1889 101),(R u56 Z2754 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3968,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R Z2221 u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z337 7),(R Z4044 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u32 Z1196 32),Z2349,Z3458⟩,⟨⟨Z526,Z4140,Z526,Z526⟩,Z1735,(R (R Z2642 u113 113) u123 123),Z3722⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),Z2786,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z991 u28 28),Z2238,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨(R u1 Z396 1),Z4079,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2383,Z3524⟩,⟨(R Z571 u28 28),Z1799,(R u56 Z2659 56),Z3763⟩,⟨Z795,(R u101 (R u71 Z1999 71) 101),(R u56 Z2869 56),(R Z3907 u29 29)⟩⟩,⟨⟨⟨Z164,Z4006,Z164,Z164⟩,Z1056,Z2259,Z3333⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,(R Z1442 u96 96),(R Z2461 u64 64),Z3617⟩,⟨Z598,Z1844,Z2688,Z3803⟩,⟨Z865,(R u57 Z2067 57),(R u57 Z2928 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z2175,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z291,Z4029,Z291,Z291⟩,Z1124,Z2333,Z3427⟩,⟨⟨Z485,Z4122,Z485,Z485⟩,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3689⟩,⟨(R Z678 u30 30),(R u101 Z1895 101),Z2760,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,Z2225,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z342 7),(R Z4051 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 (R u32 Z1202 32) 56),Z2362,Z3488⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,Z1754,Z2647,Z3735⟩,⟨(R u32 Z770 32),(R u101 Z1934 101),Z2799,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z996 u28 28),Z2242,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4084,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R Z2404 u15 15),Z3534⟩,⟨Z578,Z1818,Z2663,Z3776⟩,⟨(R Z808 u96 96),(R u56 Z2023 56),(R (R u56 Z2883 56) u64 64),Z3915⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,Z1067,Z2265,Z3351⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,(R (R Z1497 u95 95) u125 125),Z2483,Z3632⟩,⟨Z628,Z1854,(R Z2696 u120 120),Z3823⟩,⟨Z871,(R u57 Z2080 57),(R u122 (R u121 Z2975 121) 122),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,Z2194,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4036 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2340,Z3436⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4128,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,Z1712,Z2600,Z3710⟩,⟨Z699,(R u101 Z1901 101),(R u56 Z2766 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z2229,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4055 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1233 u96 96) u120 120),Z2369,Z3505⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,Z1759,Z2651,Z3753⟩,⟨(R u32 Z775 32),Z1957,(R u63 (R u56 Z2808 56) 63),Z3899⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,Z1020,Z2251,Z3319⟩,⟨⟨Z443,Z4088,Z443,Z443⟩,Z1422,(R Z2432 u127 127),Z3566⟩,⟨Z588,Z1830,Z2667,Z3783⟩,⟨(R u1 Z817 1),Z2029,(R u57 Z2920 57),Z3920⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,Z1089,Z2269,Z3373⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,Z1532,Z2487,Z3645⟩,⟨Z635,Z1868,(R u37 Z2706 37),Z3829⟩,⟨Z878,Z2128,(R u122 (R u121 Z2979 121) 122),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3946,(R u1 Z6 1),(R u1 Z6 1)⟩,Z884,(R Z2142 u58 58),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R Z269 u5 5),Z4022,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),Z2299,Z3388⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1543,(R u57 Z2503 57),Z3653⟩,⟨Z656,(R u37 Z1882 37),(R u101 Z2736 101),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3964 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,(R Z2218 u105 105),(R u122 Z3092 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4041 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2346,Z3452⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1729,Z2619,Z3718⟩,⟨Z704,(R u37 Z1909 37),Z2771,Z3878⟩⟩,⟨⟨⟨Z87,(R Z3983 u29 29),Z87,Z87⟩,Z970,Z2235,(R Z3208 u125 125)⟩,⟨⟨Z387,(R Z4060 u29 29),Z387,Z387⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3515⟩,⟨⟨(R Z567 u28 28),Z4160,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1787,Z2656,Z3759⟩,⟨Z785,(R u37 (R u7 Z1974 7) 37),(R u56 Z2860 56),Z3904⟩⟩,⟨⟨⟨Z161,Z4003,Z161,Z161⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),Z2256,Z3327⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,Z1430,(R Z2458 u64 64),Z3614⟩,⟨Z595,Z1841,Z2682,Z3791⟩,⟨(R u65 Z849 65),Z2052,(R u57 Z2925 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z2161,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,Z1109,Z2329,Z3415⟩,⟨⟨Z482,Z4119,Z482,Z482⟩,Z1659,Z2560,Z3665⟩,⟨(R Z675 u30 30),(R u101 Z1890 101),(R u56 Z2755 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3969,(R u1 Z42 1),(R u1 Z42 1)⟩,Z921,(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z339 7),(R Z4045 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 (R u32 Z1197 32) 56),Z2351,Z3469⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1749,(R (R Z2644 u113 113) u123 123),Z3724⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z2788,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z992 u28 28),Z2239,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R u1 Z401 1),Z4080,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1335 u89 89),(R u63 Z2385 63),Z3528⟩,⟨(R Z572 u28 28),Z1813,(R u56 Z2660 56),Z3764⟩,⟨Z797,(R u101 (R u71 Z2000 71) 101),(R u56 Z2872 56),(R Z3908 u29 29)⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,Z1058,Z2260,Z3335⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,(R Z1446 u96 96),Z2469,Z3618⟩,⟨Z599,Z1847,Z2689,Z3806⟩,⟨Z866,(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z2188,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z293,Z4031,Z293,Z293⟩,Z1127,Z2335,Z3430⟩,⟨⟨Z487,Z4123,Z487,Z487⟩,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3691⟩,⟨Z680,(R u101 Z1896 101),Z2762,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3973,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,Z2226,Z3158⟩,⟨⟨(R u7 Z343 7),(R Z4052 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,Z2365,Z3489⟩,⟨⟨Z540,Z4147,Z540,Z540⟩,Z1756,(R u56 Z2648 56),Z3737⟩,⟨(R u32 Z772 32),(R u101 Z1936 101),(R Z2800 u120 120),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1011,Z2243,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u65 Z424 65),Z4085,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2409,Z3560⟩,⟨Z579,Z1819,(R u56 Z2664 56),Z3778⟩,⟨(R Z809 u96 96),(R u56 Z2025 56),(R (R u56 Z2884 56) u64 64),Z3916⟩⟩,⟨⟨⟨Z182,Z4011,Z182,Z182⟩,(R Z1072 u69 69),Z2266,Z3352⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R (R Z1498 u89 89) u125 125),Z2484,Z3635⟩,⟨Z629,Z1865,(R Z2698 u120 120),Z3826⟩,⟨Z873,Z2117,(R u122 (R u121 Z2976 121) 122),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z905,Z2195,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4037 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),Z2341,Z3437⟩,⟨⟨(R Z515 u15 15),Z4129,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1723,Z2613,Z3712⟩,⟨Z700,(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z2231,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4056 u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1244 57),Z2370,Z3508⟩,⟨⟨Z551,Z4153,Z551,Z551⟩,Z1760,(R u56 Z2652 56),Z3754⟩,⟨Z776,Z1958,(R u63 (R u56 Z2811 56) 63),Z3900⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,Z1021,Z2252,Z3321⟩,⟨⟨Z444,Z4089,Z444,Z444⟩,Z1423,Z2435,Z3568⟩,⟨Z591,Z1833,Z2675,Z3784⟩,⟨(R u1 Z819 1),(R u56 Z2030 56),(R u57 Z2921 57),Z3921⟩⟩,⟨⟨⟨Z186,(R Z4017 u27 27),Z186,Z186⟩,(R Z1097 u30 30),Z2270,Z3382⟩,⟨⟨Z470,Z4109,Z470,Z470⟩,Z1533,(R u57 Z2490 57),Z3647⟩,⟨Z637,Z1869,(R u37 Z2710 37),Z3830⟩,⟨Z879,Z2135,(R u122 (R u121 Z2980 121) 122),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3947,(R u1 Z7 1),(R u1 Z7 1)⟩,Z887,(R Z2143 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R Z270 u5 5),Z4023,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1103,(R u101 Z2311 101),Z3390⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,Z1546,Z2511,Z3654⟩,⟨Z663,(R u37 Z1883 37),(R (R Z2748 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z912,(R (R Z2219 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z334,(R Z4042 u27 27),Z334,Z334⟩,(R u32 Z1193 32),Z2347,Z3454⟩,⟨⟨Z523,Z4137,Z523,Z523⟩,Z1732,Z2630,Z3719⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),Z2773,Z3879⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,Z971,Z2236,(R u63 (R u31 Z3226 31) 63)⟩,⟨⟨(R u1 Z389 1),(R Z4062 u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2376,Z3519⟩,⟨⟨(R Z569 u28 28),Z4165,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1788,Z2657,Z3760⟩,⟨Z788,(R u101 (R u71 Z1988 71) 101),(R u56 Z2862 56),(R Z3905 u27 27)⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,Z1051,Z2257,Z3328⟩,⟨⟨Z453,Z4094,Z453,Z453⟩,Z1434,(R Z2459 u64 64),Z3615⟩,⟨Z596,Z1842,Z2683,Z3792⟩,⟨(R (R Z859 u89 89) u113 113),Z2055,(R u57 Z2926 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R Z2165 u105 105),(R u57 Z3013 57)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,Z1112,Z2330,Z3424⟩,⟨⟨Z483,Z4120,Z483,Z483⟩,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3666⟩,⟨(R Z676 u30 30),(R u101 Z1891 101),(R u56 Z2757 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z938 u23 23) u27 27),Z2223,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z340 7),(R Z4047 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u32 Z1199 32),Z2358,Z3472⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,Z1752,(R Z2645 u123 123),Z3727⟩,⟨(R u71 Z749 71),(R u37 Z1915 37),Z2797,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z994 u28 28),Z2240,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z410,Z4082,Z410,Z410⟩,Z1375,(R u63 Z2388 63),Z3530⟩,⟨Z575,Z1814,Z2661,Z3773⟩,⟨Z799,Z2011,(R (R u56 Z2880 56) u64 64),Z3912⟩⟩,⟨⟨⟨Z179,Z4008,Z179,Z179⟩,Z1060,Z2262,Z3337⟩,⟨⟨Z457,Z4100,Z457,Z457⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2481,Z3619⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),Z1848,Z2693,Z3809⟩,⟨Z868,(R u57 Z2074 57),(R u122 (R u121 Z2973 121) 122),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,Z2191,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2336,Z3433⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,(R u101 (R u65 Z1692 65) 101),(R Z2590 u113 113),Z3696⟩,⟨Z682,(R u101 Z1898 101),(R u56 Z2764 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,Z2227,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4053 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1220,Z2367,Z3500⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1757,Z2649,Z3746⟩,⟨Z773,(R u101 Z1937 101),Z2806,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1014,Z2248,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4086,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1391 u89 89) u123 123),Z2415,Z3563⟩,⟨Z581,Z1822,(R u56 Z2665 56),Z3780⟩,⟨Z811,(R u56 Z2027 56),(R (R u56 Z2885 56) u64 64),Z3918⟩⟩,⟨⟨⟨Z183,Z4012,Z183,Z183⟩,Z1076,Z2267,Z3353⟩,⟨⟨Z462,Z4106,Z462,Z462⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2485,Z3641⟩,⟨Z631,Z1866,Z2700,Z3827⟩,⟨Z875,Z2124,(R u122 (R u121 Z2977 121) 122),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,Z2196,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z330 71),(R Z4038 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2342,Z3439⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4132,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,Z1724,Z2615,Z3713⟩,⟨Z701,(R u37 Z1906 37),(R u56 Z2768 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z2232,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z368 71),(R Z4057 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1245 57),Z2371,Z3509⟩,⟨⟨Z557,Z4155,Z557,Z557⟩,Z1763,(R u56 Z2653 56),Z3756⟩,⟨(R u32 Z777 32),(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63),Z3901⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z1022,Z2253,Z3322⟩,⟨⟨Z446,Z4090,Z446,Z446⟩,Z1424,Z2439,Z3569⟩,⟨Z592,Z1836,Z2676,Z3786⟩,⟨Z833,(R u56 Z2031 56),(R u57 Z2922 57),Z3922⟩⟩,⟨⟨⟨Z187,(R Z4018 u29 29),Z187,Z187⟩,(R Z1098 u30 30),Z2274,Z3384⟩,⟨⟨Z472,Z4111,Z472,Z472⟩,Z1534,(R u57 Z2493 57),Z3649⟩,⟨(R Z647 u69 69),Z1870,(R u37 Z2712 37),Z3831⟩,⟨Z880,(R Z2138 u58 58),(R u122 (R u121 Z2981 121) 122),Z3942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
