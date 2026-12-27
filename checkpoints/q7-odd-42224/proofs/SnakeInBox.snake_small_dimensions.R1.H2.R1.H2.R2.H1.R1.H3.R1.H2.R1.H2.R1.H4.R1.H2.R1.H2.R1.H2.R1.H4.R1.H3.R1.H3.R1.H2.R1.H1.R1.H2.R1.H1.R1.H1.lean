import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2484000 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117023) (lf 62129856897071) (lf 117659287601196)) (node (lf 47832447049751) (lf 14832771277) (lf 1720445434923302974) (lf 16107044948)) (node (lf 30239321546787) (lf 136904298930377) (lf 3457327) (lf 30239321546787)) (node (lf 8855301943827497320616) (lf 1612349146718330950) (lf 3482023) (lf 8855301943827497320616))) (node (node (lf 1630343) (lf 106115691389089) (lf 111225898279995991998988336) (lf 14362001460)) (node (lf 120407194837147) (lf 53331750363153) (lf 70926084087873) (lf 139653278580836)) (node (lf 1333122667527872550) (lf 68725987057749) (lf 3408193) (lf 1333122667527872550)) (node (lf 105015777091735) (lf 57731273269289) (lf 425991) (lf 105015777091735))) (node (node (lf 9887797121270329483268) (lf 112163609419970) (lf 1728691) (lf 12885450816)) (node (lf 18144022470681) (lf 981902380672499858) (lf 3211535) (lf 18144022470681)) (node (lf 1351139265060642858) (lf 69825364418591) (lf 3244363) (lf 1351139265060642858)) (node (lf 34638576050203) (lf 136904835899561) (lf 102264782405656) (lf 34638576050203))) (node (node (lf 7674638256168252833928) (lf 99135754527527676485861384) (lf 136904768684216) (lf 16912449603)) (node (lf 123705863954585) (lf 1777753) (lf 3326235) (lf 123705863954585)) (node (lf 35737416622121) (lf 106390194929471083827036192) (lf 3408225) (lf 35737416622121)) (node (lf 1564735) (lf 132507057873069) (lf 131951865233436) (lf 1564735)))) (node (node (node (lf 1597587) (lf 140200551833775) (lf 140203907735783) (lf 131952938975276)) (node (lf 1253401) (lf 15906611405) (lf 140204578824383) (lf 123159664394326)) (node (lf 56628540153895) (lf 1794139) (lf 3473717) (lf 56628540153895)) (node (lf 12282388643) (lf 131407277777095) (lf 3449251) (lf 12282388643))) (node (node (lf 40134925950981) (lf 565315) (lf 132507192107217) (lf 16107044916)) (node (lf 2080595991) (lf 132505178579145) (lf 3252619) (lf 139654083887216)) (node (lf 12416524455) (lf 139103053766813) (lf 3522881) (lf 12416524455)) (node (lf 828762948696850582) (lf 62129453998121) (lf 1695879) (lf 828762948696850582))) (node (node (lf 1433759) (lf 98531217821735768159698950) (lf 1024101) (lf 117660629778496)) (node (lf 18143888220177) (lf 1540282755513507910) (lf 3457297) (lf 18143888220177)) (node (lf 3288719399) (lf 140202833862871) (lf 3391829) (lf 3288719399)) (node (lf 12819325083) (lf 136904835670185) (lf 117657945423896) (lf 12819325083))) (node (node (lf 10403111059) (lf 8560262142083443753096) (lf 16980598971) (lf 125357748158536)) (node (lf 123708011454609) (lf 53332287348809) (lf 3178785) (lf 123708011454609)) (node (lf 62126769446957) (lf 1013431976714764496) (lf 3514795) (lf 62126769446957)) (node (lf 35738356211759) (lf 132507057823917) (lf 105564391079976) (lf 35738356211759)))) (node (node (node (lf 1170973287317045253) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 12482723892)) (node (lf 1261056276323049480) (lf 909391) (lf 140204511707326) (lf 125359358771296)) (node (lf 127005338443943) (lf 16846135515) (lf 3408183) (lf 127005338443943)) (node (lf 1499191) (lf 1044962122311188646) (lf 3359103) (lf 1499191))) (node (node (lf 40134926082057) (lf 1728707) (lf 1085498367919390896) (lf 105565330604086)) (node (lf 86441664369572614550798358) (lf 132506252353737) (lf 3482023) (lf 86441664369572614550798358)) (node (lf 32438747504683) (lf 1008927827197264028) (lf 3375433) (lf 32438747504683)) (node (lf 101717107875993) (lf 128108608659625) (lf 15301640199) (lf 101717107875993))) (node (node (lf 3288473613) (lf 8486466157489704943750) (lf 827445) (lf 131954281152576)) (node (lf 53330676293661) (lf 122610110881991) (lf 3326231) (lf 53330676293661)) (node (lf 12819243183) (lf 140202699579551) (lf 3424599) (lf 12819243183)) (node (lf 16980074669) (lf 16040960235) (lf 139648178307096) (lf 16980074669))) (node (node (lf 1278104) (lf 1925315) (lf 2072701) (lf 138551887888456)) (node (lf 159432004911139) (lf 53332287332377) (lf 3408169) (lf 159432004911139)) (node (lf 132503030849709) (lf 1013430876934635680) (lf 3457383) (lf 132503030849709)) (node (lf 34638576148527) (lf 139104127590605) (lf 117659019165736) (lf 34638576148527)))) (node (node (node (lf 581639) (lf 11806492703664705503264) (lf 70926084186193) (lf 13422362676)) (node (lf 32437673631771) (lf 1958095) (lf 70927023743041) (lf 138553498501216)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3522871) (lf 6715398561535624495238)) (node (lf 170427993604118) (lf 57731273498697) (lf 3473791) (lf 170427993604118))) (node (node (lf 1155085) (lf 55531042054213) (lf 2056403) (lf 125356540198966)) (node (lf 12819095703) (lf 8265082710607389065360) (lf 3326217) (lf 12819095703)) (node (lf 58827831894059) (lf 69825498701911) (lf 3490121) (lf 58827831894059)) (node (lf 136902151184537) (lf 136904835915945) (lf 85772107743256) (lf 136902151184537))) (node (node (lf 14026940553) (lf 48933703852041) (lf 16712007896) (lf 688195)) (node (lf 53330676293649) (lf 999917878962176150) (lf 3473689) (lf 53330676293649)) (node (lf 16040452263) (lf 106390194929471084095537232) (lf 3211615) (lf 16040452263)) (node (lf 16979959965) (lf 68727060930661) (lf 10469670940) (lf 16979959965))) (node (node (lf 30238650343447) (lf 6241787981) (lf 2089087) (lf 14362001492)) (node (lf 15369347235) (lf 136904298930391) (lf 3522857) (lf 15369347235)) (node (lf 132503030833297) (lf 15504007331) (lf 3285391) (lf 132503030833297)) (node (lf 69823216672799) (lf 62129856929895) (lf 131952670539816) (lf 69823216672799))))) (node (node (node (node (lf 1204359) (lf 140200551866551) (lf 69826572574767) (lf 123156845821996)) (node (lf 84023517546408279781031942) (lf 15906513101) (lf 14093889002892771967038) (lf 16643981396)) (node (lf 56627600613411) (lf 136904298930329) (lf 3522863) (lf 56627600613411)) (node (lf 8855234388183685070992) (lf 1612349146718330918) (lf 3506545) (lf 8855234388183685070992))) (node (node (lf 1122313) (lf 12953526449) (lf 111225898279995991730552880) (lf 15033172020)) (node (lf 1286173) (lf 62127843385361) (lf 3187075) (lf 131956831289446)) (node (lf 1333122667058085896) (lf 53332555767837) (lf 3440961) (lf 1333122667058085896)) (node (lf 101717107859607) (lf 62129454227529) (lf 1105972) (lf 101717107859607))) (node (node (lf 9961593105864873607174) (lf 1630279) (lf 137454121795762) (lf 109964048269376)) (node (lf 35736342749213) (lf 1531274456747122756) (lf 3244303) (lf 35736342749213)) (node (lf 1351139265060642828) (lf 105785658223678075989245982) (lf 3342667) (lf 1351139265060642828)) (node (lf 172627486793770) (lf 136905372803273) (lf 13087473688) (lf 172627486793770))) (node (node (lf 1812127763) (lf 119310502125705) (lf 17114833147) (lf 13422461000)) (node (lf 123705863938193) (lf 53332287348821) (lf 3391773) (lf 123705863938193)) (node (lf 35737416605737) (lf 106390194929469984315408416) (lf 3440993) (lf 35737416605737)) (node (lf 35738356244535) (lf 139104127639781) (lf 138548935098396) (lf 35738356244535)))) (node (node (node (lf 1597603) (lf 140200551833759) (lf 140203907735727) (lf 136350985551916)) (node (lf 10330573015638421454856) (lf 663631) (lf 140204578693311) (lf 125358687682646)) (node (lf 30239724199971) (lf 6376087579) (lf 3506485) (lf 30239724199971)) (node (lf 12282388627) (lf 131407143526567) (lf 3187075) (lf 12282388627))) (node (node (lf 22541666230281) (lf 581699) (lf 132507057856721) (lf 16643981364)) (node (lf 4228112411) (lf 132506252353741) (lf 3350935) (lf 139654889193596)) (node (lf 101716705222823) (lf 139103322218701) (lf 3547567) (lf 101716705222823)) (node (lf 855785096552431766) (lf 132506789404901) (lf 688135) (lf 855785096552431766))) (node (node (lf 927837191354318982) (lf 127008023060679) (lf 1024085) (lf 123158187999296)) (node (lf 35736342732825) (lf 1540282755513507862) (lf 3358995) (lf 35736342732825)) (node (lf 7449485359) (lf 140202833862815) (lf 3473749) (lf 7449485359)) (node (lf 9224227823600260169882) (lf 1925227) (lf 123155503644696) (lf 9224227823600260169882))) (node (node (lf 12013723795) (lf 12175328519692063703106) (lf 17114816747) (lf 126457259802696)) (node (lf 8265006124671624773784) (lf 53332287348761) (lf 3359011) (lf 8265006124671624773784)) (node (lf 35737416572945) (lf 1013431976714764448) (lf 3539297) (lf 35737416572945)) (node (lf 69823350956087) (lf 139104396091597) (lf 109962437656616) (lf 69823350956087)))) (node (node (node (lf 73735) (lf 1441222253865320496) (lf 9372026984762365821102) (lf 12885426228)) (node (lf 119307817394327) (lf 1712335) (lf 140204511576254) (lf 126458870415456)) (node (lf 127005875314855) (lf 14967070931) (lf 3424567) (lf 127005875314855)) (node (lf 34638307581975) (lf 1071984270166769830) (lf 3383707) (lf 34638307581975))) (node (node (lf 79791760605864921497911300) (lf 1859779) (lf 1085498367650955440) (lf 109963377180726)) (node (lf 10805829783) (lf 123709085524113) (lf 3522821) (lf 10805829783)) (node (lf 32438613270563) (lf 1826911) (lf 3408201) (lf 32438613270563)) (node (lf 136901614297257) (lf 136905372803303) (lf 15301927012) (lf 136901614297257))) (node (node (lf 5435957257) (lf 1646665) (lf 696373) (lf 136352327729216)) (node (lf 35736342700049) (lf 122610110881943) (lf 3375385) (lf 35736342700049)) (node (lf 16040468655) (lf 8265145767599913156766) (lf 3473751) (lf 16040468655)) (node (lf 16980074653) (lf 16040943787) (lf 10469408796) (lf 16980074653))) (node (node (lf 1237015) (lf 1925339) (lf 16980599021) (lf 688207)) (node (lf 1368227) (lf 48933972287513) (lf 3424553) (lf 1368227)) (node (lf 132503030849705) (lf 15504023779) (lf 3506535) (lf 132503030849705)) (node (lf 34638576148511) (lf 139104127590573) (lf 123156577386536) (lf 34638576148511)))) (node (node (node (lf 1122439) (lf 1441222253865205792) (lf 70926083956785) (lf 647220)) (node (lf 32437539397651) (lf 1712209) (lf 70927023611969) (lf 126459138850916)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 3359035) (lf 8486285992611741450374)) (node (lf 1396149973036613654) (lf 57731273498665) (lf 3506559) (lf 1396149973036613654))) (node (node (lf 24740957921293) (lf 46734143692805) (lf 2056371) (lf 131953610063926)) (node (lf 14966579351) (lf 8855378520966094717072) (lf 3178765) (lf 14966579351)) (node (lf 58827831861283) (lf 53332690001951) (lf 3539273) (lf 58827831861283)) (node (lf 136901614182553) (lf 136905372803301) (lf 92369177608216) (lf 136901614182553))) (node (node (lf 11879587985) (lf 99135754527527676485877828) (lf 16712007864) (lf 1597524)) (node (lf 87045020344130017658339344) (lf 972895731106496662) (lf 3490073) (lf 87045020344130017658339344)) (node (lf 16040583343) (lf 106389051217826615441096736) (lf 3244383) (lf 16040583343)) (node (lf 105565599924380) (lf 62129722662957) (lf 117658213859356) (lf 105565599924380))) (node (node (lf 47830836387863) (lf 5167947789) (lf 70927023726655) (lf 15033172052)) (node (lf 15369347241) (lf 123709622509721) (lf 3391789) (lf 15369347241)) (node (lf 132503030800529) (lf 1876069) (lf 3375473) (lf 132503030800529)) (node (lf 106115691372719) (lf 69826572574827) (lf 138549740404776) (lf 106115691372719))))) (node (node (node (node (lf 1335431) (lf 140200551866543) (lf 69826438324327) (lf 125355869110316)) (node (lf 6715326495144419672198) (lf 14832738501) (lf 1720444884026638398) (lf 16912449620)) (node (lf 30239724216359) (lf 136903761928345) (lf 3375413) (lf 30239724216359)) (node (lf 8855301943827363070096) (lf 1612345848116068390) (lf 3539313) (lf 8855301943827363070096))) (node (node (lf 22541666164741) (lf 12953526433) (lf 111225898279994892218925104) (lf 15301640244)) (node (lf 1279072873855819802) (lf 62128917192721) (lf 3195139) (lf 138553901154406)) (node (lf 10920940892388331929608) (lf 53332555702301) (lf 3473729) (lf 10920940892388331929608)) (node (lf 855785096552530086) (lf 62129454227497) (lf 12885426183) (lf 855785096552530086))) (node (node (lf 1302673) (lf 56630687899719) (lf 991317) (lf 12885549120)) (node (lf 35736342749209) (lf 1761367) (lf 3260687) (lf 35736342749209)) (node (lf 1450157) (lf 123710025195735) (lf 3342673) (lf 1450157)) (node (lf 172627486793754) (lf 136905372803241) (lf 109961363914776) (lf 172627486793754))) (node (node (lf 150634838016019) (lf 8560226109437932765320) (lf 16980599019) (lf 117661166649416)) (node (lf 123705863905425) (lf 48934106603593) (lf 3522845) (lf 123705863905425)) (node (lf 26941055115281) (lf 123710025212121) (lf 3473761) (lf 26941055115281)) (node (lf 35738356244527) (lf 139104396091621) (lf 11274715176) (lf 35738356244527)))) (node (node (node (lf 106663500726406) (lf 7084410014100092207262) (lf 140203773485287) (lf 138550008840236)) (node (lf 1261056276323049494) (lf 647239) (lf 140203773386943) (lf 131955757547606)) (node (lf 56628540203047) (lf 14967087323) (lf 3522869) (lf 56628540203047)) (node (lf 837769598262853778) (lf 1071984270166999238) (lf 3219847) (lf 837769598262853778))) (node (node (lf 40133852274697) (lf 1614019) (lf 1085498367919587536) (lf 16912449588)) (node (lf 6375596059) (lf 123709085556881) (lf 3416479) (lf 6375596059)) (node (lf 12416589993) (lf 139103322218653) (lf 3227973) (lf 12416589993)) (node (lf 855784546461073558) (lf 136904835916005) (lf 1106004) (lf 855784546461073558))) (node (node (lf 1187857) (lf 7896134315035445444742) (lf 1024053) (lf 125357211287616)) (node (lf 53328528777241) (lf 1540279456911376406) (lf 3227927) (lf 53328528777241)) (node (lf 7449468967) (lf 140202699612375) (lf 3539285) (lf 7449468967)) (node (lf 12953542813) (lf 7449976939) (lf 125354526933016) (lf 12953542813))) (node (node (lf 14161240211) (lf 1794253) (lf 17114816731) (lf 131954818023496)) (node (lf 8265006124671490523280) (lf 48934106505241) (lf 3260711) (lf 8265006124671490523280)) (node (lf 62126769446953) (lf 1013431976714698912) (lf 3359079) (lf 62126769446953)) (node (lf 69823350956079) (lf 139104396091565) (lf 11274936360) (lf 69823350956079)))) (node (node (node (lf 188423) (lf 1441222253865320480) (lf 9372022478413690945710) (lf 548916)) (node (lf 14564139161) (lf 1695943) (lf 140203706269886) (lf 131956428636256)) (node (lf 127005875298467) (lf 14698569883) (lf 3473719) (lf 127005875298467)) (node (lf 170428463505446) (lf 1908841) (lf 3408255) (lf 170428463505446))) (node (node (lf 110511187435657) (lf 1613893) (lf 1085497268139327664) (lf 12214501430)) (node (lf 12819112095) (lf 132505178546321) (lf 3547567) (lf 12819112095)) (node (lf 58826892337187) (lf 53332690034775) (lf 3424585) (lf 58826892337187)) (node (lf 136901614297241) (lf 132506789404873) (lf 16107044871) (lf 136901614297241))) (node (node (lf 82209907429036952849055752) (lf 57729796874309) (lf 2039929) (lf 139650862661696)) (node (lf 53328528744465) (lf 119311441649815) (lf 3408153) (lf 53328528744465)) (node (lf 16040452267) (lf 1843297) (lf 3490135) (lf 16040452267)) (node (lf 16980123821) (lf 1941613) (lf 100066027552796) (lf 16980123821))) (node (node (lf 30238247673875) (lf 1053962173398220994) (lf 16980484317) (lf 1695828)) (node (lf 1466531) (lf 53332287234073) (lf 3457321) (lf 1466531)) (node (lf 132504104607919) (lf 15772459235) (lf 3539303) (lf 132504104607919)) (node (lf 69823216705591) (lf 9298226494919463764140) (lf 125355600674856) (lf 69823216705591)))) (node (node (node (lf 1237127) (lf 12953575609) (lf 111225898279995991999184944) (lf 1695796)) (node (lf 50031738724379) (lf 62128917192781) (lf 70926889525345) (lf 131956697071716)) (node (lf 1384489) (lf 53332555816989) (lf 3350935) (lf 1384489)) (node (lf 101717107957927) (lf 62129454243913) (lf 3539327) (lf 101717107957927))) (node (node (lf 24740957888517) (lf 97926681079912863791333380) (lf 1859795) (lf 12482936890)) (node (lf 14966841503) (lf 14698602707) (lf 3195149) (lf 14966841503)) (node (lf 1053937981860438178) (lf 69825498701855) (lf 3162443) (lf 1053937981860438178)) (node (lf 864792845495894168) (lf 132506789388457) (lf 10200973336) (lf 864792845495894168))) (node (node (lf 14027071633) (lf 99135754527523827993837576) (lf 16711876792) (lf 14362894422)) (node (lf 123705863954589) (lf 999917878962077846) (lf 3522841) (lf 123705863954589)) (node (lf 1450033) (lf 106390194929471084095537184) (lf 3342687) (lf 1450033)) (node (lf 138550948757660) (lf 132507057873125) (lf 123155772080156) (lf 138550948757660))) (node (node (lf 47832447000599) (lf 7315496973) (lf 1720445434923434078) (lf 15301640276)) (node (lf 11544101026) (lf 136903762043081) (lf 3457325) (lf 11544101026)) (node (lf 132504104607889) (lf 1062977070778040516) (lf 3441009) (lf 132504104607889)) (node (lf 140200686117047) (lf 62129856929839) (lf 11543150636) (lf 140200686117047))))) (node (node (node (node (lf 1335443) (lf 140200551866527) (lf 140203907735787) (lf 126455380754476)) (node (lf 7895918115861830975622) (lf 15906480325) (lf 140204578824415) (lf 17046683732)) (node (lf 56628003282983) (lf 1008925627905540248) (lf 3391797) (lf 56628003282983)) (node (lf 12550856883) (lf 13208364209916567142438) (lf 3252619) (lf 12550856883))) (node (node (lf 40133852209157) (lf 869299194036617376) (lf 132507192107241) (lf 15435874356)) (node (lf 1279072873855819788) (lf 101553901283135817486237712) (lf 3227907) (lf 138554572243056)) (node (lf 1333122667527872520) (lf 139103322218715) (lf 3506497) (lf 1333122667527872520)) (node (lf 855785096552530070) (lf 57731139051561) (lf 1597575) (lf 855785096552530070))) (node (node (lf 1433745) (lf 98530627489893313900199942) (lf 991285) (lf 12885590080)) (node (lf 53330676293663) (lf 52232641372183) (lf 3326223) (lf 53330676293663)) (node (lf 1433647) (lf 140202833862875) (lf 3375445) (lf 1433647)) (node (lf 12819325107) (lf 132506789159081) (lf 10201235480) (lf 12819325107))) (node (node (lf 1728659) (lf 8560262142083443769480) (lf 16980599003) (lf 123158724870216)) (node (lf 123708011454617) (lf 48934106603545) (lf 3440927) (lf 123708011454617)) (node (lf 62125695672361) (lf 123710025212113) (lf 3490145) (lf 62125695672361)) (node (lf 69823350956091) (lf 132507057823949) (lf 100066832859176) (lf 69823350956091)))) (node (node (node (lf 4630618117) (lf 1581121) (lf 140203773452463) (lf 12214255668)) (node (lf 1261056275853262856) (lf 778319) (lf 140204511707358) (lf 138552827412566)) (node (lf 88859811084653856798556166) (lf 14832853203) (lf 3359031) (lf 88859811084653856798556166)) (node (lf 2523189) (lf 1071984270166999206) (lf 3416479) (lf 2523189))) (node (node (lf 40134926016521) (lf 1630403) (lf 1085498367919587504) (lf 17046683700)) (node (lf 6375596055) (lf 132505178579089) (lf 3449251) (lf 6375596055)) (node (lf 12416524425) (lf 139103053652125) (lf 3342663) (lf 12416524425)) (node (lf 136902151184567) (lf 128108608659657) (lf 14362402902) (lf 136902151184567))) (node (node (lf 1140957193) (lf 8486430125394151096454) (lf 827477) (lf 126456722931776)) (node (lf 35736342732817) (lf 119311441748167) (lf 3277079) (lf 35736342732817)) (node (lf 91277957943850287122169894) (lf 140202699612319) (lf 3359063) (lf 91277957943850287122169894)) (node (lf 16980123835) (lf 1630363545496281130) (lf 131951596797976) (lf 16980123835))) (node (node (lf 1245330) (lf 1925325) (lf 17114816699) (lf 136352864600136)) (node (lf 2886000675) (lf 53332287332425) (lf 3375401) (lf 2886000675)) (node (lf 62126769446929) (lf 1013431976446263456) (lf 3408231) (lf 62126769446929)) (node (lf 69823350956063) (lf 132507057627309) (lf 11274977320) (lf 69823350956063)))) (node (node (node (lf 319495) (lf 11806492703664705503264) (lf 1974385) (lf 1597492)) (node (lf 7969822190145161576584) (lf 1827023) (lf 70927023743073) (lf 136354475212896)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 3506487) (lf 127005875364007)) (node (lf 170428463505430) (lf 62129454243941) (lf 3441023) (lf 170428463505430))) (node (node (lf 900812294115631238) (lf 46734412161093) (lf 2056419) (lf 123157516910646)) (node (lf 10671579287) (lf 132506252353681) (lf 3383707) (lf 10671579287)) (node (lf 58827831877675) (lf 69825498701915) (lf 3457353) (lf 58827831877675)) (node (lf 136902151184553) (lf 136904835915977) (lf 16912449543) (lf 136902151184553))) (node (node (lf 11879456905) (lf 44535120437257) (lf 136904835801273) (lf 13422362691)) (node (lf 53330676293657) (lf 999917878962176198) (lf 3424537) (lf 53330676293657)) (node (lf 12819226791) (lf 53332690051105) (lf 3539287) (lf 12819226791)) (node (lf 16980123805) (lf 62129722712109) (lf 109961632350236) (lf 16980123805))) (node (node (lf 47830433718291) (lf 5436448837) (lf 139105000063196) (lf 16912449615)) (node (lf 15235080355) (lf 123709622509769) (lf 3506473) (lf 15235080355)) (node (lf 132503030833321) (lf 15772475619) (lf 3391851) (lf 132503030833321)) (node (lf 69823216672815) (lf 1957999) (lf 126455112319016) (lf 69823216672815)))) (node (node (node (lf 1368199) (lf 12953575601) (lf 111225344864161882050265136) (lf 688180)) (node (lf 10404368998033204142098) (lf 62128917192777) (lf 70926889525313) (lf 138553766936676)) (node (lf 1333091880732508168) (lf 53332555767885) (lf 3375425) (lf 1333091880732508168)) (node (lf 105015777091751) (lf 62129454243881) (lf 10201653272) (lf 105015777091751))) (node (node (lf 9887797112474236461060) (lf 125907840344261) (lf 1859763) (lf 138550948364346)) (node (lf 1318945) (lf 14430134419) (lf 3162383) (lf 1318945)) (node (lf 1417261) (lf 69825364451415) (lf 3195211) (lf 1417261)) (node (lf 1531963) (lf 136904835899593) (lf 100065759117336) (lf 1531963))) (node (node (lf 14027202705) (lf 99135754527527676485877768) (lf 136904768684216) (lf 15302418532)) (node (lf 106113677910169) (lf 999917328870719638) (lf 3277083) (lf 106113677910169)) (node (lf 26941189365801) (lf 106390194929471084095471648) (lf 3375457) (lf 26941189365801)) (node (lf 138551351410844) (lf 139104396091627) (lf 126454307012636) (lf 138551351410844))) (node (node (lf 47832446984211) (lf 14027432133) (lf 1720445434923434046) (lf 15435874388)) (node (lf 1368103) (lf 136903762043033) (lf 3359023) (lf 1368103)) (node (lf 7084346957107568115856) (lf 1892455) (lf 3457393) (lf 7084346957107568115856)) (node (lf 140200686117039) (lf 69826572574823) (lf 11543412780) (lf 140200686117039))))))
set_option maxRecDepth 524288 in
private def p2484000 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10922b8c32306c60b0c14582290e6915a639a8131038515761d98458830701140c1455580e603fc153453f820a065229cc4c70ab9072e0c38203039514de004852a801b167c00645358b4614d2295c5ad0cb514762d7852a852b16cc28e42758b5209d2117c021045d094614a8250849b0a541264155852a0552124c28d0491091e1468246849308ac12442478456091a13ac5a704e9002e00582748013002413a400d8b86003229ac617001914ae32e800c8a3b197c006422f845e0032118c231001908ce119800c89c3147427044b98a3a12e2266c5870999140e2c6853e897b163425e40438b16010a0a7c52b029d0046295801089f314ac27c45018b1214d21e7c58f079d13fe2b4855489d715a429c44bf8b0212fa02ac58100a9139e2c0857e899716042b844c98b0214da261c593098503c62c980f080cb164c03243cf8aee0f3a0a7c503029d130e27f814e897f14040a740f189d603c2058c4e701610196265806480ab132402a4043897e010a259c4c30085004625980108e6b00543bc473387521d9235bc2ef0ead14f61738798882b128439a441384661ada1a1c4970e6d0aee0dc86e2854f0bf4399410f802e043a14cc28b054d08f6114823c80670a3c1a14013802600ca124c0190491091e00c8246810700540414241836e1b22116c2990a7900de11682408037006c01b429385260aea15cc2930571021e00e8086810b0074042411b803e046a208c2990821046600f8118858308c416043538532104a14bc29706a509461178250849b08bc126424f853210520aac22f049d04f60aa813c8dd70074375479f83fa089a3cec34906d51e6e125838c8f3301f416544c5898a010a387c10907ee0e0a28dc5930a35016e02d870e82e305e40b8804a86230c4418684928f2f101c248479585020a2421844e986820cfc37c40db8086036c25f858b09d11e4e20684908f2304241ff83868af3092c16e44c58af2131239dc4090e761e2a3c7c3b5081210ca3c6c30f061a0b5a207c2090416012a1e9c29f08490446088840f071d04f61e9813c8a5b161c296478b88120e323c4c39d048a096c164854f0a61154603e80cd059612be1ae84af0aa11e1e36984ee8f0b0f1423045438d7e0852135c54304d51e0e0db84608f030a8412f477f8ac60d8a3bec1e304221b343ba477b87860c04230477980f201d4000477785f211723bac07d032d1dce17a875689af162426b44dd88c61d4c34344b5896a1372260c4c100851dc60c786d501211bf603e86fd032d1dbe12283808edb148c289874889eb0edc22c44b1896213d2279c58909e51dae37883628ed30a7c1b145418a8209aa3b3c0cb04291d960b68031024e024427a858109b11d8e17880d701191d86191875f85de08e4161475d85fe11723abc0cd0ead1d6e1df84588eb30bcc3abc03101211d560da830308b91d4e231875188a618ba3a7c10503e2065226dc56909b51ade21b83750d6e11da254c4a909ad1d361d4829f04bd1d2e1b9824b075e0e42399c3b70e651d2608481948e8f0e6c08481208e8b0eb41c7474382120e84091474183d61264109473f8776116a2a7c5930a9d1cf620383df08590d161a282bd05ad05ce0b9804a8e7710dc248471788c61c5a0bac17d02ea012a39cc2b5009514f602d81530095128e251853d04d51cde1ff833909051cd60b782a508491cce12582db087a0e42076c3ff073e1ac2075c0eb008a03b2398c1f5032d14fe29f826a8e5f0814103804a8d570d2424944d188d211bc35544ab89a209ac25585428e5b0ce4240472b8406069a394c3c308b11c9e0eb862c8dff07fc100804a8adb1bfc2b6472588a6113434247238c56114c34147218e261c7e30f871d889e189238dc37306f9138e2c784e282ef05dc1f68434850f0a1c14284768e330c0c23047178812124238ac46308ed1c4e22884530cf9072e23781ca85b7092c16d471183fa12420fdc1fb03551c3e0a880b500951b8e182846089cb12d427244fd8b0213f2257c4af0ac513ee2c784fa8a930d8c37185488e1b0efc22f470b81f617f232dc65b00191c26158826689db15e427647078db2084a382c3ad08b11b460f186d08e071bb42af47018d9613ba37fc5930af51bf6046850f8a1e164c26946fb88020fe437cc04304d613042c6853e8def06940d480b9010d1bd61dd84588de70eb422d46cf83d61b3c10946f18a4e159e2b485668dc7163c2b046d988fe164636c85908a5314a43718480896f0b2c2a784b709a6023228cc4b50a311bbe19180d106b91bb62c985908dd702dc03480848dd3032c10d46e782da1b9610d85078a4212b62568507031d1b8e25a859c8dc30dcc1c746df8b2e144e2c485128dbb165c36dc5890aa11b662c9851e8a1b12d428646d788520db236ac5070b1e1352297c52f098f010c25584c68da7164c2b646d182c6042410886cf832a1b3628f86cb8b26143a364c3c508b512a62c48522894b029c052803d01360264000c001008612942c684c0894f000425484a68d8f114c33146c588a219a2361c66908a21862360c2bd05bd1afe25a85288d7b114c30c46bb80e6065a35cc58f0a911ade193832b04e91ad6022804704191ace2c7850681c7038c06e804a84e309c400646b182120e0a357c07d05d60b32040c08106760b2a192c29d064a0d8a356c1690425) (q (ReplayFast.packedGroup 6 0xc0430c803104c6189c1d6872084c7091413182db083a108c1ea829b08ee0db423e84dc85b70fdc1ff862f0ea61c4213ec30704e30efc390408b85c2186c30a82c505f20bf4311808b0c31098e122857b0afa153c28082c90a7e097a045c0cd064600c414f83630ad6159427284b509ce0294053808b084a108c0318099013a09f404183cd0955064e30885af02da183c16d851f0a46149437684f309ce064c3118263060200ec30c426b87e20f8c153426388b20dc41b5839505360ccc21283d508ee13740f3848083270b6c29284e70a4213ec28f86ed0a9e09c431081a30c32064c1a9862f0ea611dc39083bf08b60f54173861b0c2a16840b6820f07e60fc41f182a70612098c313839f083a109420a83f708020fe414e848f04d60ccc263842b80f60b2a131c5fd0c3a168c1b982630626110c0c5c18b031214d2131c373082e123c24983f702b6067c207842103020e4414d82630a6e01821a9c1e70e590b6e0b68213043607840f380d70c5e1d4c311849108ee124c1e88347054e0fc438e42a78c3a169a138c16d058a0a9c29185250a02139c138875308ee0b6c31182f908550b6e0d1857084e305b40f385830c4e160430c803105e60ea4138862305f20dc4382829b0c4a08e413042a78436084c06b81e103ce188c31787530d5509c60b680d703460862114c2a70845068e29184d70aa1045e1d6837304520bf4125874b071a007c0d18117022a0b6c1a982bf04e116d61c6839102b20d4a2d9c24b06e61d2c2d8c38d02b203cc08c45af88a616f223ec33308fa1b74164459582a610422c5c31b063e09aa2c1c1e7042616440f8453f866613f614d836c854f160c2b3836284530bf41db845e83e30ffc23f401180220706342816588a618b2099c2fd0eb5004600880d58c7a114c3084065876e0e3a008c0110e4500f601580d5012100ee01883a9024d0046114858d002200ec0fa84dd08ee0f5422985ab0cb219cc32381d50bfe075c2ec818f0a0a142427e8165007a059c34083e50e4100f60f981f10966050c0a0803d038204cc253873500c903c609980f08077013415384dd08ee07540eb83d508a6196433986870bfe176425685110e9219fc29f803b02ce162c340403b831e142427e8143028200ec01e81330e6a065a0b2c1650076050a215c42b08b10a9e22984ad0a2213542ca87750e921cc40ca84810cf219fc03980ff06660a9c33181d70bb21dcc33d82f906d516b6227864c809b114c32340118b1e184c30f85fd03ae174c02681930c320bcc00845718ae20a322d4c1d70ba5169e00580090a69167e25881268b2713e429d458f83aa184a2c6c5870b79162e1d9840908b6162610e8490845308a434184530c5608a611487250b12114c31e45898b16161c0c781e30a0a1acc36585210eea1d2412a82150426180430380d702da180c2c486088b17161c0ec818f03c6141435986cb0a421dd43a48767042a084c2ed85df01ae05b42ee85e10b130be42ae458788a6171a114c2290c5916061db857f85fa1162252c437091d08a625281d9045115c617e861884530644114442b872a0f541b8836b053610ac21286a906921a32252c6110b7a078c25285fd0c3e095428f85230d96135c3ba862105fa0be430c85510c4515a61d9845a8aa3035c3ac4547887a0b5a29bc039028512961078191015909a6365874884ab058c1094019819a0c8c17880190d6d09263a48701024108a6114862b0b7a187c30885d303c6032c3b3851f0a461b2c26b87750eb2186417e8620845318ac10780ad837a117204dc03105ea1d3202ac00b0a6d013602a861105c2178c2db86610cee013418082fd0d321a3c19180cd00fa023426984d504d21b2c27181f10492066202ac61105c2174c026830105fa188403e8623064603342a8808d06660ce426987530d961dd40f08054809b18b4170809b05c2188417c8623015a0334191809109a6135426c84d70d96138c35c84b10ac6029c161835d06c600ec114828f0c32168412a804d0e9e1292146c1930c3109a626984d50d96138c0ca853f0493029c080803b094908ae2a3855f05860d8c11a829b04d1064e3ad872082bf023c28787308247145c27f82cc8023004404dc07d0136134c04780ad8062186204dc07d0d96153c3ba87310a7a07843a9833300ab124c3174019853e135c3bf401188b20e5430c80310032033406080c90c460dc414d8011011e134c26c86cb09ce1cc43a9847707aa10ac31481670849004614d8031072a015400881f503261d4c23b83d5085618a40b38125084a13cc2be4055806213bc298804d04be0984115828d04761cd4082815f0249004600a80310d96146c29f87490492097c29d84f9009a015401e823b0021015630a861b0ad1006630c803108b20e5404884d309aa136426b86cb0a36138c35c84b10ac60064311832306c60d743af82c3014a0a8414f80ad045208ec04d809d009a015439880330ab6129c2d883bb0b69015619182c304520d8c145857103e215a2026c10102450066018809109b2132426986cb09ae0e541b8836b05360ccc12f857f00321cc43a9847708560a0c149804d00aa07cc0f88249016304240cc40558992097c00c8055013202c22bfc0310962005403c80550326048a02ac53f0e92132412f824902ca00ec02a4249851a14bc124457782d2) (ReplayFast.packedGroup 6 0x7e00f80210725011e0c0804703090a2e145842481df1264077422985e608a2130c3a304c10a461398758851f0a441fd4017851e0cd2000c017000101de00a807689d30a3c274454985e615220d1c4a1034516de24c85b6822706cc08947b585ca1f0a354c0210d51163e0d9879c86a7126c1a941c1893207021d5c3e5075514de29b858e8f5300843da4251804209420aac02102a91e0e1cf87a88ef3114c343475f87821e0a175c07d05d61d2a3abc29f073a096a39ac6d307091446254808c8247042409144ad895a144237bc61905d218822dac54f05990ec61d8873480e3074c038401d803a1bda1e8c373071a16d413783d10f5d0936010824c8e1705a438542e9873a0ffc1744549819a0c8c2a487608227044c22f42a1854203641b1426184720a7c130875e8e730fdc3bc468985a2123a00ec01d003e06a205bc1d30ba501a603480b68b97073c06a458383a6035209cc44f047a070c29681388a97191c0b485fe8893113422486248a8307fc205849087070e0c28e867b05d619e228ec2f105ce1a221c1c5c70b960b8c2e442fb89361cb205bc0b7010d04e62a0813909650b561a3846d0925006e00d80968227044c1dc854b071e0b5421f81a885d3091417483390ead08c624c8582810b09d4004800b046208bc28e834905be0b5c17d8084831b002c0048275031a08ca0a5c463020a1c5c0ba81ff0e7105260a5814907051e2e1f681da87570eac38d47398f1e041439c4759861a0c443ac848e857f0d2424741058812123c05e84908143028418b410185f2130422c83b907920552047c4d3011d000608281010001048e03e82ed0245055e1a482d705ba10e415f80850172124a08cc4090e761e2c1c9837902ae0462381c4810e060d723e1c07d0f851f161e0845e86430c841ac47a1875a1e8219ac33b066a1be232ec3330cb91f0e12282cc8f8306cc36447bf8366100e1e0845a87f7100c1fd86f88a970ee41c942618a9609823dec2fd0792117a12fc39d048a097a3ddc3ff07011d3e1e1874e8f730a7c1b047b78b2e1cb23dac25105fa05523d9c37304de1ec61f187af806e0df23d6c16f04351eae10c86e908411ea60b681208f4f07ac0ca47a58da60e02127c3bb06fa09fc21a842d02a6093a3d1c3c30afd0b2e2a782ca8f430dcc2d8c5b107211e761dc845a8adb15b421146cd8d9a065a3ccc48f09220ccc0f083610eff1bc410c47798666123a3b3c3050eb51d9614f83a9084510761ed841c8adb15b41c0475983fe10423abc3810ae613fc164426982c609a23a0c16d03d61db43a0427d82ce09f23a7c30108b11d3623184428e9703340464677848a19da3a3c43706f91d0e27f85728e6f148c108403b82da00ea32ec65d091d048e12281228e6b0dcc1c846fb89ba16ba374c4e70a491b760ab815909211ace3ba86050a7905ce0bd81728d5311641d983c302a91a660d7845c8a5f07ac0cb44c185f20d2416b82dd08720afc3bb86ab036602e404244bd81960bcc39940ab814a029c0558041097a1302123c3830702041c297824680f70094048407780f601dc00042698e8e09a4277468f8a2e13fc1654677874204241c285750a321d22330c49308720b5a2b1c4d70ac5197e1d0824504be0a6c216865d87ee0e0232dc0310e85185e17c84588c13032c3ac460785f21e72091c1230331181627f85168a9713242a540c182da1ba204cc09901820292212c425083a0a9414e86fa8c0718641db86268c0307d40f9c7490dbe07c203cc07903e5178e203846b091d13b61a484ec83db05840f6821281a705ac069821a8bc307f40d344ed85ee0daa0f9c1f3032d004600884ed0bbb111c30f45c383aa17fa2dbc1e70b6705b410940558cea01522d7c3e508ed032601580c90121169e31483e50c4914de1f685368b1f18241f286048afb07e40fb84c08ae3034410a456583ce09522a8c31b06b90a2e1458291084514fe13c8277058514de1f9869c846708c41198442875f0ebc2d944ed888a0042185c5d3018b07642fe40af818a02bc0464011802214d2087c4530bc903be0f182150a3e1b2c28d86ed0e6206540e181c50382120423f807500f20534077830b013e043c27684de8a6b1794278c4530bdd07060f381f0802300440e041a382da035c0d1821a84530334191829f0451022e180875a80230044391406f80460242008c0110116171c31a806f0c8e131c0d784f10a03100434044f18c3e1c840ea85ff02ce0efc331827d894600ea07cc1d70bb101be31e85c704fa1a0439083bb07ca11dc21b846508ce0df40378675028a03e421a852b04fe002213ec61f0e4205b413e84590e0a1d6c1ca867f0cc6160c01d84dd0d0e12c427984770a4a15f41ea8213083a07841fb849084fb05b4251803b0cc60c0413e867a894712b427841438bb2050606586e48117114c045403f8286050401f8137094612ea037c0fd000e01ba263c1af08b512ae018847d874e049a13ec0d70dc907be0f681ef0965022e008808b0c22183c314827d0c2610560d784018e7e1c821e6c62105f2188a13ec62904fa0b6e1dd872084fb18a439083e508ee10dc232846709ba0df415381e704fe10b421a83f702ba1c1a131c3230d6e13540c9c6b90ebd022e00885af0326183c30986110b1e06bc2fe845d08b6059c170839503ae174c045862104fa))) (q (ReplayFast.packedGroup 6 0xffc0b68339067a126c10c87d10a3e0a7c15286d3048d064e0c982398ba6114c2ec4193832600bc01481938a6a07ac24d86530002064c0e980d504721674240835308fe0ccc33c825b0d020b6616d845884b7180433f83f703d616dc28f87210d9607e416c423983d61afc28c87490cfe15742db86808327194c29a849b000206c42b2845303a603540c981eb0b5a1d242cb41938672188406a849b087a16b424d860103d61cc4039833305ba090c3138579082e1edc0b686190c4a0bbc14f823904b614ec29986bf03260d5c10c443d81aa126c3008333087a16942d6c6cb0a3e20722d2c0d503d60b6406283f70db2095221ec3af0c4d0b66398875900e603fc16e82d902aa10f43a245658a6a07ac24d81d301aa12042ce86bf0aca114c06245978c4e1574314457d849a1e8229ac1b10c6a06c40fb451382121d621c2c339104d07e636586bb0af1036e228867c8003182c000881a80ff1d0c1c240018a6a00040d8865305fe0b8403f80db03d607e206dc49b01b619e4127c7cf0ae1036e068849b0646114c38183390c4101fe3cb830505fe17542ed85d703d619dc2ef87a10e41000630586530f2e0c1417f809505c200042f485ef1016112c03f85fa8003194c18281b1012a000417f86310f2e022432186490c8e1694320864501460b842d6864f01b6165a000c001010300a4017c7250c3d00a62298590800307e43cb830505fe07ac170857d0cb219cc33c86630cee19fc2b483d10d021edc0b6824f09e6144c36d8127010200bc01480008afb07ac24d81d303b2035440383530b3a1afc12a847b88a617f2202c56907a107e631a81f788a6183a06dc1f703f20ce4084824507420b242a9854f0992132c2af8781070e036c2be847b080a20622cbc2450e921814164407f8bd617c42fb824505921b6c2cb83530b0500060ca819700fe000222fc7f508bd1f163e287209053164430f47878f0e0e1a413c2e30ddd2096224862c8d3f1144226869e836306c43298823836a1172410c16d04610c5618a82c0903f141c12a45298a5215c240ec5650189033e30883530c41030e0f680c3042a033c10d455183a217f219bc3370aa120463bc862e8f77114c31144b3873a1eea0d8c653096606c4408481b809a184a40bc62708a619fa408c80508b5201e2298620900b0f0439044af8936188430c861f0ba60ce425747238dee18a2372c4530a551a5e22386968ca719442eec6830bba19462228722895f09140688323095e0b22259c81102d612cc32981b505fe0c1432486470ca2113c39f864c896712cc305c80d0c4512ce0b58811096618ac3178627036a0bfc18286f7080218a22c8c44b0c5912ce392877909e2126c0b584b308a61764068868305fe19e440285ff03a203541a985910fad12ce24d816b0966114c33c81d301aa0d4c2ce86bf0c1606d4403873f0e2512ce372816b888a1772067c16b03dd030e06180cf096520464088817088a187a40cc35d04f20c6c28142c986720b2240bc447102120561428812818f031c1ae4813806e0eaa408c7230f2e0c140da880f8ad20f4439045ad8c8e15a41e885ac901b114c33d480b8bde15a41e8844f0be90f461d683d09013114c33c480786a6167435f85b708a61a0208ac11501f92016068849b06f11b9617f872286f3058c372411586f204523ffc00b0ffd1e3e15a878e8f2711ac3c94803891e0b441c6480188da0d3424747ff8012003214ac00900160a523fec3f70fed1fee23184908ff310b402f842e822b04541c847f782da1d923fac3b907920552305c1d303b203542b2860a8fe7080c0c381ac85ef0bdc1b747ef86561fba3f8c00b01f91fbe1f88714857f102415f472b830e1caa1dac409076a10b23f6c46f030e110a39dc2f90e751fae207849309220d44205804a8fd319ec19685d88ed312843b447e586321f92360c34d0d811f9e10e84928fcb0f5438a47e388c6123a3f0c1690fb91f7e0cf83908fbb035c250821a874f1a142ff81d90bb10e6e09483b087330e6c2f583990bed0e6e1d3839b0cd51cee1a482d68c3b1cec204819f07250d7e18c835e810b1874042418d8c3a06320a5c61d029505ce30e817280131874004400b8c3a002a02dc61d00b5103e30e840e8e5f187439746ff8c3a1bfa0b8c61d02e105d630e817488271874209404b8c3a012a071c61d01c51f6e17882f30ccd1f6617e83c308c1183633c844f0d1514de1dd8616899b14dc30683e90d4d0fee33f86790cc60fec31a427986ba09e41b04083899a020a3ebc1e704291f5619c868e8fa31f4410c47d3836e100a3d6c0d90f591b9e12282c88ceb0344373461d8c3a114c33a47d18dd2108a3e7c59105f51f360dc875c8f9710f416f47c986020be412647c78772117a3e1c4530c511a8e365819a8d3b18a40b685e48d3717cc0b686948cab05b43d546518c961944321865505d2193a2fcc62903e2189a1cbc3970bf21a6c1cf869c8bf30e6c1d286a2872f17d42fc83970bed1ede3db83a5075219a23dbc69d074e19b23cbc2ff060a09323c0c02f0f011d660fa81948e6f1dcc36ac6d5031d143e2198283085d14362358796899f14340c74425898a133c04143fb822e19f219ac50f032d0a46279873684c307840f1849308de0352127c4990f6d06161f3824e83030bbc130411388da0a42010c3b90225) (q (ReplayFast.packedGroup 6 0xdc180877b025e02aa08fc0c10e420f0400985910c2e1efc310817b05ce18a4307849903d601f40a680d5023e07020bdc3c102761c642de416f860213d20a6c1d30aa2174c0b4806f819601ba09dc1bb0b7900d61dd83e506061aa408a82b1006903060878013018204de0458720806b099c2168435006a05140a9817e8183114c09b8013005211e43908619022a045c314869d0c4e126411880c1016e035209bc453026d04561dd83e50a6e104c126837d006e09bc1558185086a15f40a28114826f04dc00985bd06061bd438e413788a604da08bc1170e0904de00981370e3a04ec0a1c57d05f21c1209dc6290c1e1d04313413780261d542de412784de061208fc6df0e61045e3e483d081df00c409240d38f0e0492067c44b0d4d030630484a9018103261958476818f05a420e40c3877a0f94209837c81570f1c384409f85ca1b9a041c2e5048a0b343a18386802711e410780210026164200ac015084901e61dd862480df144410c405f82de0a943b5821880a704ec1e7401380a60084311805f0bca194c00981e103d6079c30780d50366061c0e886c9034e17f4314807302d21d8c25487dc8027179406b849b00f2174c009862903e601ba009c32301ae0bc420b82150a42148c29384e30d72135c2b380a700260b0a03cc5e501ae126c05181d3018a035403c862902d21f8407782310a3e183c31386ed08fe093c067407981aa035c178849b0c3618542d082150f82147c293860f0d96146c376856700f21cc43ac807508fe033c19b81c5038605343d1809f026e186426f84e10b160a84262406f8646035c178849b066e0e140638363053a1da431082a50c320bf41e4808309a601bc1154083893618542d086ed051d004e007801280bf014c010862301ae0bc424d861b0b42047432980ab0d3a18a410d81a30a3e148429185270c321bb427184d70ace030c0e985d3064603241c2876300be029406381eb03de018c04140c38c3218a424d80d5019e079c0f882fd08fe17e4240860307ee092c3cd83330a8d02ae06b82f10936186c2d081170ba60c8c055860900f618643d18621070a15ac2b0844f0d7e139435c80c3014e0b0c296827b047902ae26a84d709c61ae429180a70586086c10a81ed01a6003c13d81630155045e24d81d3018a03540b181e704aa147c29186ed09e611fc06783f70f461864018812708fa047c1ca83a10c4a03fc370862680bf008431180d705e21c841298629023a188c24d861b0b421c0c19c82470c42189c08b83ae80a7008400085bc80270bc416183630122014c29f82570532004c25c85448043013439286530002114c2e3867b01ae126c0108681028603540f387d70a3e149c37685670e5a11fc33c83f70e420eec1f2813308b210b421782e10536017c1b182b9063209fc3a385ae828719ec24d80d708d2074c2ec81d10bfe0de42f783c50f8218d40f585710a3e1c8437682fb08fe0f942d7867907ee10b4140857f085e05ec15c402188a619ec24d80010b8e035c329814301aa079c3eb851f0dda11fc1fb802103b6096c39080fb0bdd008633d849b03ce171c06b87d70a3e1bb40e080a303b200842ff4143893607440e9854b0285096e33d80d709361f5c28f86ed038219fc39686790a4613cc365803b063e096c331431f8cf6035c24d87d70a3e1bb40e0852309e6105c18f419780fa065a123c39f048d00860108635067a047407740218cf6126c3f0851f0dda1cb433c867f0a4613cc20b8191004217bc18fc03b063d0cf640f85ee863f19ec22882fb07f50b8e2d7881507550a7618f829d06c50b2619783290ffd093e1fb802080030004317877900030004311880d00030004127861e800300042c8824f8e4a000600082e105c5000629a82c90c8e000432981bb049e1e1434087c70cfe117c1ff864703d6126c19e85d90ae2147c36586ed0a5e120c1a1807306660b7433c433d8c8e074c0ec80d50a9608c2127c2ff060a19e433181eb09360cf412785d8867b0ce424d81d303b203542ff83530b3a166c35f84ff0d5a1a042b486e70cfd0b8e000833d0ca50b262948653000206ec16482e305de114c25742c98002194c164833d08a606ec25642c98002194c19e81bb05fe0c143cb84530936174c3108619018a074c067859b0b3213fc27382c9048a189c20285690c4a18a41d183db053e15da257c6210f7a1862256c0a305fe0c143cb84af101e189a19ec1bb0f89031e19e80c6887b05a43bf876883631bc4413419388a618d2000c1930c4606c40c986370c9617cc0f580010a8610f424c86950aba12b4349443d8a86064c32585f3036218dc000853b0d26157434d81eb0d9e1c1c22880ff07ee10f4348454383261a5a29dc1eb095b12b43a443af8c4e0ebc30c452988a6184a0c9c1930a52184a299c4cb0d6114a60c9804c832f1f540cb443d875a1b821abc44b0bf50a3e147847e8327064c2f2819309e1096e29785550f4d07ce2a1856a8327194c000819303e614d20fcc44d0c3d07ce12d8333067207cc33c861f093607ac2b8852509ce147c365852f0e921e9c22880730cfe03fc33e85790aba0eb41b986630d021ff41c741f384b60ce419980d10646114c16c81f303d6126c31386210b2e1a7410c851f0a4e07e42b3861905b70bbc3b441f383d6126c0f9862884b707ac24d8528848f) (ReplayFast.packedGroup 6 0x8ac3148169065a1c542d1806d01c6084405f8607020608242078129049a113c312826b07c60d1c3f184110de60eb41b987de81c70314115862902d20cb438a83d50b461494273812f0bca049c071826b0e39038e196834705aa1f8c10483f701c613f420f422b865a1c542d181e507be0a9c1a382310fc5031e01485d303a60cb438a817b018a1d4c123841702d208ac308860f0b4601b41078089018e029431086b30efa0ccc05f849306da1ad412bc2830525091e1968715089e169a118c40b0852038c1b641cb816a08320c3c3b30c3a116a09ec77705f20d2439d82dd08720684355410185620d2417b40d98aba0ecc2048393071e0b4425240358eee0be401a81bc818f1ddc08081bc814b0c0422c845d079206f203cc51f0a9e114c30c86270f6a1882027c55d076610243448118802b12d404880cb096a13940a680a5014e013c00a406d80da05ec3a8406d88a601e2034c4930ff601b403480bb03a2072c0438007027901b624987fb030e1cac3f981b3018e074406c813d071601b20f5c28707e21c6a0abc08905c20bc4179845d08b206f41e487f50cca045433340b783c6160a016c7b9005a02da094c30105660dc205bc539006501e632980790b2202dc307817b0ea60b9c16281e10112124c19981570c46035c0bc81eb0ba606c40948073096d06c6314869d094206c43ee412980f2164404482c5016e183c0ab817903c205ec3a9812883d701e42c88089058a02dc307815702f2179431180d703c205ec0f58231094205b410d852309ae1d8a118c7fb0c52101c0f282a7065207b637d872083d7028c03c859101120b1405b860f02ae05e42f2862301ae07840bd875309260ccc30a861b05ce07ac250816d04361484291852709f6135c2b3807b04f20d741b0831906360a940e984770c2203141ea803e83d701cc0f082c50c5204a638b812883cb0fac197871482f306cc22d845d07920c1a0abc0790b2207840bd875309260ccc17381030ba6032c25b859103c20b540ab8793054e1fbc38e415780f216440f080b70c1e05ec3a982c500e604bc094c18b01b3124c06c81ac820705ec3a982d5065a11dc1358720816f01e42c881e103c6184403e817b0ea60b9c24983330a7a155c25a814d016d03de13a810281b31b7408d80c7800e03dc2218313058101e622581e102f601e4178862d0ea6055a03cc6210ca607840bd85910ea61aac094862300f2128406b81e30c1e186c0f287fb09260fdc19980c70ba60c8c377856b0d7e12d427281ed01b1031e2508417025e179434e81a30fba186429281330b02139c3128397018e0312097c7bf0e3901e60f0817b0ea61aac31181e30c1e168c0df820f0c521fac2498491069a101c1538653055e0fac02285a30f46045c38a86190bca0cbc2e981db04c601e408f40d981b20532081c009046103c608180f08253112c0f08129025e0bc40abc6210d56188a097c12f089604a4310861103c2112c31686ab0c461284249833303a615442e987e10de21bba097c1e1089604bc0ab81790c51079e19180a482f3112c09481e10c42184432887a309221f0431686230c3210242f280310c4e0e840e985510ba6058c35b859f09b1055e31481e1089604bc094820f0c42194406a87a3092612441a683510816101c044862d0b46188c30c82a700960fac15781d3022e174c2f281bd04c61cfc312412f82521aac310412988c611bc31f411f855e05e408f406d839601b43f6406780ce0b02093c3a9074a18640458624822f05cc1e28434822b0be40ab40d9802a0292061c01301b21a0a031c3c90afd004e0098479041e091a009c01301161c4c03140c180620a3a009c0130ca500de1e28458806b0ee422c402180fa08ca009c115041e00d40098021100a185a01ac11503ce030401a8479041e093400980210cf21c8413380fb0eea17fc365851f025e07ac06183e50d92104c09480370762049a08ac2990e4204540608035041e095c06a81170a6e0a8208bc20f022e0a860098020822f11e408b801305421a0208ac0c1006a1c8412b80d50532083c009802108f2045423c8013049a07ac1e882a1904219fa14cc0130bdd008623c80210c3d0a4606d861e851f058c148847c83d7004c34041e783d61c840f3801304cf1efc31a41e7806a03040f380d50e42095e0098479041e17bc30f8021022a074c0e886810bb217fc24c825684b718d43e0868084af058c0a0425185be1bac18b41df841e077a127c24b0bee0ea4335424b873a0e7c2f542478042018a060c7250181047e1f78434818305ec30f40638026187a01ac653041e11e4031823d0182000400982470c6a1c8422686850e0a19fc01a83c1023d00d623c820f0bde00d43a08680848f11e4107875500010306060861e847b0c0c00040a9899e15d2031c0130b8d00560548063002908ce19a814c80db01b418a4231801608ca10bc32301a2085c37882da8457111431540d988a6030202fc0d900bd0866250843c80bf128402f41ef89421fda0f6c4a10f59071624f85b283870eb43d941c186f613320c2c7c90d5105ee0098650829b032c04640c1802618aa055c12d0869004e229801301821c8405586270de61c143e4839a8157114c055412f89321ab208fc1bb0e3102ae1bf80c10e420dec0098479023e105c29b82510b22169c0618413024e)))) (q (q (ReplayFast.packedGroup 6 0x54044800f003e1944036851d089605940bc817b0ea61eec31086270c5217940d8869d09420e7c199821100de123c28f82c707ee1e9200ac0350f76114c32880150786094c01a801f0112003c225803f06461f0428e817b019601b42d0861b0c2a1794316875300d2035401082110a3e1484291851b09c61ae426b81e7014e0264161803d00f6027413d81388043168c0ae81630bfa0fb423b842f086a101c14082b5054e103c1884015806a0224328800f060e0b62007c01f006a194401f800f0b1e00540218581015500561d981870aba0364204845b05a2067c24a400f803e194401f800f002a0084021c029008304cc390402986460bc4065806d00520402010c32305e2032c0d987bd004200a629384530ace022c3144021819601b410a84a10f85005601a87ba801f007c0c880350ca200fc065806d0f821e8c3ed87bb0896059400782110a46114c26b86190c121792007c3230196005427186b908a6029c16185a10c361794028800f04f6058c0b080410bfa12ec0e88042802b1e8c35e84d5029a01cc2b0856f02ba0c8c3d18155058a05ec06586090bda17dc01080290bea1d841cc801480531bec1f2843505360a041ad87af06661f2a010c5ed0646032c1ca83bb0bea00543b0401f806a05ec328803f0196028c036820f0112008405680290f761d4c00f87c309420854291845309ae1884175860e803f0ecc2ae84090ad21c5c0828307003e06f40b9878f085e1cbc3c540ad804200d40bd8651007e032c036820f01120b14014875302ae02b402787bb06461f0c25082150a4e114c2b3808b8ed21862027c3b30aba03642048569009e04ac40088030a1e10fc1bb80f6804300d401f8021011600d4328803f041e022405687bb0d7a0c8c065806d0f8612840f982da8157199c2f984bd0d29022e0458035007e00860fb851d00da0084403408b8ca200d401f820f01121e8c04581bd0e7e1b0c22985e50c46098c312408b88a6022a00ac149002a1532045c17b0ca21e8c01483c50d92055401a87db007e028c307808b0e3a01e637d80790661022e036834d057a030416f407987ca0a0405540358ca200d417082f300f205bc382844f0cd101e6328803505c2117417382f300f206cc06e81850e9e04f433240798ca200d4170845d08b20b9c179820f011206f41e487f5022a199201ac65102f600fc01a80790b1e05bc04580c7058a033c12687530e4205bc0e183730de60eb43f78391033e067416a80f6818f194403c80350052031c306813d06920322063c70505f2201a045c185030d01e639080c700f2194401f808b021e1af425e87c2819f0d5c08184bd019d031e01a865101731efc39040798e4219443a78079006a0eec06383e50fde02e2063c65107761f0401f810f018e040e2258670818f105c065806d0c1200c426984d909ae1b4c26485230422058c22586a50382197a03cc0350ca201e406380dd826e194401f8155027a19942f884bd0d19031e01a865103661ddc4034079806a19440c2813d100d00d6328803f041e02240528079006a093440380c702861c82063c1f700da01f4390814d0762134c07f86a280f302241078651014a031c01f80cb02aa045406e80790c66179c399863a80f301b403c810188a61a7410840dd83ee032c036807908a61c84108870b0c51032630b83890fc5031e0bd80290ea619443a780c70e420f941dd80b988261eba021c0d50132010a042c6ab06921f8c0ad85e3057e031c04281cb041a040405c815505be110415e80f6810b031c1a485e30d560b141038085064e0af40e48316818f0fac06440c58da61ac2060c073046501a61018068816b1fbc1f1818c807f114c01f4065865a1c540e981e507be01940c680dd068e0b54106840b0fc5017e355834900be02d43f1815b04190196196871503a607941ef818d068e1b5c3f1405f8d560d2427686b50fc60db42148256807f18542d085d302f600a43a9806d0112031c31180d705e2043406084a1042a147c2938567053a194c01f8319065e0ca402f835d054e0ccc1e5848f09260fdc2068203018a189c3088169020618840bc80170bca04c408384c2807f031c31182f1021a030403680d70942085429186530a4e159c14e84d70ba605ec014875301121c540e980c50c22040c31081790bca068c03d86190e4205a41ea80d70942085429284e70a4213ec28f854f0c2a168430d826b077e0c2422d81270c4e0dcc03283f70caa0a9401f40658922067c0324127873e0a2c19d842a8207113c31287bf026617940d1861881830434063862305e2035c2e9817b00521d4c036862903ca194c3e0830b0bca058c10885270ace040c18c8329054e101c2f184910666082c1ad829705361e8c39e861907760304312410d818e188c17880d70c2a16842e9817b00521d4c036820f0112183c222862b024e128410a851f0a4a149c36584e70ace0a740948319065e0ca402f876906ba0a9c30c8333079602b42478621081a01f400b8627021a066a094c4a10c1e035c10780890e2a074c06283d50c2205a43be8621015a186414f842107ee1e62056c2fd00c602b2093c0290ba618a40f280c702f61d4c10781d302060ca423a818d080e178c24880bd0d6a083414b81510f460ae4218410382f607b431440e3857a0d3412840c78ba600a40638653018a) (q (ReplayFast.packedGroup 6 0x11220d9c4930bc6123c0968055085203a414481c8805b0594016818700ea1cfc3e986f5029a18d40dc85ef02de05c40cfc5c7007f00fc331416588c605941f583df00aa05e40c387e708b505e60bc868508c6059421383eb07be123c0c3805482f30eec224416588c61c540bc81b300aa101c2f18491033e087c218415f839206cc34283e9089104f61f783e100a904de0c28492821f05bc0b8824c81a70044087405980b2072a04dc5930135013625083d2802705bc3ad401189ba194c22a801300221f4c02682028023194c22a84dd0026004430f85ef0c8e034c0e180b481a711cc329845509ba004c323846508ce015409e8663086e0df422d827f037207542e385ff044609f421a86808023194c22a84dd0026206c0ea8010803b05cc22e401188d2194c06a845509ba004c239846708ca10ec21b8471000e1fc409e84530c32184c2fe85e503ae174c00e837d08b61164263828504fe06e4170860f0b7a08941118031002210d40af862900fa125c1e6401d88aa004c3098619072a0eec05a862902ce00742de81b90f9a11743918172803b0ffc22a80130c26022401882070c1e06bc00e8137092e08a200ec621003a091407f80d2827b194c2398437027901de0b2807681fb059437c4007800e03f2103c1f502120922101c6130fa618aa0c1c0490305070e0e185ef04060eec1df86810cc609f42e141c38b8e070c101c4470d05070e26e83bb077e06e43e686810cc6117433c82e902e501760e1805d038107de0c285e282cb059430d41f38942085a0f6c1af0f3d07ae1aa833083d30d5418341e786aa0ae20efc355052d072e1b7860a83930db430541c386d6182a0e0c3690c150396072860a81d303a430540e181c2182a0d9c3270c15039e073860a83630ab430541a3856e182a0cfc3670c1506761a5860a830f0d1c30541858692182a0bdc2ab0c1505e6195860a82eb0d9430541738606182a0b8c2f90c1505be180860a82cb114c33940f78a961a02075c0f701d5043605080b5098e04320b0c2ed04bd0576182870c82af02842214155823a00820a6c0a5091d04be248848f085e1fe405e812f02a204cc106414b87c61c520a4c1670241050e05080c1010a02d43cb81b50376043209ec23f077e0df206cc1b701b104e608487490a2a12c43c141378eee188a08bc57309fe1b9a001c003022d04d600187ea819f000c067405b8006016a099c003081d04be001872e825b000c37f412b800605c2094c0030459049e00181748097000c02540f381e602ba08dc1b50eb90466007852a811b0dfc046411586fe1652089c569102d04460f58816821f0b8c40b410d8b62205a085c57d102d04163d088168207204c40b4101876a205a07bc61d102d03be1bf811281db0dfc3d440eb8232205a06ec1c3102d03663ce881681af041440b40cf8296205a065c581102d03262ae8816818f044440b40c18e0a205a05cc40d102d02de1c48816816b0eb440b40af86fe046a056c37f082102ae1c78816814f0e3440b40a58812205a050c373102d02761bf815481330ecc40b40858de6205a002c1e30eda0212001c5a3000a000c3724039807213a2048c46303fa124a046c3950dc6093a045c4a10ce902160f181c480f706ec201403782da00da03cc16d0fb901460dc805080eb0eec263406f836e1cfa036c2fd08b90196182872880c703343b84001857a0b5c1a2834d000101860dc850080bf017c39f867c80bf114430f405187861b8a027c2cf0499011e03e82eb09a61b2c0cc4043874203ba01fc1230cf100e61fc8380806f034410d403381861a1c00785d0805b09b413983f480531b4c076402783c61d22010c0270042003c30f845101f619f2011c6b506210086007802900460084013c00f0bdd008601480330042009c065800f041e022431a8679005a0bb41c180a50cc500b603e803e804f11e4007808900c6198c33985ab0cb217fc31a80270cf6185c3fa84c0804300840164033807200a4010802d001e18d401980cb001e1a0433c803700fa0b8401fc6fd011a09842698333059500ce107800f00660d5403184630d02198c1e2845b006e013c17a87a90e4211e401a8079061e0c4418682df03c20302019c4630d02021433d402d801e1762013c7e10a46135c17585270ace149425080cb05ea1da4192831d09420bd43dc816901220234057802d004e01d401981e90ab615642538503021604d41fe84be807b1b54175403983be008600780210052008e05c85ee8043003c2ff8021001e18d2010c00f004600a42f7861f007202dc06d80d708c6003c10783c108b20b8401e86810942152c010807d0cf2018c331829f04321e6418c83f708ee0f543d5403d88060f0423185af03ca0f941948055080e04b42174039801e187c23180a3041e02243f4867b08ee074c03280a500be035434086790a961df405f84510cfa1fbc05a834705aa0db435a8292806b118c2d74029801e1a0a011c00f005d00863668214803f0d3c050400f82f6003c3a840158dd2084a007c17b0ca200fc06580a300da083c044803501d6007c007851d002a112c0b2875302f21eec191802908a6168c310862903621a7401084a1066608441db84930a42148c293840f09c61ae426b8567014e0b0c0488363007208d439080230536018438d83f3008d008601f80cb006a) (ReplayFast.packedGroup 6 0x65c0b986210c3e20a4231872100f6179434e805d0093118c2bd80490fca0132035c619060a0a32024c29f0942157c2bd83590e7207ba00bc61f002e118c2c840178c3e164402185bd03721c8404287cd0c42057430c845d02e60b8401a86290fa602342f2861f03aa04f4024823700d618a40b382450c2a168402e85310af61e0400b8711091e183c199810900fe027a00bc245053e0fdc056841f0702051c1eb8573002e13fc04f406b84de09cc0a581d703d50176122854f0da6197404f4049848a0a7c3c48757066614c424780910da60fdc023c6b10c1d010e30f871d032a010c14680470c42017434c845d036e179430780c10cb613bc27b86cb01360124199866080930654021828d0092187c22e81b70bca00d4314829f05ea136c2b386b70ba6075c0d9862c80bb010c146819508ba1164129809d018202dc2c48463104901260ca80470c4206140248493025a010c07481cb00ba0a040fe848f0112116422e81b70bca070c05b80b9019e0a9a024c0470c420614021828d04a6065421c846b08da116422e80af054e027405b8495025a08840d881ca808f010c0ca828d0d32183c22e81b70bca048c060871e8087065401a80430c3e011c30781af0e3e02140898175030e112c316826b0e29011e02181710c4205bc30c81950e3e06443e9810b0bc9010e021861905fa187c31080470c060124307806d04861abc2ab84b50c1e0654175806a80db065405387208093131c0ca40478086186417e8195012a188430f8195011200d42f280ab0092183c084804700d7174c2258726809306bc0fe8113090e01240ef8273015a1b740fd81a500d6021a024c1fd009202ec03685e08157188430f8721032a179404483bf098e183c03e81090332145c27f817908960ccc3f1862c808700d4314819f0c4a065402187d30bca059c09e81d51051029e3e9810c8087065402185e5012b1f4c3904043812a010c3128031006a18a41d48195014e18b430f81650b51029e1ec80da812b010c312858509f212aa021c043032a187c04a8590813707840fe87490c1d02562c284b503ae1adc2e94043806a18a41d48195053e094c170861f00860fdc3b2841f093a0f54316871508c6075c18c85d3019a025407781eb04de02b40ff849306660d6c2b186b6812b028405a81110f5d010e01880350c520ea402180ab012a03fc121809b0249010e0ca808904a607a430f80350c520a7c17080a70c1e042402184ef09ee1b2c2b3874903c21fec24a862d066606ce24e8320814f06bc388811308760b4c2f04095814202d40534035806a1bd438f4035836600d404a85bc832b0654309419785fe065a01ac19d0069070e0d7860f051a094c2de809d02461884057818508721f9a01ac61f0c5a113c23184170c4a169c1dd86f5006a187c0078613043a088c0eb8493062210d40ba828103d506ce30f873f0e39068e177861e802b128438a83d5002a01320cfc44f0c3d0676225861e832f16f40cac00f0c3d06260f181388303074409e411f823e04f20a8c40b08660544248417d8a6614520bcc5bd0a7a187a093c1d5027902f620380bd0bc5029606b80a5085e049c09740bd892202f40ef41578022055a0b5c39f0f21059619181808217047416282530246042a0afc1b90e7d04f623d85fe822707f42498495087611ac0568159034903960b9882281c30394070804a81f307342e940e3839e18b206dc49d07a502ae05a80a10155033e236878d01c502be0c2817105ad018609f81da80bf043c082403f82d6030a016c05f036e17bc0d78635015e04240dc85c7005a1a1c01f80cf05c2018417e8679067201f4347819880c3198c02f803f015e06bc31a81b70bde06e42e3802d0d0e196c02884f703ea136c31e877300c100fe057805f036e17bc0d786350372171c067816f02e200fa067c61f0dea036a057c61f015e114433e87250dea05bc06940af8c3e1c9406482e100be06bc31a802d0d0e02bc0fa81b90b8e033c33180cb032e19e2067c05f036e17bc0dc85c70062057a030c1cd0bb1017e089805f082e0182057c63d0c3e11340e7868480db06ac0c480ae80bf017c2e3861f00da17bc06786350212063c28285090d9612c40cc865b00fa198c3ec8678819f187c03a80da80db187c0168687082e096c0fa863d039e1c9202fc05f048217ba02fc5c7005a1a1c02f83c300da131c23086790c6a0b840b783390e9201f4347405f8cc6187c02f85d903ae1c9202fc5c70062187c02f867908ba0b84031817080bf048c20a863480a3042432d8701032900b630f805f048217bc0b286630e4a01442e3813d005a1e8c06784c70cf218d403e81090332145c26d82eb01f105960db85ef0372171c30f8031005a0bd4392815f8c3e06e42e3806301f104f61dd8290805b05e409e802d08da11ac02a817b048217bc263845b08b210b431a81b902de05c40cf80a4827b00b4236846b00aa0f9c148402d8a8205f40168187027a17fc0bc8164805b15040be8493091e06cc0968429005a03a40af417d882e0674249814d025a08040fe806102fa03a40d186350b8e10d40e58003078605c401f85ee833b06740c28127009619e407481a303da10c421a80030c6a029424683c30bde089c33181b90246171a0b2c541027e0594342802d03660674093804b034610cc203805507ce))) (q (ReplayFast.packedGroup 6 0xf740044097810e0234028881b0002019c02d81710072100422b8005099e15d404783f7025e0f9c048c4510019023e1d0876e80b7100422b8051010e047400081bd011a016c0998005103611ac236848908a200243fc83e700190236043811d08020264064810f01d5016e002805b08c6023437a869e811b014440d80010a1a11b4004817b087610dc0418401010e04740de8457001a0f9c1be8435085a0a140a980f3090e07240d680b30251016e0418001000a0144249805b02ea00342d7872480cf1714007866280b7000402886f50019000600284510002021c0b980c9011a0e8437a8401036a18e4084805b026e1244249868b07ee0ccc12283870ae613fc04f867c80b700140b986f508c61a7a000c08d02e6032437a8401036a021c002800108d611b4245848908a20a540bd80970382016c3ca4001810e00140288401036a05cc37a80c9011a078404e800100ce11440fb808e80030784000809080cf05cc37a800500ce05ec228829480cf02340b980c90dea10040da8087000a014440d8097017e038402d815b040a10c406a818d08a2019c3688638812f07840e5818501231144047c68b0cee18e2046c1730dea1b1400240878802014440d84550042001404385c708a206ec0b986f50be902260b78728810f114c002408388a20012028c0510009002e139846b017900260058008808718c431a800f0b7d0036021867c8013002408c800c8087010c3264015827e005203fc13f030501d609f80f6800f04fc0034073825604f2037c177027901b609f817e80d704fc0ee406787de04f202fc3ed027901760a2813c809b058c0904037853e0ea40b684a101a200dc292852709ce159c0f7804d07ee0f54247847706660d7a00fc2450ff60fdc2b6401584a604f422a80330f7e16fc1e085c7018617040f1801f00ba173c0b4839d03e600542dc82c9065e0dd43d8405d878200441f286fb025e076c20382c8803f115401987bf0b7e17040f183c108b2094c0f485c70022044408180a101ba173c06387ff02d20af41a681f3092616e41068329003d00b6016868080b3017c06040538d42030c326405188a600b2024c1d90279011e34083a90cc5010e00785cc807317240078678806b114c00c403188a20062014c44d0031009e07d813c803700842dd40198e3e00643148455000a18bc061861300de001431784550186184c00c86290036057c2de401b8bca006c002862f08aa030c30980190c5201d430780270c3e00a401880d50cb613dc26d86b701f100c60fa805080530064314802704a6034c414401b803218a437a8455000a18bc0618613003218a403a860f004e05cc0b885bd0c42187c085807d0bca03643da8557006a1464398861080331154002862f0186184c00c801b01b21c7c04280c1035e017a00dc71f0c3e164400d85bd004e0bcc002862f003200a40b88621048a00c402186e68063009c00d85bd003200a40b88621008e1794091860f08aa001431780c30c2606bc0e7861100620914179839d07fe18542d0833f068200e402483870aea15bc2b984cb09d6058412e8277054608ec02c859900a5016603980050c5e11540618613035e07840c581a680a70ffc0f884190836014c0a78131024d014e07e805300ed012603980ff031606a201cc031048a0bcc1ce83ff0b6a0b3404185310aa6041c0b0825d099609dc1518038808f009c00c802902e21884122801b0b7a001431787bf0c1e1ed4021c553099612ca014c455000a18bc06186130ebe1154002862f0186184c34c860f07fe17940148333039e18440fa85130dbe1212014c455000a18bc0618027003616f430986990c1e1794091862100620bcc129809d05ba01cc014808e8037009c1ce80050c5e0ffc22a80c30c26006412981b90e3e05cc07387cd08c21a6431083c10c1e09142f2810902d615cc27f861f0106027c0398333012e016400d401988aa001431780c30c2600642de81b9004e094c3e686f7010a1c7a00cc0050c5e115406186130032174c0ce87268033187c002862f004e125c14f8455018600642a485e50406189201ac455000a18bc06186130896038a013c455000a18bc06186130c320a3403582fd02de16f430f86210672009c307844b00fa14f431685570a321cc42e540278c32067c31283bf000a18bc22a80c3098e184a002c0430b7a001400bc1430e41001602185bd00d6005c30980350c520e7402e871f00f6208c2f2869d0c1e042401380470c5a127c00280d508de012419981850c42091439a84ef0a3e15ec092806704b2108c1fb849103c20712033c24502120e7433b81e109220fdc08b83868093124c247815b07ee03840e5829b084603142bd4047804e017402185bd0e3e208c307807b0bca042400b80350c2618a4035839d0c3e011c19981850c42091433b809f03c2154c3fd84cb07ee0e1a023c4631046094c04e8493091e09840ad83f701c202b40e5826f04e60dd414986b5038e1d34023807305ba019a023c10902fa066a013c0430b7a01ac0d180430b7a01ac414846300ba1c7c03d85e51046183c00b80350c261a74314839d00921b2c01380d50c3e011c1fb849103c2074c0f985d2808f00d431480170c26010c2de806b073a20a402e871f00f61a742f280490da6208c023405d806a18a402185bd00d60e7400b861305c2) (q (ReplayFast.packedGroup 5 0xc60428720805f0414390402d816a1c82013c07f044d008e0dc801c804306dc1e4845a800b114c002401b802a006a00fc0150926204200dc491102100560fe8810800b00b400286468007114c00140138cde0004336400f814601aa002c5dd0007115400285c7007e2044007861f0042000434087210026000c3314005807e003c000868110221c8403d80e50ece050c2f78635008e005406a802f000a060200ac00f0e42039431a80010d0201ec2f781890285003e007801503f20e9a00ac61f002a17bc000808b0d01005600780270e41003e01f881108aa1c8400785ef02aa01ec2e3400f807e07e430f88110d0a118c000820f00ea1a042508721001e050401b85c70ece198a007c1f90c3e1a1411c81d301aa141c107803f03f22044342800100ea1a04250872100f209542e381e103c6050c3b38635073e198c08d829f003e19e2006c11d0742092c336400b8cf201f431a400983ae08e2002c109029204e427781e10da61c3c3fd4003894600ea000c455000a206c00080330002002400183bb047a1162004c15f0007000c002c417006a00b2001c00108aa00c40294001800a114c000800303761b22001c72100120354028881b0bde000c33180010e7e1bd40a181b505fe18d433c81e30ced0026028881b0bde000c33180010e421cfc37a8143036a0bfc1d086350cf20424122873509de00bc02681808003016c000807101a9000623180030002014440d81bf001616340078009013a1c8439f86f5077616bc1f281e9025e04d4203800d00aa047c0f28060801b1b040d083108017014440d81bf08aa001400585c702aa0032004c46300060004028881b01320324052814d03d20f7c1f5834d0011002e0288005001600360de84510e7e0032005c0511036000c0338001078a002c02f806f0e2a012414081eb0046079a005c00f002a0242001c051103611541e18003056a0aa4032805b08c6116c0058133000a06f40aa85868017143424884930012102c1a7804a8007016c1e1800300be017421a400380060f0c231815100961164182845b00a2206c39e8455001610d403681550b0e0012005c46301ae014440d845507ca0fac0068009069e124c0f0820b008609a4010801b0b8e114c09d40038e4200e4000872905fa002c18280450786014440d873f01060404001843501da01cc132823f001211b40288005037a1c9403487150652018201cc7290786015c21a803901070f9402dc725000900e6182805100b500060448051000200e437a805b8106003201cc40100a2021c000808d000a206c22b81710072016c04b80a90122019c04d83f7011d026e247812f030e) (ReplayFast.packedGroup 4 0x32980030ca60064000802300210006004801d005200bc0078007003a001400a8653035e02540058001005e009c0188699003e006c0ef8273015a04540ac8227012606aa005c0210ca6002400c800b0e6e1632005c0070016194c00286990062008417084c7072a00a4004801908aa004c2e286570ce2199409381cf031e0354282850b0a12018c07884db09620094015874b002e0522002c0070ca60064000800b00420034002802f032600b400340318ca600643e680118022161a010c65300320254278401d800e194c01081b9003a006400580050eba1b1c1748808805300a432940218b1a004601780110042194c00c845304fa02542f740098ca600642268009006a1a12017c6530032049c39240218ca6006400586c68023194c0028018801f0044268800e8017194c00c8453000e194c040804104e20aec0178127098e171c31a800b004217bc084839f01621c040a4402f800a194a016c10909460522013c0df004d005e0838076800f194c0018653010200b404a8031035e11640938017005e013c019800701ea08ba00bc6530032114c32980810062006404a81af0012032c01b80170b8e19e401e86348007206c0018018806f0164390403382ae1c82008c0110e41)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484000 : (runProg 6 (evenMask 217) (s2484000,get4 s2484000 0) p2484000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h74 h82 h94 h106 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2484000 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1589,Z2813,Z4009⟩,⟨Z512,(R u101 Z1933 101),(R (R Z3234 u59 59) u61 61),(R Z4136 u106 106)⟩,⟨Z919,Z2266,Z3540,Z919⟩,⟨Z1230,(R (R Z2615 u49 49) u59 59),Z3830,Z1230⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1638,Z2883,(R Z4026 u90 90)⟩,⟨Z629,Z2029,Z3284,Z4157⟩,⟨(R (R Z992 u18 18) u28 28),Z2341,Z3615,(R (R Z992 u18 18) u28 28)⟩,⟨Z1373,Z2657,(R Z3903 u90 90),Z1373⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1760 u66 66) u106 106),(R u121 Z2944 121),Z4065⟩,⟨Z759,(R Z2112 u106 106),Z3384,Z759⟩,⟨(R (R Z1098 u18 18) u30 30),Z2401,Z3665,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1461,Z2688,Z3944,Z1461⟩⟩,⟨⟨Z386,Z1844,(R (R Z3104 u122 122) u128 128),Z4099⟩,⟨Z791,Z2223,Z3449,Z791⟩,⟨Z1187,Z2460,Z3759,Z1187⟩,⟨Z1553,Z2783,Z3976,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1597,Z2837,Z4013⟩,⟨Z546,(R u101 Z1939 101),Z3252,Z4140⟩,⟨Z926,Z2276,Z3568,Z926⟩,⟨(R u121 Z1276 121),Z2626,Z3861,(R u121 Z1276 121)⟩⟩,⟨⟨Z157,(R u37 (R u1 Z1666 1) 37),Z2888,(R Z4030 u90 90)⟩,⟨(R u7 Z716 7),Z2049,Z3322,Z4164⟩,⟨(R u82 Z998 82),Z2365,Z3619,(R u82 Z998 82)⟩,⟨(R Z1391 u123 123),Z2666,Z3920,(R Z1391 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z1791,(R u58 (R u57 Z2951 57) 58),Z4071⟩,⟨Z769,(R (R Z2191 u41 41) u59 59),Z3395,Z769⟩,⟨(R u7 Z1135 7),Z2414,Z3708,(R u7 Z1135 7)⟩,⟨(R u94 Z1476 94),Z2693,Z3952,(R u94 Z1476 94)⟩⟩,⟨⟨(R u65 Z424 65),Z1870,(R u121 Z3138 121),Z4108⟩,⟨Z804,Z2228,Z3469,Z804⟩,⟨Z1197,(R Z2482 u128 128),Z3763,Z1197⟩,⟨Z1558,Z2792,Z3984,Z1558⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R (R Z1627 u28 28) u30 30),Z2855,(R Z4018 u90 90)⟩,⟨(R (R Z572 u10 10) u28 28),(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u123 123) u128 128),Z4147⟩,⟨Z950,(R u101 Z2310 101),Z3574,Z950⟩,⟨Z1341,(R Z2644 u123 123),Z3880,Z1341⟩⟩,⟨⟨Z161,(R u101 (R u65 Z1703 65) 101),(R Z2909 u128 128),Z4035⟩,⟨Z728,Z2054,Z3335,Z728⟩,⟨Z1025,(R Z2377 u106 106),Z3652,Z1025⟩,⟨Z1428,Z2677,Z3927,Z1428⟩⟩,⟨⟨(R u7 Z337 7),Z1817,(R u58 (R u57 Z2955 57) 58),Z4075⟩,⟨Z774,Z2201,Z3430,Z774⟩,⟨(R u71 Z1163 71),Z2427,Z3719,(R u71 Z1163 71)⟩,⟨(R u94 Z1535 94),(R u101 Z2729 101),Z3959,(R u94 Z1535 94)⟩⟩,⟨⟨(R (R (R u74 (R Z492 u66 66) 74) u90 90) u106 106),(R u101 Z1899 101),Z3158,Z4112⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2236,Z3509,(R (R (R Z833 u18 18) u25 25) u49 49)⟩,⟨Z1212,(R Z2487 u128 128),Z3789,Z1212⟩,⟨Z1564,Z2796,Z3991,Z1564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1631 u28 28),Z2873,(R Z4022 u90 90)⟩,⟨Z602,(R u101 (R u71 Z2000 71) 101),Z3273,Z4151⟩,⟨Z964,Z2329,Z3579,Z964⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2650,Z3884,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z247,Z1726,(R u121 Z2940 121),Z4044⟩,⟨(R u71 Z748 71),Z2059,Z3359,(R u71 Z748 71)⟩,⟨Z1038,Z2388,Z3658,Z1038⟩,⟨Z1439,Z2682,Z3939,Z1439⟩⟩,⟨⟨(R u71 Z367 71),Z1836,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4085 u106 106)⟩,⟨Z778,(R Z2219 u123 123),Z3436,Z778⟩,⟨(R u71 Z1174 71),Z2456,Z3752,(R u71 Z1174 71)⟩,⟨(R u94 Z1546 94),Z2764,(R Z3971 u106 106),(R u94 Z1546 94)⟩⟩,⟨⟨Z499,(R u37 Z1907 37),Z3211,(R Z4132 u106 106)⟩,⟨(R u82 Z897 82),Z2255,Z3515,(R u82 Z897 82)⟩,⟨Z1224,(R u121 Z2529 121),Z3823,Z1224⟩,⟨Z1572,Z2807,Z3995,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1592,Z2815,Z4010⟩,⟨Z519,(R u101 Z1934 101),(R Z3236 u59 59),(R Z4137 u106 106)⟩,⟨Z921,Z2268,Z3543,Z921⟩,⟨Z1231,(R (R Z2616 u49 49) u59 59),Z3831,Z1231⟩⟩,⟨⟨Z141,(R u94 Z1643 94),Z2884,(R Z4027 u90 90)⟩,⟨Z652,Z2030,Z3318,Z4158⟩,⟨(R (R Z994 u18 18) u28 28),Z2342,Z3616,(R (R Z994 u18 18) u28 28)⟩,⟨Z1375,Z2659,(R Z3904 u90 90),Z1375⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4067⟩,⟨Z761,(R (R Z2139 u10 10) u41 41),Z3385,Z761⟩,⟨(R (R Z1102 u18 18) u30 30),Z2408,Z3670,(R (R Z1102 u18 18) u30 30)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2690,Z3947,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z1853,(R u121 Z3132 121),(R Z4105 u106 106)⟩,⟨Z799,Z2224,Z3452,Z799⟩,⟨Z1193,Z2461,Z3760,Z1193⟩,⟨Z1554,Z2784,Z3978,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1598,Z2841,Z4014⟩,⟨(R Z568 u10 10),(R u37 (R u7 Z1962 7) 37),Z3253,Z4141⟩,⟨Z928,(R u37 Z2291 37),Z3569,Z928⟩,⟨(R u121 Z1277 121),Z2633,Z3866,(R u121 Z1277 121)⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1672 1) 37),Z2897,(R Z4031 u90 90)⟩,⟨(R u7 Z719 7),Z2051,Z3328,Z4167⟩,⟨Z1001,Z2369,Z3620,Z1001⟩,⟨(R Z1392 u123 123),Z2674,(R Z3921 u106 106),(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1799,(R u58 (R u57 Z2952 57) 58),Z4072⟩,⟨Z770,(R (R Z2193 u41 41) u59 59),Z3401,Z770⟩,⟨(R u7 Z1139 7),Z2418,Z3712,(R u7 Z1139 7)⟩,⟨Z1499,Z2700,Z3953,Z1499⟩⟩,⟨⟨(R u65 Z427 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z3142 121),Z4109⟩,⟨Z807,Z2230,Z3477,Z807⟩,⟨Z1199,(R Z2484 u128 128),Z3764,Z1199⟩,⟨Z1560,Z2793,Z3987,Z1560⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1628 u28 28) u30 30),Z2856,(R Z4019 u90 90)⟩,⟨Z579,(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u123 123) u128 128),Z4148⟩,⟨Z952,(R u101 Z2313 101),Z3575,Z952⟩,⟨Z1358,(R Z2645 u123 123),Z3881,Z1358⟩⟩,⟨⟨Z164,(R u101 (R u65 Z1704 65) 101),(R Z2910 u128 128),Z4038⟩,⟨(R u71 Z736 71),Z2055,Z3338,(R u71 Z736 71)⟩,⟨Z1028,Z2382,Z3653,Z1028⟩,⟨Z1429,Z2678,Z3928,Z1429⟩⟩,⟨⟨(R u7 Z341 7),Z1818,(R u58 (R u57 Z2956 57) 58),Z4076⟩,⟨Z775,Z2203,Z3432,Z775⟩,⟨(R u71 Z1165 71),Z2430,Z3721,(R u71 Z1165 71)⟩,⟨(R u94 Z1536 94),(R u101 Z2742 101),(R Z3962 u90 90),(R u94 Z1536 94)⟩⟩,⟨⟨Z493,(R u101 Z1901 101),(R u94 Z3193 94),(R Z4114 u106 106)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2238,Z3510,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1215,(R u121 Z2516 121),Z3791,Z1215⟩,⟨Z1565,Z2797,Z3992,Z1565⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1632 u28 28) u30 30),Z2879,(R Z4023 u90 90)⟩,⟨Z605,Z2011,Z3274,Z4153⟩,⟨Z966,Z2330,Z3589,Z966⟩,⟨(R (R Z1366 u28 28) u59 59),Z2651,Z3885,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z261,Z1727,(R u121 Z2941 121),Z4046⟩,⟨(R u71 Z749 71),Z2060,Z3372,(R u71 Z749 71)⟩,⟨Z1041,Z2389,Z3660,Z1041⟩,⟨Z1440,Z2684,Z3940,Z1440⟩⟩,⟨⟨(R u71 Z368 71),Z1839,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4086 u106 106)⟩,⟨Z779,(R Z2220 u123 123),Z3437,Z779⟩,⟨(R u71 Z1175 71),Z2457,Z3753,(R u71 Z1175 71)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2766,Z3972,(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨Z500,(R u37 Z1912 37),Z3220,(R Z4133 u106 106)⟩,⟨(R u82 Z903 82),Z2256,Z3528,(R u82 Z903 82)⟩,⟨Z1227,Z2541,Z3826,Z1227⟩,⟨Z1584,Z2808,Z3997,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1594,Z2817,Z4011⟩,⟨Z540,(R u101 Z1936 101),(R (R Z3237 u59 59) u61 61),(R Z4138 u106 106)⟩,⟨Z922,Z2269,Z3563,Z922⟩,⟨Z1234,(R (R Z2618 u49 49) u59 59),Z3832,Z1234⟩⟩,⟨⟨Z155,(R u94 Z1644 94),Z2885,(R Z4028 u90 90)⟩,⟨(R (R Z675 u10 10) u30 30),Z2031,Z3319,Z4160⟩,⟨(R Z995 u28 28),Z2344,Z3617,(R Z995 u28 28)⟩,⟨(R Z1389 u123 123),Z2660,Z3909,(R Z1389 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1773,(R u58 (R u57 Z2949 57) 58),Z4068⟩,⟨Z764,Z2170,Z3386,Z764⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2409,Z3696,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2691,Z3948,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z1867,(R u121 Z3136 121),Z4106⟩,⟨Z802,Z2225,Z3458,Z802⟩,⟨Z1194,Z2462,Z3761,Z1194⟩,⟨Z1555,Z2790,(R Z3981 u90 90),Z1555⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1600,Z2843,Z4015⟩,⟨(R (R Z569 u10 10) u28 28),(R u37 (R u7 Z1971 7) 37),Z3257,Z4143⟩,⟨Z935,(R u101 Z2304 101),Z3570,Z935⟩,⟨(R Z1282 u90 90),(R Z2641 u123 123),Z3868,(R Z1282 u90 90)⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1692 65) 101),(R Z2906 u128 128),(R Z4032 u90 90)⟩,⟨(R u7 Z720 7),Z2052,Z3331,(R u7 Z720 7)⟩,⟨(R u82 Z1007 82),Z2371,Z3635,(R u82 Z1007 82)⟩,⟨(R Z1393 u123 123),Z2675,(R Z3922 u106 106),(R Z1393 u123 123)⟩⟩,⟨⟨Z334,Z1813,(R u58 (R u57 Z2953 57) 58),Z4073⟩,⟨Z771,(R (R Z2194 u41 41) u59 59),Z3425,Z771⟩,⟨(R u7 Z1148 7),Z2420,Z3715,(R u7 Z1148 7)⟩,⟨(R u94 Z1529 94),(R u37 Z2703 37),Z3954,(R u94 Z1529 94)⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1891 101),(R u121 Z3143 121),Z4110⟩,⟨Z810,Z2232,Z3503,Z810⟩,⟨Z1200,(R Z2485 u128 128),Z3784,Z1200⟩,⟨Z1562,Z2794,Z3988,Z1562⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1629 u28 28) u30 30),Z2858,(R Z4020 u90 90)⟩,⟨(R u74 Z588 74),(R u101 (R u71 Z1997 71) 101),(R (R Z3262 u123 123) u128 128),Z4149⟩,⟨Z958,(R u101 Z2320 101),Z3577,Z958⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2647,Z3882,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z185,Z1712,(R Z2911 u128 128),(R Z4041 u106 106)⟩,⟨(R u71 Z739 71),Z2056,Z3339,(R u71 Z739 71)⟩,⟨Z1030,Z2383,Z3654,Z1030⟩,⟨Z1430,Z2679,Z3931,Z1430⟩⟩,⟨⟨Z360,Z1830,Z3052,Z4078⟩,⟨Z776,Z2205,Z3433,Z776⟩,⟨(R u71 Z1171 71),Z2435,Z3722,(R u71 Z1171 71)⟩,⟨(R u94 Z1541 94),Z2753,Z3963,(R u94 Z1541 94)⟩⟩,⟨⟨Z496,(R u101 (R Z1904 u69 69) 101),(R u94 Z3204 94),(R Z4115 u106 106)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2241,Z3512,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1217,(R u121 Z2519 121),Z3792,Z1217⟩,⟨Z1566,Z2804,Z3993,Z1566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1633 94),Z2881,(R Z4024 u90 90)⟩,⟨Z609,Z2025,Z3278,Z4154⟩,⟨Z970,Z2333,Z3613,Z970⟩,⟨Z1369,Z2653,Z3886,Z1369⟩⟩,⟨⟨Z264,Z1735,(R u121 Z2942 121),(R Z4056 u106 106)⟩,⟨(R u71 Z751 71),(R u121 Z2102 121),Z3373,(R u71 Z751 71)⟩,⟨(R Z1072 u69 69),Z2392,Z3661,(R Z1072 u69 69)⟩,⟨(R Z1441 u90 90),Z2686,(R Z3942 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R u71 Z369 71),Z1842,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4088⟩,⟨Z788,(R Z2221 u123 123),Z3439,Z788⟩,⟨Z1182,Z2458,Z3757,Z1182⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2780,Z3973,(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨Z503,(R u37 Z1915 37),(R (R Z3232 u59 59) u61 61),(R Z4134 u106 106)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2257,Z3531,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1228,(R Z2588 u122 122),Z3828,Z1228⟩,⟨Z1586,Z2810,(R Z3999 u90 90),Z1586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1595,Z2834,Z4012⟩,⟨Z541,(R u101 Z1937 101),Z3251,(R Z4139 u106 106)⟩,⟨Z924,(R Z2271 u106 106),Z3564,Z924⟩,⟨(R u121 Z1274 121),(R Z2619 u59 59),Z3854,(R u121 Z1274 121)⟩⟩,⟨⟨Z156,(R Z1657 u128 128),Z2886,(R Z4029 u90 90)⟩,⟨(R (R Z678 u10 10) u30 30),Z2034,Z3321,Z4163⟩,⟨(R (R Z996 u18 18) u28 28),Z2358,Z3618,(R (R Z996 u18 18) u28 28)⟩,⟨(R Z1390 u123 123),Z2663,Z3914,(R Z1390 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z1787,(R u58 (R u57 Z2950 57) 58),(R Z4070 u106 106)⟩,⟨Z768,Z2188,Z3390,Z768⟩,⟨Z1129,Z2411,Z3707,Z1129⟩,⟨(R u94 Z1474 94),Z2692,(R Z3951 u106 106),(R u94 Z1474 94)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1869,(R u121 Z3137 121),Z4107⟩,⟨Z803,Z2227,Z3463,Z803⟩,⟨Z1195,Z2463,Z3762,Z1195⟩,⟨Z1557,Z2791,Z3982,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1606,Z2850,(R Z4017 u90 90)⟩,⟨(R (R Z570 u10 10) u28 28),(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u123 123) u128 128),Z4145⟩,⟨Z940,(R u101 Z2307 101),Z3572,Z940⟩,⟨(R (R (R (R (R Z1309 u10 10) u18 18) u25 25) u28 28) u30 30),(R Z2642 u123 123),Z3875,(R (R (R (R (R Z1309 u10 10) u18 18) u25 25) u28 28) u30 30)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1698 65) 101),(R Z2907 u128 128),(R Z4033 u90 90)⟩,⟨(R u7 Z723 7),Z2053,Z3333,(R u7 Z723 7)⟩,⟨(R u82 Z1010 82),Z2375,Z3651,(R u82 Z1010 82)⟩,⟨Z1427,Z2676,Z3924,Z1427⟩⟩,⟨⟨(R u7 Z335 7),Z1814,(R u58 (R u57 Z2954 57) 58),Z4074⟩,⟨Z772,Z2198,Z3427,Z772⟩,⟨Z1151,Z2424,Z3716,Z1151⟩,⟨(R u94 Z1530 94),(R (R Z2722 u49 49) u61 61),Z3956,(R u94 Z1530 94)⟩⟩,⟨⟨(R (R (R u74 (R Z490 u66 66) 74) u90 90) u106 106),(R u101 Z1892 101),(R u121 Z3144 121),Z4111⟩,⟨(R u1 Z823 1),Z2234,Z3508,(R u1 Z823 1)⟩,⟨Z1202,(R Z2486 u128 128),Z3786,Z1202⟩,⟨Z1563,Z2795,(R Z3990 u106 106),Z1563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1630 u30 30),Z2859,(R Z4021 u90 90)⟩,⟨Z597,(R u101 (R u71 Z1999 71) 101),Z3272,Z4150⟩,⟨Z961,Z2325,Z3578,Z961⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2648,Z3883,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R Z190 u66 66),Z1723,(R u121 Z2939 121),Z4043⟩,⟨(R u71 Z742 71),Z2057,Z3341,(R u71 Z742 71)⟩,⟨Z1032,Z2385,Z3656,Z1032⟩,⟨Z1438,Z2681,Z3935,Z1438⟩⟩,⟨⟨(R u71 Z366 71),Z1831,Z3098,Z4079⟩,⟨Z777,(R Z2217 u123 123),Z3434,Z777⟩,⟨(R u71 Z1172 71),Z2439,Z3724,(R u71 Z1172 71)⟩,⟨(R u94 Z1542 94),Z2757,Z3968,(R u94 Z1542 94)⟩⟩,⟨⟨Z497,(R u37 Z1906 37),(R (R Z3205 u122 122) u128 128),Z4128⟩,⟨(R u65 Z853 65),Z2254,Z3514,(R u65 Z853 65)⟩,⟨Z1221,(R u121 Z2525 121),Z3803,Z1221⟩,⟨Z1571,Z2806,Z3994,Z1571⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 Z1634 94),Z2882,(R (R Z4025 u90 90) u106 106)⟩,⟨(R Z621 u5 5),Z2028,Z3279,Z4156⟩,⟨(R (R Z991 u18 18) u28 28),Z2340,Z3614,(R (R Z991 u18 18) u28 28)⟩,⟨Z1372,Z2654,Z3896,Z1372⟩⟩,⟨⟨(R Z269 u5 5),Z1750,(R u121 Z2943 121),Z4063⟩,⟨Z758,(R u121 Z2106 121),Z3382,Z758⟩,⟨Z1076,Z2394,Z3663,Z1076⟩,⟨Z1447,Z2687,Z3943,Z1447⟩⟩,⟨⟨(R u71 Z370 71),Z1843,(R (R Z3102 u122 122) u123 123),Z4092⟩,⟨Z790,(R Z2222 u123 123),Z3446,Z790⟩,⟨Z1183,Z2459,Z3758,Z1183⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2781,Z3975,(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨Z509,(R u101 Z1932 101),(R (R Z3233 u59 59) u61 61),(R Z4135 u106 106)⟩,⟨Z917,Z2259,Z3536,Z917⟩,⟨Z1229,Z2594,Z3829,Z1229⟩,⟨Z1588,Z2811,(R Z4008 u106 106),Z1588⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484000 ok2484000)
