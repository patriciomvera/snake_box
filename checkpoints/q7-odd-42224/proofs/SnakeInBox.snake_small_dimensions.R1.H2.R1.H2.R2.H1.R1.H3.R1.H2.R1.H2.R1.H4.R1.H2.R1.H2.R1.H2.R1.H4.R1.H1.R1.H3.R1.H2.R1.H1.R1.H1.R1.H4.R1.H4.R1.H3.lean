import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136353804124246) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1540244) (lf 53332555702301) (lf 3277119)) (node (lf 15944596496389) (lf 105015911309487) (lf 62129454243913) (lf 3424615)) (node (lf 12819095703) (lf 7315529805) (lf 62129856946281) (lf 15435874311)) (node (lf 1044931881915957412) (lf 122060287959238) (lf 2072801) (lf 138550008840236))) (node (node (lf 1368199) (lf 3691323417) (lf 6510338135) (lf 3457353)) (node (lf 100615985504407) (lf 5704884293) (lf 132506789404841) (lf 3424627)) (node (lf 15100813469) (lf 1827023) (lf 974931) (lf 13892780056)) (node (lf 33538393350181) (lf 53332287332425) (lf 3416479) (lf 116560715481146))) (node (node (lf 42334217805837) (lf 1548349) (lf 12986944728738600452128) (lf 3227987)) (node (lf 720660063086346376) (lf 1646665) (lf 1925291) (lf 3506557)) (node (lf 3020234789) (lf 132505178546321) (lf 2039929) (lf 116558702215196)) (node (lf 16040452263) (lf 123709622509721) (lf 3227927) (lf 13422420040))) (node (node (lf 5435957257) (lf 16980091037) (lf 1603340847951675428) (lf 3318163)) (node (lf 18143888236557) (lf 8560262142083443769480) (lf 68726792233005) (lf 12214255623)) (node (lf 96218610196643) (lf 12544200348022960848916) (lf 1711436586065690716) (lf 123156577386536)) (node (lf 11879686313) (lf 6376104027) (lf 3522857) (lf 15436734566)))) (node (node (node (node (lf 4630585349) (lf 136354475212896) (lf 4630585349) (lf 4630585349)) (lf 4228309043) (lf 68725718491165) (lf 3195205)) (node (lf 117108525703317) (lf 1564833) (lf 57731273269289) (lf 3457387)) (node (lf 18144022470681) (lf 100344827939109294114897932) (lf 62129856716849) (lf 16643981319)) (node (lf 32438747504683) (lf 122060220711062) (lf 1974497) (lf 13893025846))) (node (node (lf 40133852209157) (lf 171527438139416) (lf 6376054815) (lf 3244363)) (node (lf 819742003801809030) (lf 117111747322053) (lf 136905372803273) (lf 3424633)) (node (lf 1335331) (lf 62127843418185) (lf 679987) (lf 126454038577176)) (node (lf 90673421238059478307602444) (lf 48933972287513) (lf 3522821) (lf 131953878499386))) (node (node (lf 647199) (lf 68723570745373) (lf 15101321377) (lf 3424597)) (node (lf 972865490711117960) (lf 57729796874311) (lf 8389501035) (lf 3408255)) (node (lf 11342749859) (lf 5704933395) (lf 16712016089) (lf 131951865233436)) (node (lf 62125695688749) (lf 123709622493385) (lf 3522841) (lf 123158724870216))) (node (node (lf 9731940489) (lf 1564735) (lf 13208400242012188368934) (lf 3440993)) (node (lf 85835946946058649289785356) (lf 745551) (lf 1135039063399170220) (lf 1105987)) (node (lf 127005875314855) (lf 120960776315028) (lf 1711436585126035516) (lf 138549740404776)) (node (lf 11879653521) (lf 104576584825608357357961242) (lf 3326251) (lf 16644694136)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138553901154406) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3691307031) (lf 123709890928797) (lf 3211591)) (node (lf 1237015) (lf 565315) (lf 8121032777) (lf 3342703)) (node (lf 53328528777233) (lf 14832738445) (lf 13577312605488510992432) (lf 85772107743256)) (node (lf 58827831877675) (lf 66526426882133) (lf 3195139) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 94902964506261946789871642) (lf 1843297) (lf 3457357)) (node (lf 18143619768341) (lf 56630687899719) (lf 1117024664621465800) (lf 3539321)) (node (lf 11476967587) (lf 62128917192777) (lf 8121147479) (lf 92369446043676)) (node (lf 3154468903) (lf 66526963769369) (lf 3162383) (lf 1695811))) (node (node (lf 1302673) (lf 16980091067) (lf 1925283) (lf 3408215)) (node (lf 50029859659795) (lf 99135754527523827993837576) (lf 7584194637) (lf 10200743943)) (node (lf 1368103) (lf 1744981) (lf 8389615707) (lf 100066832859176)) (node (lf 62125695672337) (lf 136903762026649) (lf 3522845) (lf 138551887888456))) (node (node (lf 1812111379) (lf 4228309039) (lf 128108608413863) (lf 3375461)) (node (lf 4228128799) (lf 1794253) (lf 7584211047) (lf 1105999)) (node (lf 8486285992611741450374) (lf 52232775720983) (lf 1720442135784570942) (lf 109962706092076)) (node (lf 8855234388183685070992) (lf 68725987057755) (lf 3359031) (lf 123159530176596)))) (node (node (node (lf 319495) (lf 12752183462) (lf 9298154428528259072156) (lf 3342663)) (node (lf 47832447049751) (lf 46734412161093) (lf 66528037642281) (lf 3457393)) (node (lf 10805829785) (lf 778319) (lf 16175194289) (lf 102264782405656)) (node (lf 1053937981860438178) (lf 53332287348761) (lf 3285391) (lf 12482797626))) (node (node (lf 900812294115631238) (lf 855787295844155546) (lf 53332690018337) (lf 3244369)) (node (lf 2214797333) (lf 127008023060679) (lf 7449976939) (lf 3391869)) (node (lf 1400995) (lf 101553310987325458780586000) (lf 974903) (lf 10469531676)) (node (lf 7449600047) (lf 136903762043093) (lf 3293455) (lf 15435874371))) (node (node (lf 1433759) (lf 1548461) (lf 195720318353444) (lf 3359067)) (node (lf 102815008792731) (lf 8560262142083443769540) (lf 62129722466349) (lf 11274616839)) (node (lf 56628540137507) (lf 51132995510293) (lf 1007675) (lf 11274936360)) (node (lf 11879702701) (lf 136903761928345) (lf 3457315) (lf 14362992726))) (node (node (lf 1220629) (lf 12819325103) (lf 8121032807) (lf 3506533)) (node (lf 4228112407) (lf 1925339) (lf 7449927727) (lf 14362001415)) (node (lf 26940786647049) (lf 103367511432038939215052822) (lf 16980582641) (lf 123156845821996)) (node (lf 3959840787) (lf 53332555767885) (lf 3309881) (lf 138552693194836))))) (node (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 1343636) (lf 68725987057693) (lf 3350935)) (node (lf 46731190542357) (lf 860289795624386718) (lf 62129454243881) (lf 3457383)) (node (lf 14966579351) (lf 6241755205) (lf 62129856946257) (lf 15436144742)) (node (lf 1044928033423917192) (lf 999917878962077846) (lf 16712081633) (lf 102266795671606))) (node (node (lf 1630343) (lf 8120623145) (lf 53332690001951) (lf 3490121)) (node (lf 118208171548823) (lf 46734412128261) (lf 136904835915977) (lf 3252619)) (node (lf 10805780625) (lf 1958095) (lf 974899) (lf 116558433779736)) (node (lf 59927477755949) (lf 66526963769429) (lf 3424517) (lf 117660227125306))) (node (node (lf 112161730035853) (lf 33539064438813) (lf 12986944728738332016672) (lf 3277139)) (node (lf 972865490711134356) (lf 44535120453701) (lf 1941613) (lf 3539325)) (node (lf 2751766533) (lf 8855446076609906966672) (lf 8121147497) (lf 117658213859356)) (node (lf 16040583343) (lf 136903762043081) (lf 3277079) (lf 13893173320))) (node (node (lf 3288604689) (lf 12684992669) (lf 1892455) (lf 3342687)) (node (lf 33537319477269) (lf 8560262142083443753096) (lf 1135039063399415980) (lf 12214919222)) (node (lf 100616656707747) (lf 12544200349672429617172) (lf 1711436586065690684) (lf 126455112319016)) (node (lf 97318390276241) (lf 6241869907) (lf 3195179) (lf 16107044943)))) (node (node (node (node (lf 4630618117) (lf 138553498501216) (lf 4630618117) (lf 4630618117)) (lf 3691405335) (lf 123709890978005) (lf 3227973)) (node (lf 14295441557) (lf 1548465) (lf 8121098345) (lf 3211631)) (node (lf 53328528793629) (lf 14027432133) (lf 62129722695761) (lf 16644104312)) (node (lf 58827026571307) (lf 1777753) (lf 138555110064352) (lf 116560447045686))) (node (node (lf 40134926082057) (lf 171531867439144) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 963857191877664902) (lf 13691846853) (lf 136905372803241) (lf 3449251)) (node (lf 2886000675) (lf 62128917192781) (lf 1666398940255895602) (lf 131951596797976)) (node (lf 8707709976289488486564) (lf 66526426865689) (lf 3547567) (lf 136351925076026))) (node (node (lf 647215) (lf 1548475) (lf 8302034753247350751392) (lf 3473749)) (node (lf 32437673631771) (lf 57729796874309) (lf 7315742765) (lf 3441023)) (node (lf 11611185315) (lf 6107619411) (lf 16712007896) (lf 136349911810076)) (node (lf 62125695688745) (lf 123709622493337) (lf 3195163) (lf 126457259802696))) (node (node (lf 10805715081) (lf 4228341815) (lf 13208400238713586106406) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 876623) (lf 1957999) (lf 13422362631)) (node (lf 127005875298467) (lf 118761551593620) (lf 139104060407996) (lf 100067101294636)) (node (lf 16174686377) (lf 14967087323) (lf 3457325) (lf 16912449615)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 34638307581975) (lf 139103053717709) (lf 3227975)) (node (lf 30238247673875) (lf 581699) (lf 8121032745) (lf 3375473)) (node (lf 53328528744465) (lf 1695823) (lf 13577312605488510795824) (lf 92369177608216)) (node (lf 10994736874783114616866) (lf 48934106603545) (lf 3227907) (lf 131953610063926))) (node (node (lf 110512261177481) (lf 94905178124558541550665770) (lf 53332690051161) (lf 3490125)) (node (lf 1677910037) (lf 98530627489893313900199942) (lf 1117024664621465768) (lf 3187075)) (node (lf 1351843) (lf 53331750363153) (lf 8121147447) (lf 94568469331996)) (node (lf 7449468971) (lf 66526426767385) (lf 3211535) (lf 14227767363))) (node (node (lf 1433745) (lf 12685107373) (lf 15705358498) (lf 3424599)) (node (lf 10404224882845128286226) (lf 99135754527527676485877768) (lf 7584194605) (lf 10201653272)) (node (lf 56628003282983) (lf 51132995625029) (lf 8389615675) (lf 102265856147496)) (node (lf 62125695639569) (lf 136904298930377) (lf 3178785) (lf 14227767375))) (node (node (lf 5570207763) (lf 4228309023) (lf 1071984270166769830) (lf 3391845)) (node (lf 6375612447) (lf 1925325) (lf 62129856897071) (lf 1695879)) (node (lf 1384489) (lf 103367511432038939215151174) (lf 1720442135784439870) (lf 13892943916)) (node (lf 3959873587) (lf 53332555816989) (lf 3424567) (lf 126458065109076)))) (node (node (node (lf 581639) (lf 12752183446) (lf 1826911) (lf 3375433)) (node (lf 84022336846697872777953286) (lf 5167980613) (lf 62129453998121) (lf 3482023)) (node (lf 123705863954585) (lf 909391) (lf 16175145137) (lf 10201096216)) (node (lf 1417261) (lf 66526426882121) (lf 3293443) (lf 109963645616186))) (node (node (lf 24740957921293) (lf 104466222637226) (lf 53332689952801) (lf 3260753)) (node (lf 1677893641) (lf 963883583378350214) (lf 7449960491) (lf 3416479)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 7986798679) (lf 109961632350236)) (node (lf 16040468655) (lf 119311441764505) (lf 3326223) (lf 16107044931))) (node (node (lf 1695919) (lf 1548445) (lf 1603340847951675428) (lf 3211615)) (node (lf 119857371906203) (lf 7969930299079227113608) (lf 8389501005) (lf 11275395112)) (node (lf 56628540203047) (lf 12544200349672429731908) (lf 8255266875) (lf 13892911144)) (node (lf 11879702697) (lf 9150593986187843240136) (lf 3162407) (lf 15033172047))) (node (node (lf 15944596496403) (lf 12819325087) (lf 7047274569) (lf 3539301)) (node (lf 6375858207) (lf 128657491869900) (lf 110620845065368920025317422) (lf 14362402902)) (node (lf 89464347790445215167578120) (lf 122610110881943) (lf 2072825) (lf 126455380754476)) (node (lf 12684927125) (lf 68725987057749) (lf 3326265) (lf 123159664394326))))) (node (node (node (node (node (lf 1327238) (lf 126458870415456) (lf 1327238) (lf 1327238)) (lf 12617810068) (lf 68725718556749) (lf 3547567)) (node (lf 46731190509573) (lf 1564861) (lf 66527500755017) (lf 3506535)) (node (lf 14966841503) (lf 7315497029) (lf 62129856946225) (lf 16107044871)) (node (lf 1044931881915957384) (lf 122060287959190) (lf 2040049) (lf 109963377180726))) (node (node (lf 1122313) (lf 8120623129) (lf 6510338079) (lf 3162443)) (node (lf 118209782161559) (lf 5704818693) (lf 136904835915945) (lf 3375481)) (node (lf 123705863905425) (lf 1712209) (lf 1007699) (lf 117657945423896)) (node (lf 59927477723173) (lf 53332287332377) (lf 3490053) (lf 123157785346106))) (node (node (lf 647185) (lf 68723570860077) (lf 12986944727638820388896) (lf 3375445)) (node (lf 972861642219094152) (lf 48933166964805) (lf 7584194667) (lf 3359103)) (node (lf 3020201989) (lf 5839167571) (lf 8121032793) (lf 123155772080156)) (node (lf 1450033) (lf 119311441666201) (lf 3408153) (lf 116561655005256))) (node (node (lf 5436088337) (lf 16980091053) (lf 61029942616135) (lf 3375457)) (node (lf 51131384602653) (lf 647245) (lf 1080994218401956012) (lf 12482723847)) (node (lf 127004935774371) (lf 120960776315076) (lf 1711436586065559612) (lf 131952670539816)) (node (lf 11879686289) (lf 6241869851) (lf 3244331) (lf 16107823216)))) (node (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 4228309031) (lf 139103053766869) (lf 3342661)) (node (lf 14295474325) (lf 1548449) (lf 7584161865) (lf 3285391)) (node (lf 18143888220177) (lf 14832738501) (lf 62129722499121) (lf 16912449543)) (node (lf 32438613270563) (lf 53332287348821) (lf 3162371) (lf 117659958689846))) (node (node (lf 79791760605864921497911300) (lf 1531963) (lf 123710025162911) (lf 3293515)) (node (lf 963870386419851398) (lf 14228750533) (lf 132506789159081) (lf 3473785)) (node (lf 10699336765825203077155) (lf 53331750395921) (lf 991351) (lf 136349643374616)) (node (lf 4228259887) (lf 66526963769417) (lf 3178761) (lf 138550948364346))) (node (node (lf 9961593105864873607174) (lf 12685107373) (lf 1925351) (lf 3490133)) (node (lf 32437539397651) (lf 99135754527527676485877828) (lf 68726792478765) (lf 3473791)) (node (lf 11611218085) (lf 5839151123) (lf 1024123) (lf 138548935098396)) (node (lf 26941055115281) (lf 136903762026697) (lf 3244315) (lf 131954818023496))) (node (node (lf 11879456905) (lf 4228341807) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 85837127663781805736230924) (lf 12175328519692063703106) (lf 62129856929895) (lf 13422878792)) (node (lf 127005875364007) (lf 120960574849172) (lf 8255299647) (lf 102266124582956)) (node (lf 132503030800529) (lf 1810525) (lf 3522861) (lf 16913129596)))) (node (node (node (node (lf 73735) (lf 138554572243056) (lf 73735) (lf 73735)) (lf 93696104730988573316399126) (lf 8265136760400524181660) (lf 3260743)) (node (lf 47830433718291) (lf 680003) (lf 7047028777) (lf 3408241)) (node (lf 10625473221738958618640) (lf 663631) (lf 13577312605488242360368) (lf 94568200896536)) (node (lf 10994736881380318601250) (lf 53332287348809) (lf 3252619) (lf 136351656640566))) (node (node (lf 110512261243017) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3178833)) (node (lf 18143619768329) (lf 98531217785703672605851654) (lf 1080992019110232232) (lf 3219847)) (node (lf 11476983971) (lf 62127843385361) (lf 974951) (lf 100066027552796)) (node (lf 4228243495) (lf 123709622509781) (lf 3244303) (lf 14362001475))) (node (node (lf 1302663) (lf 12685107357) (lf 7315726405) (lf 3473751)) (node (lf 10404368998033204142098) (lf 99135754527527676485861384) (lf 68727060930637) (lf 10469212167)) (node (lf 56628540153895) (lf 46734814781461) (lf 1007723) (lf 11274838056)) (node (lf 11215841098488869093392) (lf 123709622395033) (lf 3277089) (lf 14228774996))) (node (node (lf 1812127763) (lf 11732412989545260630046) (lf 1908841) (lf 3424613)) (node (lf 2080595991) (lf 1794255) (lf 7584210991) (lf 14227767303)) (node (lf 26940786663461) (lf 103367511432038939215151126) (lf 1720442135247568958) (lf 116559775957036)) (node (lf 3691405331) (lf 68725718605909) (lf 3178809) (lf 131955623329876)))) (node (node (node (lf 1122439) (lf 12282282134) (lf 53332690034775) (lf 3408201)) (node (lf 84023517438318590189256710) (lf 5704851525) (lf 66527500509225) (lf 3359091)) (node (lf 10805813401) (lf 1712335) (lf 8892402629997261095088) (lf 109961363914776)) (node (lf 26941055131685) (lf 48934106505241) (lf 3326211) (lf 12482895930))) (node (node (lf 42333143965709) (lf 104466222637210) (lf 12986944728738600517712) (lf 3293521)) (node (lf 48930482233353) (lf 1035941177416278150) (lf 13355992209000642732074) (lf 3441021)) (node (lf 2751766563) (lf 132506252353737) (lf 7986798647) (lf 10469629980)) (node (lf 11745452199) (lf 123709622509769) (lf 3358995) (lf 16643981379))) (node (node (lf 927837191354318982) (lf 2072765) (lf 195720049623076) (lf 3244383)) (node (lf 1286173) (lf 8560226109437932765320) (lf 8389500973) (lf 11543085063)) (node (lf 88858040197222780681601030) (lf 12544200349672429731860) (lf 8255135803) (lf 116559507521576)) (node (lf 132503030849705) (lf 9150593986187708924056) (lf 3211559) (lf 15034081376))) (node (node (lf 46730922074131) (lf 12819292335) (lf 7047274537) (lf 3359079)) (node (lf 12819112095) (lf 5436448837) (lf 1080995317913600174) (lf 15033171975)) (node (lf 128104447385737) (lf 119311441649815) (lf 16980517089) (lf 131952938975276)) (node (lf 12617810068) (lf 53332555767837) (lf 3359035) (lf 126458199326806))))) (node (node (node (node (node (lf 2483101701) (lf 131956428636256) (lf 2483101701) (lf 2483101701)) (lf 1499191) (lf 68725718556701) (lf 3178821)) (node (lf 10537345173) (lf 1564849) (lf 66527500754985) (lf 3359083)) (node (lf 1318945) (lf 5167947789) (lf 62129856913457) (lf 16107233392)) (node (lf 1044931881915941000) (lf 118761685827734) (lf 2040033) (lf 12214460470))) (node (node (lf 13745036271621) (lf 8120508441) (lf 6376087639) (lf 3195211)) (node (lf 118209782210711) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3408249)) (node (lf 15100813465) (lf 53331750395977) (lf 1007667) (lf 123155503644696)) (node (lf 90673421238059478307651620) (lf 66526426865737) (lf 3514795) (lf 126456320278586))) (node (node (lf 385055) (lf 68723570860061) (lf 15101321437) (lf 3391829)) (node (lf 972865490711134344) (lf 57729259987013) (lf 62129722712109) (lf 3383707)) (node (lf 95119098552483) (lf 6107603027) (lf 1693419988264484952) (lf 126454307012636)) (node (lf 26941189365801) (lf 136903762043033) (lf 3490073) (lf 117661166649416))) (node (node (lf 5436219409) (lf 16980091037) (lf 13208400242012188368966) (lf 3408225)) (node (lf 51131384569877) (lf 745549) (lf 1135037413930401964) (lf 12483354682)) (node (lf 100617059377319) (lf 990910679573102740) (lf 14020088513050138345532) (lf 136350717116456)) (node (lf 16174686381) (lf 6107586587) (lf 3309867) (lf 16643981391)))) (node (node (node (node (lf 4630814725) (lf 136354877866086) (lf 4630814725) (lf 4630814725)) (lf 4228309015) (lf 123709890928845) (lf 3162439)) (node (lf 116558702772373) (lf 104466222547104) (lf 7584161833) (lf 3309935)) (node (lf 53328528777241) (lf 13758931085) (lf 13577312605488510992464) (lf 16912539772)) (node (lf 58826892337187) (lf 48934106603593) (lf 3187075) (lf 123157516910646))) (node (node (lf 92919001391241) (lf 34638710399027) (lf 1008928926708908190) (lf 3342667)) (node (lf 1253401) (lf 1630279) (lf 136904835670185) (lf 3506553)) (node (lf 11208532131) (lf 62127843418129) (lf 8121147495) (lf 138548666662936)) (node (lf 7449485359) (lf 53332287234073) (lf 3211529) (lf 13422362691))) (node (node (lf 1187975) (lf 12685107357) (lf 1892515) (lf 3359063)) (node (lf 50031738724379) (lf 99135754491495030974873608) (lf 8389533805) (lf 3506559)) (node (lf 94569275629730) (lf 102157552558725185994768402) (lf 8389615723) (lf 94569274638376)) (node (lf 62125695672361) (lf 119311307448473) (lf 3277083) (lf 136352864600136))) (node (node (lf 7674638256168252833928) (lf 4228341791) (lf 13208400242012120989734) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1695949) (lf 7584211051) (lf 1695751)) (node (lf 6715398561535624495238) (lf 1761367) (lf 1720442135784570974) (lf 11543273516)) (node (lf 16174686353) (lf 53332555817045) (lf 3178801) (lf 117661971955796)))) (node (node (node (node (lf 188423) (lf 138555109113976) (lf 188423) (lf 188423)) (lf 104465886920854) (lf 9298167940976811278492) (lf 3293511)) (node (lf 47832447000599) (lf 1613893) (lf 66528037642313) (lf 3441009)) (node (lf 10625756950164884619280) (lf 647239) (lf 13577312604388730732592) (lf 100065759117336)) (node (lf 102815948431523) (lf 66526963769431) (lf 3260675) (lf 138550679928886))) (node (node (lf 900803498022609030) (lf 94905178124558541550600218) (lf 53332690018385) (lf 3211601)) (node (lf 2214797335) (lf 98531217821735768159698950) (lf 1925227) (lf 3375485)) (node (lf 1368227) (lf 62128917192721) (lf 974935) (lf 102265050841116)) (node (lf 7449468967) (lf 119311441764553) (lf 3260687) (lf 15033172035))) (node (node (lf 1433735) (lf 16980091067) (lf 195720318353476) (lf 3490135)) (node (lf 10404369013426501148690) (lf 128106595147913) (lf 68727060930605) (lf 10470088732)) (node (lf 30239724199971) (lf 51133264076869) (lf 1007707) (lf 109962437656616)) (node (lf 97318524526761) (lf 136904298930329) (lf 3359011) (lf 14362001487))) (node (node (lf 82814444134824463330082835) (lf 12819325111) (lf 7584161895) (lf 3457381)) (node (lf 6375596059) (lf 1925327) (lf 7449960551) (lf 14228185172)) (node (lf 57727649128487) (lf 103367511405016791359471638) (lf 1720439936224313406) (lf 117659287601196)) (node (lf 3959840803) (lf 51133398294557) (lf 3277113) (lf 136353669906516)))) (node (node (node (lf 1237127) (lf 104465886920854) (lf 6510338139) (lf 3424585)) (node (lf 84023517546408279781031942) (lf 4899512325) (lf 136905372803303) (lf 3391859)) (node (lf 123705863938201) (lf 1695943) (lf 1007735) (lf 10201194520)) (node (lf 24741897609229) (lf 66526426882073) (lf 3350935) (lf 13893058618))) (node (node (lf 24740957888517) (lf 103366643761306) (lf 12986944728738600517664) (lf 3342673)) (node (lf 84628054144109948558278664) (lf 1035945575865442438) (lf 1958123) (lf 3473789)) (node (lf 3020202019) (lf 123709085524113) (lf 7986667575) (lf 13892812828)) (node (lf 12819226791) (lf 136904298930391) (lf 3162391) (lf 16912449603))) (node (node (lf 1187857) (lf 12684992669) (lf 195720318058532) (lf 3277151)) (node (lf 18143888236565) (lf 8560262138234951729288) (lf 7315497005) (lf 11543830572)) (node (lf 88859811084653856798556166) (lf 12544182333624451366932) (lf 2072701) (lf 117659019165736)) (node (lf 16174686383) (lf 1794139) (lf 3227943) (lf 15435874383))) (node (node (lf 46731190509587) (lf 12819292319) (lf 66528037642343) (lf 3408231)) (node (lf 12819095707) (lf 6241787981) (lf 1974385) (lf 15033491552)) (node (lf 792726454291169416) (lf 122609976533143) (lf 2072817) (lf 136350985551916)) (node (lf 1540260) (lf 68725987057741) (lf 3440955) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad434549ad8d8a1a924d5c41b070126a61c883ab0e49269e053821a932f0e9c4cb49a5925215924d1c0a50705268600f8021042d267e01a80c8933b20ac2b0499b8a5e11fc2a3499981b608f24cbc4970a8d2656214842710ed264e1aa835a8ba7174c0264991887a0b0c1b9498f8df6106c1c1498d874e0e8c3e4498b809a04542e9c5b10d66174a4c4c82b0ac9261e278846888330bbc17a84188c03180402645b78d1a16da4c2c3a307561c9a4c1c3a307221fea4c0c7a508421e8a42cc6c710b10d561aa845c92eb0d141ae46b98d721aec353897492ff0c8c18f847292fb1c0c00248df91be1ae24bdc03312de08624bcc54d0ac925de1d389758922151a4b9c6a712a125c61f5838092df09fc13e805c92db0084011847292d725ac24e84850ec525ae3ab84870f9522f60f488bc9183029406346a9805e01ba2a1c54308b1193632688c10ad1191e35486a70d561aec35e86470aca14941ad4377868a0dda4b4c21b003e00124b3c3310a2d259610c816700ba258e050821a92c305a410e495f803e008c1c4495d83da256e019818492b30d2c20e837292af15342b949558a62151a2c6c6b30b1a0002305c6a30c15254e29889518916151a4a7c6a90d561a5a4a6c3d9095e00d417148af915e1ae24a5c5531293100c2b2462f8c5e0bb24a3c2530409251623a854a92870edc1b440fd843a086c0df80fc9283059c10c493f926623f42b2493d84b607f249dc67708b124e64628456926f0f642578935806a0b7a499c3fb06b924c6292835c925f0a7422b492d88360e22495c567125323f41ae49278ac6249643585168bdf058c43a423981b208e20f2c2b108d507660f281d900b907560ea85ef0099248e33b84569243043c22248d58ac219de46a867692370ebc48d45c79182171a2e4c4cf0ac516ae2d585c88b6716cc026491f8116080248ec08d040119ce0b482188b43134c2d04283837e0a0a2d0c5a10ce520a62a3882908b1246e19884448c5318a41764919814a0e1a48bc3c70a9524561fe890e9227134c22c490f8742243a488c29d1149243e14e83629093029410d462b82c608622ccc2ed0b3218aa08dc11b10912436052821c91d7154c135853911d6158a485c5370a9a10841fd857311d21592339c67308b1193e363864e9213092c0ff46018b6e1a3430049078916133c2a3882b0ac52416050805c909b21342fe41dd83ba01720f7c44f0009077e0f781df00b9189615c83808b1f163c31282ec91b7029446d4903866e145a480c54d0ac523fe25c84568aef0d141ba406185a2018416645758aee147c2ba45238ab208ca0e0c5230a4e15ca0ddc1c10376061247ec6bd0c931aac32448fb89e2143a47cc08f040123de31382ec91eb086c38b427b8482080213cc27904f523ce210857291e3021c10042818502085a42fc6d310bd23be25788ed87a6152a475c57311d31b1435b48e7830a04bc0c3487b87f6111233ec87b0cf9239613b821a8357065c0d5426582960992471c14d04c91856346861491c30ab416d48df8b422376353854691b70ae41c348d98a9a13742b148d78aa61592467c8cf0615221644283d9061517ae0d485eb0ac5235634d86be91a712bc468c3cd0a95233e17082df05520d0a466c47908b9232e09383d7018d23260b18004918f053444a427b84f60172462c6770d36192a461c163042d230633786c081fb03f402e48bf863a0c7c17045d18b5617422f5c6bf0d3617aa414c8290ce522f60ed805c91771a5445cc6bb0ce522de0a481fe916b118433985a10d2a145a459c24904861eb2458c25d03fd22be2d08667088922b61ec88ab895e152a185c2e105be0c2c15648a987b2152a453c391114b0d141af48a387fa0e8c1b145cb8d6a172a450c7070009227e385800490db21b4323489d83c207ac3be489b83c205340bf48998dbe00122f1c6b50bc5225e045836a912b09640ff489390661a9a132c26503fd224637b87d500b919d63558674911f1b9c002488d824e031a445c7650b0a1d9a444c1270ec1221e0f58184910b022c1e780c491070f641e288008b7f1acc2df48818ade21fe3628664861b0c34155487d826607fa43dc6c70d2521e6135857289e713cc2768877809a0bb42d986b50c4d105e17c841690eb086410e8101015519b6337866c90e70f442a54871887e21be35c886d8d76199a435c83d0d2921a62b788678d8a1a4a340c6ab0d012196045886384ba0802430c6710d8b1b1c362485f904e07fa42ec6810d561b2a42dc6ab0d51216633e846890af20ec3524855884210fa2f9c6cb0d5617ca429c6cb0ca71aac3294851873e1f1a427c3810f8d1a7629585650d3a213636386b69097101c2b24849824a0172423c69d0a5516b6026802d0b621acc2d645bb8c32167e026859f0b752116201843e90870a5c1af4841878e1f1a2d3c5a70c9920fe205840f05f520f635d86b890771b1c33e45f18d8e17c241cc0ed01d600fc06680cb106f000402685910d6a16ca2cac0010b2716542c948358d3619da419c6bb0c8d20c603c8204905f000417685930d4618a2416c5530ac51676000859f0b3920ae35c88298d761a9a2f7c5b10d6617ba413c149000920963cd87a1053a0d6a411c15508d120860ad84f308d1207e1958401088920761cb83b10e49206e3f783970fe1206624584791019) (ReplayFast.packedGroup 6 0x96c39b48678ade219c2874a558a9a11d425187a7099e158435b86bd0d7e20ec33a8a398c5a28e422c4a5392022946435851093c709a44f14a4f94961374522c8350d7e158a517c537084215ba4f8c56310d6143a14cc3a106c6277414c8876921f0e841fd85650d7a19d432486b7053a12544878a45145e0d6c26d84c90a5214841a483550c5e27c40a1859c949b020c2038a311095292e26e86b494931b0433686bd0c921adc3278a47874a02c2522c29d092a115a521c1ff02961a32517c34707ea28bc2b24a4189ae073c4934881910210f2452c393114928fe1d283fb1462158251dc84b10de28ea4bac39312e928f61d28337022621ea084c0cb021203aa51dc3a90662043c43d44f38a2e144419b832b09e502c61fd83450a6e10844998375016210fa507c3fb0ac21af433a8a0e85ab0fec198856105aa187c35e4a0f941e07fa51cc4f10a6a14440ba8468946f07fc51ac14b114128ce06789f894631af43248362945f1af4324835a9097154c123884a945b07dc2eb4a2b82761172514c6d50e7221da4f6c60f140e27b443b4a278a5a151a512c6f30d0d288e45c8a21854a050c22e4a1f84d615c250ec1c50a21286e1d987c4943313bc2b84a1784b6096439944d5880a13542b04a15862a0c6421e4a13852a0a441ad4a11862a0c6c2874a0f82761162421c07910852836276846694171f9417d4a098a6215da503c27304e216ca09ec13d08b1281606e808e940704bc10c4a0183f20d242eb49ff87de10fa4fdc315063614521fbc62f0b3a07dc345435f862a0c642214305860a0d8a181c35d06060d7a072c0e506b90fa61a380cf07ee27ec1f449fd852a0a441af49fb868e0f841ae49f9868e0fbc20f83e893ef09842b540f381e203cc2b949f586360c642b749f3852a1a2a4ecc559084a27624f8c13d06aa1a2a4f7c55904da27b627a857093d3277c4f4845c93d70d2434549e98542183a4f3c58510292796332843e93c7054410c49e189e214d42b749df898a11624eec34707de0d724edc4ef098a14424ecc26f0ae5275e24786b490a3227c23e885093ab219c28849d3889e227a4e8c80513a21ff21bec37d043927461a289c4938f271c1c3458f8676163c31a467b8cf611724e7c12f029d02ae10c821d020202aa4e6c1410b41272e0b5888e939322ec28849c7814e10bc1c049c5874a020c1fe835c93871564479427b80f209ea4e0c559137526fe2b7885306e522d60e784d3066222d2479c53711e526f61e184a30a9526ee29a84f10ae126e62d28613056926de14e845c9367096c10049918c3e1b2a4b1c2210e5923de20f842510ed2146227880e8127123c22c40778692024c03b41cd839a00ec0d4483786920d7237fc811089e1a22379c14b03fd1bc6394844f0d0d1ba613288a08daf0cac43b46c784ca1a1a35dc189106d1ad60a08458856f0c5c2dd82b683e301440f8424d89261d820ecc277049a0a3c4b181d88d67078414746a18d421f72355c7c3075a1f72351c81d0ff60e7c39346a1872e1f6234fc69f10a21c7234fc39b07661c9234dc69b0e4e0ecc3e4469b87620eb438e423984f208e402e46998a7e26ca346c6ff00091a2638780048d0f1b4c00246838dc60012337c6f70009198637d80048cb31b5c00246578db60012321c6ed0009190637880048027004c002463d8dd2001215fc31f057d0aee18f82ba857b0c7c15e46038de6001215bc317056d0ad618b82b485670c5c15942b785260ada15ac29305690ace14982b28bf7180c2fd45e98c0617a2176c66105d90136330804c80031984000463b8cc218f230bc6610c2d165e34685968c671a3431d434f8d460d3a2efc6a30bbd170635185c08c271a8c309460f8d6a23da2c8c6b50b21182635a86088b531acc2d445db8d66176a302c6b30c1d004630280108bc318142f045ed8c0a17b2295c6ab0a55168e35585a28c3f1aac30f45d78d76175a2dac66f0b69166e337859a8c6319bc32b46238cde188a2dec69b0b790c2634d83088b631a6c2d8462d8d361a62310c69b0d05176634d8620897b1b1c25e43e98d8e0fa2096c6c7025901de36380768a571a8429545d78d3e14aa25ec687097916f634484bc87d319641f4434f8c820d3a2dcc643069d0c2631883088b6b18cc18442ed8c5a0bb2096c5d7025916c62ec812c80ef16f403b404d8b7201322d4c5b1009916962da804c802316a400845a38b4600422cdc5a5002100062cd80008b2f165c0004839848620e2313c395132116b618d8626802b00542d649b3872626ca4aac39712a9208629e882092bb12b44ae498388f211620aec01902b9026e00b809a82bf00640af434f852a0d3a19dc315067513ee18d84fa88570c6421542a785220a9a016c01500590ade00d82b6856b006c15a42b380360aca19cc3150671027e00b809e813b005c04e4039803a00e201bc01d006d0d0e18e83428157007c05540ad803e02b2054c01f015105c6010817082df00840b7481b9306206a217c321085d13f619184fc93630c8418e89b0936b24c42b249b3868a025c1ba4935857224d22dbc5b7009918062b88511039615bc28880fb03a609d630082748b23164400049b188961f724d7c50f0a2e13bc0e988768bfb1b1c2fe4847890a151a345c6c7108d173609980048b27035400085930b99189e17684fb0c4e)) (q (ReplayFast.packedGroup 6 0x11ec21189170f460e5415888730f420fec53689390c8a08443278376884712ac53b87a9084629f43d14423866215ec3d6847b078e108c4124a97891a133c548c29d07f62a2e491856894ef15ec3d684ab099e1ea2220c57b0f5a15342b8854b059f129425587a709e21ea20e5c3c702f312942a5403988661c6401c85870f4a1e8c1e3854b0af61eb4211817908ea02ec3c186e50f321e7419884cf124a15a40e281d30396073c35b86bd0d7e1b043b686c50cea18b4336850f09de14e454588f704b211020bcc47502e60b0405d87830af61eb437287990f3a09042c287a9096a153429c8331099e118c2b086b70d7a1afc36086c50c3e19d4316866d0a2e143c0e281d3039613bc220842511ee0adc14d82cf02f21182220c957088229c61348107051d20962a6856110d623ea211c3fb14e21e8201cc5870f4a108c3d382c102e60dbc244854b093e1ea4198857b0f5a133c1ca8495007112262bd87ad07160f5c1e887a50f420d144128432884715ec3d6848908461e842c387a514e2161c3d2839501761e0c29f836f0af61eb44c0854d0b0a1ea41988a768847108c32ac5870f49108e1c78345056202ec3c1853f06de10c4211448987160f5c1e887a1068a02ec3c1853f05620dbc211c4230caa26041b944238562122405d878302aa14fc310846a883b108c20e8876927329b423586210c9524964928568904b0a7424682c1099e0d441fd8939104922961e1879a877f0e2c2bd87ad114a0d8c3d183fb077e1e924e5c9b30e6d24fe27a887189de21da434c34507f624fa077c8710ac902ee07780bb06de272c4344a7d8af61eb4267853708ea129425787a70f360cc41588a7c947f0cc424088fa939715ec3d6854d0176161c3d285850f5221bc4e585610ac6100c1fd82410e6e28e648e87a09397153435b86c5145e13c44e587a6935f043c422486f8af6133c3d648698dce21d2300c4a508e502ee05d84338b0a1ea216ac079040502ee3d188690f4202ec3cd83c30c02152a05dc57b0f5a15342c387a501de1c6421984cf053a123451f80bb05a921a62bd87ad0f4615342c387a50dce0ee42a584750c021e6c198886f094a1e9c15e84cf09e214d41c088fb083621a2437c7a30772152c30084ff153612d2300c4750af61eb42a682070dca1e7423884a30ea61e9c26784f10a6a28e433886750d8a1a5c3004583899e12344934471878622aa16bc83d120103be2c384330af61eb43d280ef07b20f1c1e8879b0f461e841fd858513021ea4198843d0cce20cc53640ef8a9603bc0528585070e1ea423882d681df152c23a87a5086615ec3d685830f4e127c25184a50f521e6c3a98331099e00e654889af0482260401c80698ac221bc21e403987da100c1fd87370f42022408e80c901de01a401c49af8f4a0cc43d1857b0f5a1b943cc879d0ac627c449386b70d7e1b040d786c50c5a19b44c088f3153210f407883ff07e226ba548c57b0a9a1eb22c1c5850af61eb42a687a90a961e942c18aa10f3529c61f6840306d2022439b498788ee14d454b461d88ee261a238c471043910ce30e85870f4a10cc38c838b0f360e841ca87a10f460294424838504fe218621783eb85e20fac52c461d8b0a1ea421987190716152c2c1c4a30f4e18745388a9088670e2c2bd87ad0b061ea42c387a50a9a0ebc3cd854b08ea12bc25184cf0ea61e9c52a853509e210cc43045838716160c3d283af0f3612a42a54861947221842b74aa7933a151a552c6770ad12a8e1f6857b0f5a161c3d28a2f07f6100c3d187a10e6e0ee40468368954310c430e853509e2024405287a313020ac41ca8a2f10a60de254fc08b04052a762788a5294e3081c2bd87ad0a76133c257875308ea1b943ce8a390ce219d4362869709e215343004a398af61eb452584590eda264609d88948c3b15ec3d6846308ea0b5c3d1853b0c3a12bc3a984cf0b0e2604278854d0ade1b2436688b90c4228e230ec79f0dce187409180fc8c3b118c16b87a30f360ac429d857b0f5a11d44c8838b07ae0f443d287a106620fec30e82d3004a030403c898114e118762bd87ad0f420fec1a2861d106620924c8c2b10af61eb40638587004a1e941ca833109e215341698991145d0b5e1e3857b0f5a1b9c2c387a5070e0af416b84af018e1d4c08e8a5508061cda54dc44f111d208e23e882295330cc422140a9870e0e0408180a8952f13c4233486d90da0d6a546c55515192a561a28372952717641664a91814a1e8a547c4f1137615d42aa88f6951b155c43b4a8b8536115a544c42111ee0adc543c29b05992a162ab856e8daf0cdc36b4a8388d21e9a540c4d30a2129fe210843c94fb13c453dc8fb0cfa119a53cc2210f0529de27888808d0b119c34286810c621b2c1b98a758a4a28ba539c25d0cd607fa538c34506ba0dcc537c8330ca1231622b88c506b529b61a283510f360e3c4124a6b8a920d92534c9d5145d19ae0a4888e8bb31764335430d861a0da2533c83b08d529963d2838b0772260421f4a638a561af2494c083080e24a44254a6187720e020f6c1bd026a06620eec1ed03b9297e4e4845694bb053412981fe8b770acc309862882a711a423381530b760aca52dc08906d129661558364920b25bc10c821b02da241235ac4cb0d6918261a5834d105d16be15386090b5d251e045894694af) (ReplayFast.packedGroup 6 0xe3423786490ca624cc2bb807901220804120890b04d2083c47a446f871a0fec210854d0d7a19a43658561087a140c517422b82921a1a059c1730a821a64103822b0bee1854257854b07a60e2c469845f08e20b042bd80b30482096c1258285037600e410d82190ab202440a886f708de1fe43f787d30dea1fcc3a088ed0a6e1084278840304da09bc44083370b6d11be12580390ab211bc40188110a6e1084278857710a615ba237c24b007215641208a4907f61ff415985650a6a13c435b883b08dd1bde3fd87f1157a1d141a28ac4816712bc34c857b0a960f4c1c588d308e2080404781ff02921bdc5688adf0d1a14dc059469d83e61a7234cc4710d3221c43c686e311de14dc49c878f01662b2a438c6990a9a157c2388871159a242401c826b11de234c4e587ef11da2a8e12d81fe91db1d043f8810f154521c634c84af08e20d444e5845f11da153443887fb068a2b74571c74504b629ba56ecac51252092401c8a5d0ef121c629c80b30f6a1be43eb8adf0e8621c401c8add121121c608783fb0a721534135884b125221fc35b86c1068e1094362866d13de15c451e881f10e12b7e12d8ade81671084059469988e22b8c46988ab15820f4c55e857b1006108455c86991212194c01c86cb15cb09ac4e14ae38af61e5a570c4cf14a52b7e0ff8add8292198256dc1ff15b3052444c4ad784aa0802326c083080e19341ae4ac58106101c4d24a6f959e07fa434c1490d05117e2c2886881731af405bc67508bd02ce1a280b3017202dc537893290d3161c5568ac90a9a2b1456988d310d21fd256ac1ff15a705244504ad18e1e17bc3444acf82921a32566c14911a619ba434c38d10d12b2e469878a81670e641fd80b28def1bdc2f7866e958b11c456240b3887e1994333864f106615dc059897494bf133c52f8ab692f725ec0c24ac98b0a15ec40a4ac78b0a2032537ca6f0aed2b162c287fe958715ec3444ac18af61fe255fc58511412af62bd880a94930fec1208a4912f12aee00e802103092ae60a48688956f133c5594ab58a72281c2d984250ae52ace23b84589563161439545098a6e108432786c50aee083c47945058a9a10845588a2f0a1214140344ab18d921b3c41e866d0ac2143421e4a97899e153454b461d8a6a1872557c8d30e4521a60ff8203048201e44344aad8b0a201a555c5850fe92a8e29b87f10ff21d04210840310fd17ce29b809704d629542f988f2952f158453cc53514f1171e2e380be950720f446c4a7989e21adc532c83b13a929560f9826b0429275623b84689397161c4e589d50fe20e643f749d5874a0e4c3fd49cb8e461c9c1c6872493030bbc18e831f055a0b6249cc7170b0e1e3c1d283990f1624e43c6496d806a061a1b0c29505220d824a4c033030d24ee36b8509097921ee35f862d0d6e1b1423b84f111f610dc2b7487582d60872437c40712e9070e0c0806d030506ee0b481bb043212942a58875038614660b484a510f621bc28c818490eb05a4252860112da0aec1ec8874915f100c07748a58a9a25220ddc4a50a960df40b4886f030a06ec28c887b889a13f21bec16906fa1802437c01d03dd1cfe39f82fa90db21b421e4685856214dc1ca84210d091e8e12182348f3b24c42b043f387e6107c21f4799866210f2373c57f0f51087e0f481db12de0174050821e8cab02941dd83868b8b24ec46c458d87e6107c21e45138b1a181c1534441835a111421f806701f61692219c5df0b490efe0f58180859f0edc1c042118d4e02c645c8a4a807302c401c40bb915e15a2058c241155607fa01cc57b0f5a153405d8783007208443a986e50f321e74220827304e20b3c0e281e103d61db43d4858709ae1e942b18a790d6e1af435f86c10c9e1924316866d152e1e841fd89cb016228f43d184710f360cc414c84ef0a250b3e05d87830882083429c82110ea6195433f83bf08ea12941678a82877f152c01c844104d21954333857b0f5a161c3d28a790b0a1ea41df828f04b61cdc0878403135e11144c0833111490efe05d87830072110432a86670af61eb42a684330ac61af432485870f4a29e42c287a90d921a542e2827104e6083c108879d020e1b9c3d089cb077e28f443d80bf00120cc400a46e7817600e408385870f4a29e42c287a90af61eb42a682110ea602bc373893914ca2a5c4c089d5154519562bd87ad107a1952220c57b0f5a110432ac901086721bc219444181761e0c29c857b0f5a08443a986b70d8a255c2208655086226041dc83c30f4229543cd4aab842219ac3a94aa98772152a550c3b906d12a6e2a784cd0ac52a5e10887530b0e1e94469879b0662123428b4a7d88ee072a53cc2110ea600e405780bb0dce0e941cc87a112721e8a53bc4cf120129b626e876c94bf19dc4804a558af61eb42c28a970f51272e4e5803893ab142422149398772234c2a584a5057a24e24e5c0790106272a43fc57310fe10fa49cc3b90151245e4ea8570904b1b24244c8b908ad108e2678a5e842300e405d8a78839726ec27889d48073072c3a980390f3602ec3c1857b0f5a153429c821108ea12a425187a90f4e05542788a5508d21a043658aa284231c6401c88a90f35072e01c879b115a1c6201cc71900721d4c32a82110f4e12940e587a30912152a0e5c21103961e9a108c0bb0f0614f4160857b0f5a))) (q (q (ReplayFast.packedGroup 6 0x1ec4377831f06260c843f084a50a96161c3ee81ed0fb229841e383c30faa1c843e183fb022507b602d8af100b60c8c18f85870fba108427287890a72180435b86c503da255a17bc5870fb907b6134826b0f3e016c17b8a5d049607b411d405b80b61d6a39fc3451349180e158837289cb016c3ad8169094a25fa177c3c70705016e177805b0fd215340b784990c0607fc44a8241149e1dca20ac2a108ad0bd64d1872081cf135c2b140e381ce038c21f42ef8fda097417a82f705de23f4390841511e21cfa20ac8fd0e421fb40b784ff05ea0bdc17780dd14ca07fc1008a7101161054272856a94cb16043f648fd80b6089c3f4486b823a0a3a072c0e301c9139e29289e080b7139c02d857b0fda15340b787730d57123c527451d8266053a02dc05b0f1215ec3f6854102e609040ff86ab0ee609140a787ab025e29a202dc51d04822bd40b9820710d61f8402d84a30f86147412085870fba15ec3f6816f05ea0bdc177824915ae1cfc48e87d490d714e42bd87ed02de120c278815510d61dcc0e784d70a222994349486b8a3a0904355451d840e15ec3f6854d0b0e1f740b9816f09fe21ac3f0805b0946299c3e1833114821472435c57b0fda15340b788fd0ee6096443581fe91fb13c424181cf09ae294a301c1330c051f9614e84cf06b623f42b046a1810e24f228ec77309cf29c444a416f95f605ba145c09106f105be3f2858915e60c8c18e84e70fca05bc28e828b0fd21fb40ff813b14e2180c3b9844f02921f843ad84dd0d412bde12b820095eb1dcc355c6f30c0505be3f487e502de1d6c25084ad0fc214bc2c4857f0d561fb4353883d15e323bc120825911b21dca0b7c16f0fd12bbe04689b294e3052c30149a3863e0c841c58af08a37097447c416f88ea1f9418f83210446089c3c4872115e61fb42a6851b0b121f7429689a302de151c35286a70d5e1b1441e866d12f209045388af70fb129c621088f314e210fa0b7c31f06420e2c0b749a385ea0bdc17784030e7e264604389b289cf2bec3f48af509861f9418f82f706420bbc24985890afe139c296899108b222e43538aef0a8d1a86249831f0a5e260c45c8223044e1a9c3c487210a8e260432a86a082df268c350405b80b625fc227816e95f716143f24af987f6235455e4af58eb6231c57a4af7814a0e2257acaf305ee0bbc2734af38afe1f92423c39b0a8d1aae3e186ab108d2bc61cf83810fb126063ea838b074e26043e14aef87160e043504aed9552234415d4aeb8eca124c40949c993922aca0a1c48f02860a942304ae980f21e720bdc1b7035e05ea573c83b0d8a261c4f082af13552b7e2a688f295bb2b7423e848f10192b763b284770ec5299e24784950f9911862678460906f299c352441785e6105a03ec07d106d272627889c895af0a742bb4ad190562362566c4790a8d2b2e1fd83a3154d2a46134895693f70fec1b145eb89ba05042f549ed8ae606e42b7487189ba21c23cec833107a1e724d8c87d0d05170e046836c813f16dc2e1809e883310644d849bf810e2b5a45ac4a911a10b3631182cc90f700bc060437f8a720dfa2ddc53510f515de0a088b489d30a4c2dd437d894a0df203bc07d00ed03e61fd854d0aca1adc3628a2f071a193c1a2853708420dcc35e864906b61b04336862711e606e42bb80f90636005c21f843d00ca169430982b505fa16a431a84f10675138e27182f309d10fde14883f686ff27d44f64361862a0dfa14cc361053113ce4fd84f288830d7c22048b5893622d2485c291121514261c68508932b11ec548493f863624fa36bc3150dad107618c841c8abb0c644ca43e98aba0fa247bc537137d233e18c88f6917f22fc46745bb863216ea2f9c5590be5144e14885128c130a543044a298e7a28a211cc24f047103f642980fc8bdf000c2f7494b848e252a131c263146d28ce2ae8a3280ef07d403b4abd88f624ba52ac53914a927e62ab89f894130e4450442b780360ada556c58715592aee0438686857f008c15f42bd80460af23d5c0390f5528361a383490b3a28320b8c13502e1283630c862f0566283249dc6770acd1436028802f015a031a1bfc50d12750dee1bf837b05b52abe0f4894893a7274c40746158c2a07a40ed89a69517058c44f45bb8842107c2dd461582d2129c30a4a89907a1582541c4d30392144230fc43109fe162a089c48d06620ebc2a684cf0ac201a435e86bf0d82109430f862d0cda143c22284ef09ea044c5444a7d8d021b2c4e042bb80460aea4d3c96f134e0172534c2770431271e53083eb138d1a1624084f10d09292609d8ab6948b23a44e049d595061b220e1c191097900de0e18036939705244be437d86fa152a199c3330885079623d81e492f709a449cc62b0d0d242e14d829f105d00de01b818282030874080821891eb15342b74871853a21c2477c8b70c0523b61a28407010624aa464c8b70d1122061d78331017521c6491856690d704ec37b485f86d60da414b83ed15150c36186836a90a7007c010821c8177043c20180ba8def133c5228ab68cfb19f428846998042232230acabb12f511be29a84f1099e11dc237851104d21a4c10c883b02a22752281c86b0ac1117e23b84f114d102ce059845f0e5e097442f445f8166117c477872688df15342678a7c88bf02cc238872508be2abc2108537068a) (ReplayFast.packedGroup 6 0x26244cd429f86520cd414f495187562542229c3b908a62aa2589c4cf110121be3f483868f6b020c43743f987f22c4a37cc3ab074a2022319c34706b907763eb863280df077403746338f6a1be443b45cf8c66173a5a5c4cf0916115a4fac9f50a9a1faa57dc1f7031a148a037c03300dd211e248884692cb22dc32c8afb010e25925a4c7d1095a00d44738688968f04bc0554855873221525a2c13312f92d0e27b8570904b11dc412425584aa094c39941c18ab2032c21281c10f45099e1338b06899b1384266862e968302341864b3f90a617ba1cec39d0f920e741cc87c689372cfc3b1849b0f952cfe24084830ead2cf620d8a60941b054430e45d9862a0c5c2ec45ef8bde00122ecc4430bb20b4a4e3c25512391dce055865902d61d1a2e2c3b9138d0e761d7839d0ff5130626e85c488a311443b9431386262032229c7e90151006e00d801908d503d626d8456802f03d403a80168273130409c845292d3095c45b896892cb19ac0fe49358ef6113c44c46e9868a1ba2008c081002119ee0e7867a904714f4411438d871a25923ccc4a7126918fe50a863e8dd31484506429f8f321ba2008c29f00210cb618d832c965705cc59549c988ee27224dcc521137105f6240817c90b314d442c49658a6e25920a3c003028d24d61e28934929b006c4a641e58a7607920d5c2530355236e1db88da9677096c4d8487b824621ea4c2c43113092ce612e88b68f631ec457b4825904a26ea4d0c09106ed16f64d085bc966f101426d8560966b28ac1014911891a115a1c7c38f12212cbe59787ca91ef1f5c1a2831706360c6447b4b27917224ba095c12b02bd2bfe1488456946b2bfc3994949963207fa33dc483164d00a651a877c802300fc0a28029002219ea0b3c4ad03ba25240b38180929312b40ee894900b92cce0b1818096632c9410145cd8b9a080a08dc3d50236030c06480a111752cbe2278642965b26ec4d6899a965704ec58c8ad309a6260a594ca01105d0a4e149846689130e9c14e854709121a9a418c13b10612666278847715c10be617c8998964f050426989c8964b24143b34b23825e227a590c34507220d7206bc3e70692035a58fc12f11312c6658c8ad9829a2b6258ccb190e9d2c762ae87fa813f0d440474017802e027a58dc62b11312c660a5865681730a7405c8560962f04cc34648fd91fa1d9a3d8c267116e2aea31fc59f119e18fc3d84b15836a11a2074c03b01d12c4e15083629623155c20f8572930b0ec44c28722961f0f4406248ff892223fa586c3bb01892c2e45b865896131cec2388742960f22dc3374b0587fa19623ccc31b063215d211fc421072a1e6206dc23b01b608fa196c6d709f616b4348832d0b3d2c0e099865690b313c442c4b0182762aca374c93f151a15c2132c26512f903fe374877c81b703fc06d4aff83fe052c32c4afd894622a257dc08715ed06ae0a581aa93ff15643d544d58a9a135449f406380c627fa413c29d0ee1031606280350515031604580c50406007c41344e789ce0dd257cc547135a278210bc4850562085a57ac9d70a8d2bce00e80c490af215c2a342178a8e085c352428b81160c3210bc64f0516085a578c7770ee21a143be447d88fa292a54ac137043929c612b81fe80d7029406280c300d603f2532c42106e927fe033844283c7107c4ff41d791be15920a3c14702fe075c0f1805c842f1b1410b4a5188f2237a50dc1490cdd275e33686ae842f193c41d83730a4a15cc10b846a937314944dc40e581ca10fa0dec80107a21fba0b8c219037a05c24dcc92d0ae50a5614982950f6a10841b9498193021dda4d3c01700360de245dc01d1175268e249854693031084504497f848207f24b7c5530d150cce088833292cb108454a494d862e26e21c4c42f0711246607c875c850305b414049058292227a47ec8b7113d0466091811900b923be05288e4917b00d418548bb8062017241fca510ac51fb629a85390f211fa625284af05791f8615e89188fbb0eac50d42ff85fe20123ecc7d90a5e14c43fe47d9900214ec40747d5891612443e647c385520bea3d8c33b08791e7e0b580aa8c2b1d8c2278656842f0544134821680b7016c30a478980b622f23b9c05b107d087e02d821e8eb7016c4d3472180b624120eec05b03b908e602d823885f7016c17d41d980b60762377c05b12dd16f602d896481fb016c07e41df80b6077a08dc05b023509e602d827880bb016c02e44e5852e0d9a20cca690f550c8e26789f0864312942518756863f128c468431d89a6275a189c44f11410bfe227868c85ef10fc17f844285eb203c255880c85b30e9c2a341ed894a21ca0becabd1176143a0b7c4ef0b79016e0b787ed00b60974477416f82de07b43f484ff0abe162c218805b05b20e2c17a89a30e4205f404580c9006a0c320bec38b00b607b43f4855f1302106404386a102fa032217ac16f09fe07b42af858b0fd2049c17a42d980b605bc0f687e90a5a1534483824111dd07b617b816f03da016c18f831d0a9a13c418987d90d0a28bc3e186c9095e22e419087d5079a0b6414b84cf08ee115a190c54d02de07b427883130fb228bc367866d0c621b2441986850f86016c18e8345071a0fec523835b0e420a5c4a64313863e0c841c0831f064229843ea854d03da05bc1e187c3099e2be20f6c05b02de)) (q (ReplayFast.packedGroup 6 0x255c2b88191019e106c1968299101e003c1c583a307621fcc394808b06d60a5c40c8461033a2492007c55311aa1adc2fe87a3019e1b142b88afb03821b0433686c30bda100c26b81d7088a141c08880e1127e003c3044299901a2354360866d0d7a192420187df0e0215143f984510f960e84222811101be0a62228c80d08e22b7422845459552298423a87e908a329043b144178fbe1ee438083e984d6135c2a981f3120223ac42686b70d861b0406580cd019e17f436285ed0856148c57d81b30cb6197c33181910b3a183c2db803f08120744197800f8b6a003c0d443df84461d8a0cfc19f0b12201217ac40710e1067e17a85ef04ba204412d8747080610c41f4872909fe09643bd824b0f4e090404787910f72252c35b86bd0d7e17f4362867508a20e2c1d183ad0fe61f2c045836906d6105c14b87c307be1374299855303e609ac2918957036615c42a28191086e116c2d6819f061111464a586c10cda1adc36285fd0a66100c27f855303e61f7c3dc870104d607042918957036615c40c8841f09f60cb434884450222167a1f4c08f0f221614112880e85eb161440741718b421a9a086c10d01d9052e1fe8920811f023c2e6411b847625a40b8408f8236204412e81ff011e052c5a3897c84cb192442a414b82360994408825d0ab207fc100807905ea023c3ec87fd101e1f7c3dc87011322022c3a387f30296272c4be83450ef61d8c094849313461a9435388331172288c18183e90d6a2ca2132c811011e1ff417a880f07220e7c3f988650e51046e04787fd05ea203c3818265072e0e441cf839b100a1fcc39487cb0116046c101827d16cd099617a880f011e1f6413286bd0c92216c2a3847508a222543b18819077e058c4be489585ea023c3fe880f044e1ca435082030e8e01e404587f30fc3101c590445185ea023c3ec880f04ca1af442d89cb13461d8a132c7e10aa609942b1814b08a11f862a982f5101e25f4551874710961fcc10187e101161d8c11387288fc322dc44a82410ac6114626e877a84cb09145b1408f85ea203c132872908a21fcc1d587df0f721c0c380808f040226cc120824b04ba09643a387a710221dec20387e104d21bbc02f89791252293435b85290bfa2bec15286088fc3023c5b445cd8b9a1e9a047c97d05ea203c132872908a2023c12d87e088a3099439482f5101e17343d38451102209744be87e1916e089c3b145cd84ee2d9c484445188a20ed44028aef0e8e100c17a880f076e0e2c2a982470b9a14b40eb45cd8f960bd4248880e88a325f42f78a95014e17344be807915de1d1c132872905ea203c120824b04ba09640fd87a710221dec3f083650a5a22ac22888049157154c09487df0f721c0c38083b1107e2d3c3b1847502c61e240c0483f82822d523f0c2f5101e097440882590ef6090414b883f05521f2c24887e0907f0a5c12c877b04ba20442e681fb0482029c17a880f0e060aac3f088190926059c3b147e189ba248c46c45cd8e061732132c2650fe60eec045806a84cb1f841e08805078a0e2c17a880f0a5a23bc3d3870310921bbc13480a5043a26443a3883f102209740ff82651396273a41fc3fb057a15644a582470d6e1af45a786c50c9225ac4dc835d00f221ea3f0c70310921bbc09180a5018e00c43f042f585ea17be5a281fe85eb0bd424dc58710090bd6120843105ea1fcc125825b04ba09643d3874710221dec2a983fd0936161440688d50d7a19242f7838b13a21f2c51d8729078e1ff43f2c3450fc917be2a588ab08ea17ba24dc5530f721c043b1849b0a962b1c23a884b039e135c520883f09ea1adc27785fd0d8a28cc36b8b0f84de070224dc7630862161440688d50d7a19244e887cb09362d624e8c3d90786274439445ef90e21f2a17ac25d04821c0c4088b65161e0bd41dc85ee85eb2c3c39488d30f9615042a582f516262d043a34b65902209043b1825b04b21d1c3bd8b650e52022c1428b6984062d9e501897c96cb2b1c46a84d70d7a220433a87cb11a211d45254b638ef6052e0a5897c909b08d442685629223133c4884b51905615a2187c035094e060a0b7c559032205ba156c30f0559235620189b48d77235423e46098ab208d429180cb019a1aea18fc6090b0a0c7a550c3c7070d27564ea8ade92772d4446ac4dd12750c7e3fa860d063e1d944068b63159215340458aa116c20fb423e84dd11a92d8e3ff8765123e022c5b08aad101a097440a8adf0d9222e423e4b618efa096401481fc8c1b0f441454609955616141e88609069a1f32304c3d111550d36160828a81eb0d341a58609121603d22f4c2a7032a17a4306430789be06a4183845a89cf14dc32786c509cd287e2ac8a1e96bf101c2b086c10106169c1b148558cd2215233bc67708f92d7607c8aac94c7298c2b34b5b924615825acc331148126d626b82490ad1153e2a784c90ac1182e305863884db20cc41e89b481ef09bc11a80f70ae502e626e80b8836709b411981b30ae12d5e1dc836496ab043c201824309ba154c2b386c30ba217b40e68839038f06240e381a696a7134c4e4437386ea0dcc04c894c93c720ec362861d13c626ea0d6c56f0aea06b45464b51892a292a5a7c40303ad051e0b18146969b15ec3bf4af3803e2bca536c493149d26262a3882b0aca15a42a98a6c866b022c1e580c88653) (q (ReplayFast.packedGroup 6 0x1541ed834302e2008c00e83d905c100860018055004200740b8818503c22264231857b0d12153426b815500d2190a0aac055016605c2034c00307061a3402a846300ae13c4283853d0046007c198868509021984496886680af01541ed817100ae008c01085ad097e13f202ac38302e2013c011801d000601540348643079a05542518585117d055600183830d1a01541c38661084205c4283853f0cae0554155857b09e21a2447a86cd0c421872034c00302e20aac0348ac2855716740b8406980aa15140018657092a0b041c3866102e20e0c34682ef0a0e008c01083310a72153434284210556133c03483ed10ce13ac5358472870f05c4011801f07720e1a2a2c00307061a34011801f07160e54228c3870cc10156001865700ae0154027889108a2190c0b880230006007c2bd8abf0d12151434386d30db72a8433046d38a9a000c1c1868d07f60e843f24451800605c4283858508a20bbc1c1804f0686008c00e88e08d73092c3d5417182e21c2a231c3db0e0d046e231811a8273118c09c400f95fa003a187c30f001d1896312800e8d03258400741ef83de003a33cc8db001d0a06140800e8ce721d4007466f8f3e003a331c673001d18063cc800e86430c8400741ed83da003a0bcc179001d17362318adc80b7016c00745198a32003a1bec37d001d06ee0dd800e8b6b26f400745ad8c02003a2a8c721001d05b60b6800e82cb0594007416b82d6003a15cc2b9001d113e227800e82d305a400744b588c612d2250c4a1001d1296252800e894f129c00744a38946003a239c473001d12ce2318818889b113400742bf88c60afa258c4630965127e23184b0857b118c15e4389893e003a179c29d07420fec46242ef87060bbc36d85ad02e21c2c0278023003a0bcc37684af117e0f6405942f387060e2437d82ef0db6000c34685ad05e61c1c0b8870b00ae008c01084fd0d0a1804381438987060bc402a8023003e0e221c1c1710b0e1c2a177c5ad0e0e0bc40b8870b0b6a0bbc38184a30dda000c2a881710e16015400e8003003e232c346842f0662257c37d8421072a0e0c1e8866f053a0d1443683fb0b990e0e00181710e16007c00e88cb0d1a031c2bd811d0e1e19642a684cf080601a2177c5070a7205c4385805500460074001801f09e205542a286d311960bbc346842f0dda0f641c1861d0df61a0421086cb11ea17362bd870e8b6b16b4383805705e613f417880230042000c239800f0b6a1bb42a882ef82e21c2c02a8023003a000c00f88cb0d1a10bc34282ef0df516d601181710e16141c00e801f04422214369445187b211422d6c17109fe1c2c2cec003157d154622885068a8b0884283445184421a1a1edc1710e1612ac010801d110d0cd61fa863282e3141c001801d02e2013c02b805507b622442f7812706690f6e283817107b61bec00185ef003a007c1e0888c87b7141c00184510d4e20cc1ed86590d7217ba228c59d0a0e14cc2a8854687b716b43698171024e007400f80c100f21f842c0870e871f0e3c449884682e3167428385330a82008c010801d0006007c34685450b6a19e433786e307fa114414b82230aa21b6c2a3889b0d4e1abc36f8833107a19b42e686630df60f6c5908079018207f4083813b088a05c41928707095a0b72331c0030cde0f1414e86ec88a3114435e87010e1e000c33c866f0d1a1b8c2ce85070a6609742a885470d4e20cc45c88a300f228ac0fe45518a0e088c36d8021003a11d40c281eb0aa1114600186790cde1a3437183fd0b6a15142ce85070a66008400e864910b60d6c2a38345044611d437d86db08a2198c0c247018a9a000c33c866f0dc61a341fe8507004200742b282491132226c11186da8dc7000c32c85b50d73047400e801f010e030233cc5b50a8a0f3c37680030d1a167428385330cf21ae42e64679923e16d600185b48cc707ac38345ef844a1a1a2e6c0030496097412d888f0e1e252c32c4545800615142dac6870b5b089428345a1899e143a2a2c0030a8a19bc346859d0a0e14cc0118021003a007c0638af3020e047403c865907fa16842a3822308ea1b6c0c281eb06161f522d0c59d0046007c35386af106619b4590898f087d16761c58507003a000c00f82250da6031c2a281270cde0e8c346455189161c1a2a2c08b15e5145620381d68a0f214c371449b88f2068422c445180060eec1e2866f132e1bb2199c55301cd024e33c8092835b0fec46b410b8662163411f84210802110c199810b127e06b428a4417878a23021efc27704750a661dd8368838315441f88560833f156443c40e7848a039a047c09714c901de0668076801f003c0cf880d0bde09643bd825d1022096c3a3824b0f4e023c3c8826b0382201446a88e915bd070604787910bde092c3d3800f0a7e0974408819f101a154c12081c10b0e241c40741c1801e0a643f9839103810a6614c8127011e1e4400783350b0e203c1cd87cb006a0f7a14cc00f011e1e443948225101e0a641cc849a853317bc12e88110e52023c3c8824b0f4e09ac007853f0aa6096c3a38299100a100c210810f10fd0a66394808f0f2208940e0c587101d003e3fe85ef04b21dec12e8811033e203426b824b0f4e154c047879103e6096c3a382410fbe1ee438087ed04d6105c20188d50d6e1af42fe86c50cea070429181b30f46) (ReplayFast.packedGroup 6 0x11262248020888f111c010440f881e0082208c4110041047e08f80208b0f162401043cb879600821ebc3d7004115f62be80208243048401045818b0200821e4c3c9004115e6128856a8aa3113c32044fd86320c6c30d86c511e9059e2a0816709fa00821e9c3d300410e762af854102ce00841ce87d309fb0e9427e439d8a82059c2528319062e234455487d7073a141c1bc8091012e1a043c345078ca61b2c4fa44fd8a82059c010855f07f6138e50a86650d8a27d2258c58700410f162bd87e6861b15e43f142ff86360c5c18a847509561f8c0ecc4cf14f5059e2c387e6826b20ec08bc3170636119a055c1690155039e1dd830c8043141c0104039833609644a44025895a25b2010c2ff01ce0084228868c8043045c03c80250e4e00e427e87f10df2039c27188090ef20bfc0b384dd08f21e941e286a71172008449784590e8a1a343e4813b095a2abc1df813502c207621e2c039101211e429780250e4e13f43f886f90a8d059e271877909ba09140b3868c804320f44198249080e008208bc0391012009439383c50aa21d1410184e309fa1fc4203877904920094393803901ce202409d84dd022e1af433a80b713060a743e4843309611546567893c89fb13f4577874489fb13f427184dd0ef113f6002877909c6092407380250e4e00e44048167078a11460a4816509420efa0b3c4e30072202448086bd10b619d429680e7004a1c9c3bc847908fa260c2a3876102760894351869b0f1e059c0538450896308943c744098292080a1f4c2fd054e182c19c424d8a3e20a2073c68d00722024403802501ce1f2434d824d0ec22b3c1f48aa30e890fa61268761159e00e4404849709c61de426b824903fe092c3d285530ac61af442d8a2681cf00e440480250e4e039c56783c5844e1d82073c0e705ff1d84126c0250e4e00e4113880881cf2b8c01287270072202407382270ec208943c78163155e055410c40e78072201c07384b1089d039e3bc84e304920934253803910120094351838b09c61de448487a50aa6039c57386b6849b00e440484e3004a1c9c1138761094e14bc48381ff0aa6092c3d2421b82ca0c3a108c55301ce20ac4cb417b83e625ba08bc56909c503ce09d89088187092c100402581e600943a28acf0d41009601c8809004a1e3c29984e30ef2092406187fb0aa203cc061877909c60924012878f022e0f3c06241178ff6138c01c88090a9a1fc440d8407068a269403c8039101214cc271820104961a743d240c38ef2138c12480f3007220242a680250f1e14cc06185650d7a216c08b817b042200d41e282b9018a0c2a108c03910121f2458689770fe105ee08b84e3007220242a687790492030c2b286bd10b603cc012878f0a6611d42538547071626340bd411789c600e4404854d0ef2092406185650d7a216c35b86c5107603cc012878f0a66084408b84ad05fe201a108c03910121f24242854705b20e2c0bdc0c50fe1045e2718039101215343bc82490186159435e867506de03cc012878f0a661f6c3db86fd09ba260c09d890912da1e940f583e9100d03ce01c8809004a13f43c740c389c60fb420383830fe10096271854d0ef2138c4c88745049200e4404802504062b3c12640258ef2138c4c887450492009405287fb0072167440440c18422268a012c77909c6009412288e50f4900962718039101214b42a687790f6e1bf44c88745043609a413b827d02aa1e9408c805f01e6171410180c301821d8409d838b004a00c43e4849d0a8e075c35286b10d4e101c20486c50bc220f43f8857112ae2a6c1dd817b163903ce2718039101214b42a680af0ef21f6c3db86fd00f2022c34687f1025219cc203884b0d6e1b0c36285d10ae213e441c80f30ba6045a2cec07901161fc440d859c8b8b21ec0aa821a8b3b101c39f424d8ec2093452745518f92152656888468a8b128c2a5443382d225740aa866285ff26ec106861c80730bfc55680390cf6141c3bc403989e2138c26785350a9a1bf43ed876114de090412582591332240437b80390ef207440e486b7027e20ec362861d1376287c4f0815d01f610ca283c259148513f61118760882b22e420a44e39016097458b81fe897f0294339800480d70eec0354481827208ea239c47903dd02a615c80a888c72bec02a445184fe230a209c663141a08620d2c05d047906860d281a10a211036147823d01b2097a1edc3c315ce16d21c3c38715521fa42c385c4870f0ee4554831f0fd202a453080a30b0e21821c1c08b05310c7e1dc886f15510bce569890885df09dc4848a0311410aae0f486a880530aac0ff80290336138a155c7a90af6204c43282ab0e5608943c942ab87be228409881fe84f3204c18f872a80df104c2068a0a8007000c03741678006059a0f7c00303dd0466001811880b7000c02d425f80061e2210fc003043d08e6001875a83bf000c2a841d9800608e20b8c00303b1055600186ee80d3000c0ef405d800609e202bc00300b901561218608809f1df412f802903fd008e21280f3087d00160018004804324c42b3401f8a4e14a4495401d87f6123414e84cf05e614945ad400382e200742a4800300aa05c400e84af0c86015c23183830d1a008c00f868508a1007602b805508c6000c1c1868d02e2008c00f8021003a190c34286da803b00841778383009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc419866d06b610f421f806505fa0d7a329c713072e15042ac86090ea626fc57b873100f20ff459088330d4e15fc2a3895315d518262a685590c1119064b287110f621c62105c8f30d921b3c3188a090416175a317c34504460e5c29987690a9a0fec28486450d4a1adc1ad854708aa1582315c035079e032211fc397092e2bd411f462982920012310c7130c3721943ae461796720012307cae515be1824102860f0a0e1d72307c08b0c171a1c59c8712840b2bdc3a9866b040918263b48ab912121eb2301c8b700091766032843c80c7108403145d387960da22e2c8c70e61170e29982250a8e1c4423a849112da1cea2dbc3db0d6d16ce59d87348b5f0eb42a345a982d229a22a7c54f027a115c51082a10711046608c80c88b4b0eb424881d68b3f260c0f74599876a0da219ec8b916950b8e256833d05c5112e1ae812906920e2207ec417014a112c07e4101820211621aac83311720d6c1b18347069202141aa813f0711163e2488b268b17091441645498492152210bc39b0842085a20ec2450a9a1aaa07ac0f5083a162a2aec24b0f41154606680cf071114fe113875c8a7708943c5451f935a15ba283c7f904ba2c1a281c0a5024e031c27ec03102aa2122271c5530d75133630b868e8953033403d80ea8907106c167447396721a0a054c0a90f19081612e8204805b16bc01644638b2a0762022c04508c5042e022810a81eb011407a40f1808a03c21fbc045107d01560228054873b01142c74395808a13321c4c045105d005e022801686bf01145464275808a09d2191c04513150c6e02286e883ab01140ea4319808a242a089c04502250c5e0228ab4862b01145474153808a054a186c045121d0c0e0228a0685ff011443b42ed808a0fda175c04513d10ba602282ec85cb01142cc42d3808a183a166c0450c5d0a66022859e84f701142db4239808a16ca026c045009907c602285a883bb011431441d9808a169200ac0450029059e0228838826b27f41a283030ab9016602c81f0822f0cfc16d404f81ba285c2bd85850f02013c267848f141d04062b4813b12fd03161d183fb131102d6051825e809708e40aa8940809305240b1862b0202055412f803302fd011602487e7008a1f4c05a83a300960c342c387e313ea1b3431685c4816b01243f3860b0097012429687e6809301143e9830d0fd6150402487c10096120c1fd83a109c5012e2a084830a42147c02487c1061a1fac02287d307f60e8450a8667106620f42b2827b1265012602287d3061a1fac024804b02ce22a438f404b809201143e9851f0a960e2c1e188f6809301143e9830d0fd6150424183fb08ea12a425187e303b2133c28f85031421011608b87c1008a012402580b5018a12543ac40c58fae1c7c18c83170ba60e54186850706f2025c59f8786816b0c6418b80450ba6045c3e080490fae0e5406287e7061a012c38f850706f21fac27e831505a600ac05a875906be0e7409a86648097045c062860d0fcd012608b87c1018a1f9c2e983b900920ebc145871e809303143f383b9022e1f042e98317062a0124045887305320dac23a83ed052e2a4c50a4049818a1f9c1dc8045061a1fac38f80490eb20bfc2a54049818a1f9c1dc8045022e1f040158945022e1f0418687eb062e0c5427e82d2808b045c3e080c50fce0bac17482e50096012402282cd0482247c38f8535063607741dc81790eb200ac08b87c10ba603143f3891f0e3e0ebc17582e905ca012c02480450632152c48e84751452043c2ec431b923e0dbc29f87870cde1902166c535018a1f9c16680c50fce0bac17482e500960124022853715520772166c51f061a1fac18d831508ea0e2419187e2822f03143f383cd0a8a045c06287e7079a152c45a847503b21f8a08bc0c50fce0f3417582e905ca012c0248045059a045c0ee42cd8a76151208bc0c50fce14d42da40c58a5a174c18b8315018a1f041d684910a8e170c357829705990316062883b022e1542062c5d3018a1f5c1cb8319062a1994304843c818b031430184730b8503162e980c50e3e0ec4305c1ef08f2215c08b40c5852e0edc04580c506d21d64249860b022e19fc45c8b348c170ae422689710f8518262e9830d0fd6100c577873c822f11e408b46038ba60e2c1d888970e3d170e18687eb0ba60c6418a85470d5e19b421e83ed0806170c39e45d3861a1fac18c831b062a120c2c387e30a9a14b42e984cf10cd174e24584828b8b0c343f5831b062a133c245850e890712c43f343c582ca060a0ecc30d0fd60c6c18b831503b10b3e15c82ce861b16041868b390c810c3630183c50eb20c342e2848303de14bc2e986cc890707bc18c89e0861b07bc2438483061a1f9a2e2c51f03de045c41d86a50af61f9c2e281ef1336180e2bf87e28bc311e422b45d38c42045a09ac53b026917161d883a30e3e21943e944638486118a10bc535042d0dce29f83728127133c049459d8aa621320d9c559036503c6078898a81ef156407b42ff85fe12922c5c53b0c05000e02880028557048c15545898a72287a0cfc539033d112e0298118886310c42c543dd88620f721a1c431068510be218842e8043112c0104125824a0082205c40b0041049e0938020876b0ed401043c1878200821dec3bd00410f561ea8020867f0cfc010433d867a0082216c42d0041) (ReplayFast.packedGroup 6 0x2d343c0877f0a9a0de43be81bf07f603e42b287770d6e0e4c3b889e30b690e4e1bc877d169a1e0400e81be871b1534282845e8307285c48e41538efe12c41c6877f0a9a1c540a9877507f60de43be81830e9e133c00e848f0ac21dc435b86bd0d7e0f6441d86750c5a1514278861d156e05d428841538e2a0de43be838d0efe0f440c1874f0dba12c448f824104961db4439847502a6074e007828a82a715342e486bf0c5a1adc362883b099e13c429a8999147e28bc4ec81d302a50e365a6878086f316143bf4183871a1dfc0c184af09561fa423a84b10efa13c429a877106622bc41e3857b0f02133c2a689ab10cd060e5a6877f037e0e343c0802f0ed614f42a681830eea0f445548aed0b0a1ddc1c7877d084200d426784f108ee219c19282e083070de41fd854d003a133c54b87710ac2054401a86bd030619d4580438f8b0a2bc21c6c77f071a1dc41ec8178871b1dfc0f68775037e2d343c0801d06f316143be41bf89621dfa082c0a50776195415e83851092243407e81bf020a22ea02ac03f007607cc02a437584d209ac35c828e86e70dcc11a83e507ce298a1b9c5ff0bfa14ac35b83e30acd000e0aa82890682000a180c76715160c021afc3b507010d2e53c8a76866f29141994301964a0c02185c39309ba23b2180c21905fb0a140ff42f7821e171c45242e382d2129c331812584fe055412f895a818f015c45d8125022e031c15789a0846f033c06582fe846308c4293823685b70abc41b429588f626da017c629005d09c644188410f9d015657d8054843f00d41ea80c6805f1a6410f817f005e05542de423f880e09b2107c2250e2101a603482230e62082659c865880d3018c299874d04461cc4093809900d201e432c814904120f5401a80c701221d041c880630a66083c2e1895303d61d22107c74107221a9435386ad0c9e20cc3168377114e0abc14b830b05c60b6c23a84a70e920c9427885a0841301e43a0838f0e75041e1ea899e8133022c034c4090cb1018e014809904d609a421085330a8201a40988107068a0894104820f0c5e2824328823f00c61cba11fc54d0bad018e3a6811d00c5041e034809904d6041c11280e4820f04c4083814d923e1d02083c9bf147103963918719138e1c42037c24b123d01a6014809904d609a421083970a82083c03483fd0c5e2824072864f0f5a1994125843f0862041c17e4069844a02641078209044601a4014827104e609ac299814d0f5a1da43fc824b00dd053621083970a9a100c0a686650cce19a432786c5107a216c1bc88f50ac2151c25c850108ca0ad426684fa829b100c2a68421072e103421e814d0c9e1b144f989a706ea0de447a81f10696253431a82f708ca0cec2a38301133905362a686a50d6e151c4bc85610a160924180833b0c6a07c436e86d90dea1b44372814d128d01a61cb8069047e039419b829481cb100c2a68421068a03e428486450cca039211fc06900520264135826908420e5c29987ad04960a541fe823f102a083c3178a0905fa193c08389e4866f01a4014809904d614cc120824b0f5a1534164c4030b490a560348029013209a421083970a66150414a87f90862088c3ae82fd020e21144eb8846852b00a4037829504461da214ac069013209ac29982230ea624242a48b1880df22dc100808b0bdd01a604c826b026201a4585833680d302641358131123a026414a82c900d215b4135813104d20d7c17e811d00520264138827308420e5c11286d10e461cbc1a2806e86bf00a4111862f0eb90cde111873080df03e4284806e85930a5404c826b026209a421083970a661b3c36586310cda216c2a38223041e28241bc82c90886041c11e82fd83d60a3a11ec7530e62271c3ae4069813209ac098802904d2108429988f50f5a1d3411e80d900d221ac112872e852b00a4105c541086104c61258a5681c7150430f406f87f619143328933081a10fc071832280c70a3c0f584308053088c03182fd072e0264134826b0416089429981310a8e1abc33686a50c9e018c10986a710661b1413882730dce10844d3836f052a09442bf8337087a1034026868f071a1fd4014856b00de12dc27d8a2f0a4a0d7c1938372871b10341a2835b0c4e0dca19bc57f04a20fb41c6874907fa1fd4014856a842715fc3954063872e14cc09885470d5a18b4357866d044a082c04c827104e609ac210821300c6103419b83ed0886145c08884c30af2130c4fb8736840b29c453987528263088c112809904d609a410782050c8a04c430b86208263097424586e714e22bdc11d813100f22aec5828b20840b10843278a09040a29c43148620881b176421f421388421a9432789a706de0a54357866d0d8a084c4a6837312b229d417bc4ef127e1b5c17b843d08020c8a109c4210d4a193c4d3836f052a1ab431686af0cda1b1408583231531082e04c826b04d2084c10586e6871b04742064213813210841cb899b08fe1a94273821310b1082e12e8480840b1e8438c808b0409026604c81ef044a088c1cb853308f2151c35286c50c1d026604c82230c120d142108533041502660f7822504460e5c29980990ca62cb417ec57f0ec90266299839703de02643528acc813314cc1cb822504ba0d140f7842106de193c3628509052a269c504838d15ca15d404c864109f211941fe85470d4e)) (q (ReplayFast.packedGroup 6 0x97c0bf8283051d0316104874d0aa6122c1168241142e096412a87350a660894483871101321d0406282110722049c39d8743006a087c051865904be239c253825784d60cda12ac02f0a5a1c4448383b30e76012432c413987be04e42d4411b84ae046a0f2c1e5088907d620f8a8483cb0f8422141a38346126a0dcc3ef06b5061e0dc8b14830706d40ae415b89be132c4198491053a284c1aa4153902e05e43b44133848615643d18afb0aa104660e8890280cf13c415986190c26046447d851100ce0cac14c82730629046626384d909d22a140ee40c38186157c133875d02322b043fb411984c2089c47887228187098448e40a589a6143a027c3010f29001e15c89aa8007013c003824100061dac111894880c30cfc01982e0800f001c3ba80610f02056c05285870ef90296003877500c21e040ad804f014a0eac38a812707221ddc061877100061dac111874f006a087c0518b191132097c0bf815106960592064c4350a1d018609988b0800f000c3b5804f000e1e0412e8152800f001c08c8771030e013c001876b0a66060c3b6855301921c54030808b0e662d3c24e874f081222620dfc4031241001e08c8771030e013c001876b0a66161c3be84970b021e0400383ed03ae154c3b6818384960f8a003c119000e1dc20a9c91f037d046602780030ed6032438a891f051a03d40a94031811600c408c415b809e0e8c05240f5811618aa030c0dd030500a62ef81d8800f000c3b5804f037e001c3be80290f02022c03084cf009e125c001876b0a66061c2a386a71172116409d81fc80c3013c001876b0a66061c003877d092e00a43c085470d4e20f445c808b0482133c48385690aa624443b6829706ce0f2c20182548053013c1c1877700061dac01481f4800f001c1c18777009e000c3b580630af9001e045804f09221e041c18777030e000c3b585330ede1b740fa89550d4a1a9c357864f107622e4311893503ca0ac40ad815908ce0db414b845d08ae0b4403088ff09b6001c07a41f58116174a0c3c04f07661c541c5834c8187013c1d380a5809e000c3b5815302e6029403c80c30e662c6449e40c3814a01e406180a501061c54203804f00061dac299876d048e09fc4c440a5809e000c3b58533014a061c0fa83fb0f3a1a9c2a382250e2a09fe0b9804f091612443be889d0ee22c6401241f5814a013c001876b0a66161c3be81f5080e1e744b941f5809e000c3b58733037e061c0fa804f0b0e1df4001876b0a66021c083848b104e151c10ec33d0d4d07d6001876b009e049c0dfc2250e29061e02780030ed6054e111874e814b133c26480a4826f07d44f540a58efa161c02780030ed6088c3a780c90e2a14cc3b786dd00c61ddc09b8335014a27ec49981dd052e0a7415283490c2611543b885950566151c3008159106d04de001876b009e0fec111854d0c921af42b2824112910326001876b044a013a052c4050609000e0018771009e1244027852d014a000c3b88153030e04ec14282d90d4e22e42c385810efa1e0414e8460814b0324027852d00061dc414281370e9e127416c86a50c9e029421e413782a62b640c340c982a6061c58f821c800704dc02780c90a5a09dc3b6826902a6000c3bb89c30d96216c20c89a30e9d000e14482770eda1564027852d02aa09fc13e826902a60a141a881bf05aa2cb43be834105fa0f9c0018033095a25742a382ad05ba054416d42d585aa1c5217ec3e50e2906fe45d84168193054c02780c90e2a04dc13482770eda15642c3877d165a06fa16ac04f037f04941c740c982a6061c02782850ede1b7401783d50a061d3c3bb85310b02161c3c0877d0932151c35286a70d8a20f416a81be818f0d141ea80530062031c42180c885ab153413481550ae615c402f8427085213520a9c285009e0e2c1d583a302a5061e17e8186814b0a140278091014a26020c3c1ff11621e041428241142e092c203876d0aa6061c38a88490eee0d144588781050a0b544d24187809e061c331838e830f0a1450b88b10f02092c3b68553080e090402783290efa061c0f5838e830f013c29788b10f02092c3b68553050a285c2038241044e075c494874f08ea12141a281870ee21ddc019804a87cb1d3c113804e850b0a140df804f07ca1d3c3ba8203011610f6113871487cb2c6c142c28507c910660178715009e14b43bb839f0a8e0f9c248877087cf11e409243e58eea0f8e027891f15b61c541c7c2270e9d04960b484a702490de641d8412864705442348168858713c44c384570586143a0dbc46708d606dc0ae4133826622620dfca03113104de10c8137113105d620f855703c627b420680230645054e1c883a70e2a1ddc2818770809f1dfc027876b06f21df45a68781037e054c057876f0dba08843a780b30ee205d4201810f12361994362801d0eea0e3c089439392121eaa0bac04f0ed6054c110874f142e2b6a097c3cd0a89013e5a687810efe04bc3ba854d02ea09040df81ff0726013c58c439382a602bc0978175048223e2097c17504822d343c081ff123a2264399812f048e10620bac3930eea2bbc1c9877506f21df45a68781037e054c399840302ea2c4c3b8438f969a1e043bf854d06f21df40df838f057a2cf44f041758efe0de43be8b4d0f020f3446888d30a8a11d43a784f115c2297c0ba8a968727) (q (ReplayFast.packedGroup 6 0x9140ad40b98a9a00dc3b287bb0e0a0c3405c815b848e000c1318748824b204c2a683fb006e1d9409287ab02ba000c05c82bf048a1f343ff86bb0b6904460888162824b24240b1803703361472088c54d07f600dc3b280b909ba1f342b08677094503fe0aa80b18fea00dc3b281110e5603fc0b280b107160e9c1c887cd0ffe140c09240b182b61a9c40a80370eca124c058816282cb20541d1815b0d4e20f41d180370eca124c0ad83fb0d4e040426e81638006057612c8a36820322e4574810082b31a9c41983fb0c8e0564120883113f5056e01b87650a5a268a0acc3fb106622e44c989fa81ff0c4c29780370eca121c088872b0fea16041d185470d4e20cc45c8a2101fd0496111879281ff00dc3b287bb0e0a2644431874901fe01e445083fd0d6a27741fc844a822300dc1138764806f0bcc01b403d8356000a01bc17f007a1e4c08887cd11422b540fd815b1026061440a87a903aa00bc39583b30a5a058c01b84750a8e1a9c41e890102e600e426e8002822300f43c98049114100f601e815b102605fc04581b8813b28c42b3403d82b6204c09281b9013a00f40ad8813024a14cc3fa87a9030a20542a98ad31142059418787d50f9a0e9c109409d83aa1ea2032c3fd03e61adc36085fd0d8a28cc3368289036603dc2c484bb09f60cb4348844502220a6201ec15b007a0614218403d84a21ea4092826b0ab207cc0ad88130a661fd40ae87490f761c142c08815048e101c42586b70d861afc2f885fd0d8a1744144823501ee06cc2c48573044a12ec06680cf0856197432d865f0b82178c169827b013a00f452a81590b2a064c04282a309c203b4032830884a31ea4092855902b6204c29987f5072207541288185042509460ad84b3102506e6112872a824b056c40981250a5e06e2109c15b1026057410987488373056c409815d0e921ea43fa8793005e1cac0dc81d50756156428d8212824b05743d487f50f2600bc3958663024a1f3414e851b02b6204c1d5815d0e92293440a42138a2a20520eac15d0e92090c123800311c620520dcc7d509660b8a0bfcad30405056e0dc84b102b61cac45683130abe05fc2a0815d0e9205cc30487cd07420a74203847b03aa0d8c03c8b61049221c20eac64b0c9220d435e8295109604ec1c9415b82fe1504057815d02b61d220bfc54102fe0bcc3d5417f955605fc0ea8793005e2cfa0eac15d0e922aac0bf87ff0a8209ac13c81b9048e0aa425841b9902a061659c88a082ff11c41c3415d84b62b520adc813159212c40ad86490d7a212c45287ab04922974001415b8e56020c2588ac90f6a1ffc23889150f9905562588812820b29f430e40df82fe060401a849e81a700bc3ae875f0eae041433c40718c26177c159815d08d900361a3841f0aae14b4181854709ea1a9435386af0d8a27e4419866d00460a0c4ee81b9081a10fc0ec85cb001a037c0388595145a034a0a3c555143104e639780338af61cb401987170446182a085c49105b20a7435388b902b6115a019c0330af61cb2019c5810da21c6c18d80330e4626142bf872b021604e438c818503aa051c2a386a50d4e1b1445c89ef13b2198c13481551622017c175823883ab15fc3958581006626144cd86a50d8a042c09c871912f627020c2c13b1161051e24b8250822b073c540410b8afe097451283348067084c363800300660ca438940c388fe10842ac8af8806700cc0aa89388067030c38e81e90066042c0b484a70309042e061871d0afe1cac01981e900a204e438c85590b020c6c08589e30ce21a4c08a84d30006051c343411589e2122c4c1850f027610dc0bf856f10ba0c8a085c48b0636151c59686a504d20de2061c2130636160409c871909220eb42a386a50d8a2764356862d0d5e19b4311883b06a21b4438d89ef0186075426884c502160cc413d88cf05fe175454c858d0229075619881730a2e0754085c05f02aa104a061c58106621b4438d84d3018628fc28785170e2213bc0e8810b0b1a0adc14c8a8705990946171871c8273094409c43358e261cac00183298cf607ba18dc52f0de10c164848718835f145c0d7850e8607147c2a3430187820a2a170c13104010afe135824513a90aa62a6810f08420e644574261891e09820ddc36f057e16142588ac90d0a1f4425781bb01660f6445e41bb8fa206ec1b780b3079a12bc49b803505520b841a181230a1906ee0dd802f09622b2434280b30fa10bf63e283fb0fa10b76267838c85b71fa455442d584b21bcc00242d184921932158c4d70a210a362968a5111b10a260f9826b0a450a1636486cd117218b40d18510850727b4206823884ff0fec2b04273899e259a0f3c1e70005099e1f5842e84c319f44114255881a27b431f422d8b220c0a0e0c3fb106622e441e807d0382153a05cc54d07f6050405c420f887203b2034c0690e9612c403482090e9a154c3a5820f1616285c2a98b0b0482172435b86c5107608b4134826b08261cd2116c33715be12945548742841f133c3a083fb003a158439d8b090d6e1af436088ad0c9e19243368a470e2105362bd874c818b0a74150831a80d308243a680c50aa605cc03487350b8a0954122800280d3083c0a685330aa6133c245822d159614cc2458659029201a439d82d9043b0a7410e4069824e081c01a821f04c2028c034874284c3) (ReplayFast.packedGroup 6 0x3dc35e86750db21d5403f848b03ae0e44215865d0cb616540a282ea8243154c2ff86bd046608d42b38189019e032c0d5411f8ece12c408f875704821d9c2c2825d0ed2000c03f84d707f615a435e86490d6e096c125803d0f56154c00c87130f6a0f6c3af411f84821d9c2c2825d0ed2000c03f84d707420cc412d803d0176006438940fd87fa08fc4d286670d4e1484222854705960d8a033c44f029d00662c2806700320d440b880b880cf15ec033801881f313f407e4085823e00f2033c4b10006134c2c280850a9a09fc35b86bd0d7e20ec36286750c5a019c456800f0b9a14d42788ab311f627844dd801b0526061c0fa851100df0674212836080cf000c26980850a9a09fc35f862d0d7a19d435b854100de0074138854b08ea019c18e832080cf1bac3d786c5107614d44f189871376061c0338784810b01bc00184d30a82200c1e380850fa20cc456b8153014313c40be40858142000a037c00300de0214050c8ad001e19ec3b4408586de032437f406f8006150407c824504921eac4df803c8033006404280a100de12c2064c7d10d0a200a037c5850a82247c12e88150006073c03787ab0ab2134c247860d025e13c422f81cb04c2200c13488490f2d028600c8ac0810b0064560857b00321da40f683d1003212c40dd880308e20c7c05080a304cd00662a0858500320f641e883c707ae1f143fa81bd0d0a07ba00cc4b10032150455580850f56000c4df8909049600f409d8b07080626d41248a5f0eba1afc00781cf091e18b413987c4810b00645558003010a10743ae408580062c1c017817904b61e2c278803d0b12100c47489b4803316142a685410242006403f80c9025e01bc3d580850d76000a064c585019221cc25a81d2803300640e9412187da100c52d803c8193161401b801903d9028616d8a60803313c429a854d099e11dc00c84570ce219d436286bd0d2e15bc06485608033048423b84cf09e214d42a68297052202842b08a970d6e1afc36085bb003220ec362862d0cda0b7401184670ade26ec0fa850f09e60acc21d861308810486267854d147e1a5445c883d1222158414b80a187da100c1b38089811200f2049c411007901a6090803c80a7264401ec03d0e82024c3a58053014201a4398822704461c4439a808b10c601ac3a687430a620e5c060c4930181026624885ae80d300f43a0806901321c42034c1e1024a01a43a4412581261d2c112873501420ec4585825d0e9a078402984dd0246162c0b484a108661af41df873b0cea216c09d84910a86151a091c52f09ba11e446f858a814316043a685870e92014c09186bd0cea02840fd87308143014c049874b044e088c23e841d0e221cd4050873680a7285c51a403180a600c2091c4dd01261d2c01e874111b2162c12081e104021cc4045814c8237116422b8145027e144a061c52d13dd02d60b580048143092c13b8a6911ca077c0b6816b014208ec09182f9024a058a04fc48b164d00f60f78159013e00f4061874d0a9a024c3a5852f08f22b2c09380b5051a090408d85870e9102d6061874d0a9a00f4049874b0a5e11e45658159013e1ce436a838b07220e9c3a1873b0a061cd405a824102622404260826b03e61adc0a2813f06e616742fe86c5026e03dc2c940b5824e024c3a585870e9219ec0ad873104d2087c05a828e82b711e42a684f113761b2414282d682b3027c01e80c30e9a1534049874b0a5e285c23c8acb024e161c3a4811b07160e441d387430e76140c39a82230e6205940ad8ad901be09a40a8882506ae2a5a08dc4f10a5e151c59686ad04d218b450e828e813f1c441a8809f026223e204fc0930e960eac01e80c30e9a153429786d508f2151c35286a70d8a22e441e8a0108ae158c2b08b37054a0d4c1fa868b05da08bc5a1403d807a030c3a684dd01fd00f6061874d007a133c3a4403d807a027c100403d8986030c3a6854d01261d2c29787390daa02bc23c84dd0992136c0f38659025200f439b858707f60e8c2a386a50d4e1abc0ac86c5140219b415281748187046c39b80930e9614bc1a8857f0b021d241d180c30ab21d0c596826904d61cd4424851a8237024c3a582090e62088c39a8277023505361138710812705342c2874904261cc4001867b01261c44007873b0006084c39885850e9212c400e841d0e8204c448f409384261cc400181410b0a1d2424784d70e721b54128873b025e15142da874107160f4c3a181c10126194433385a7148d094605782130e6216143a480030e721b5411085b30962007408985770e820fb414b8b570ee5084e2c2874903f701a40f0c131161505d60ba838883ab12343ab41b99406053a0abc1570b61035606a85cb047106ae14c83948337092417a419984920aa20cbc2490615064e1248a4e81e30fec2a6842101f223cc21f840d13da09240784085848a000a039c0730b7101fe01b87648003020c042807f045200042fc4185869201fc1ae417f821e05761328974818b0a94062411181161a1a06dc11102ba036a0b9c81502e3228412e887c80070b5400140598336016201cc03900050596359800282c705c400140438336010a0aec1970005056e0f08002829f066c0a7412583360662088c253000503fe12c8002817302c43fa881501fe204c092879305de1eac088854b01721f341e187ff16ba)))) (q (q (ReplayFast.packedGroup 6 0x16143c9409d8106101c1d4829d013900a61198235031204ac065802880ef13740f985530106101c09085670c921adc36186c10bfa01dc2e88233046a04240c681910312059c0a6823901c20a842c88363028a02f42cd41d3844e1da20c1c24907560b44203852103050226044862a834b163c3534085810a021c08341618002247a081c5810e5d030e06181d500fd036623f84f11336253c15840ad834a036402b404980920012052c6a50d8a1abc336802304a9028e1cb8a7e8043200c1c88127091600bc0e983d5006a087c04880ad06ee040c157802105be0c9425384f10149010e1e081270a8200d410f844f0146097c06f816100ae0cfc1558043055a0c441bd802083a714cc01787968397021c0fe4041864e01020b1c7d502c612343e741c3849623220e0c1230401024e0918093128505d6091817481cf018c07388028377090430141b1895a1a240d6c149166506ae3ee83a70e39061e1e5828a830b1534553418396a2151a080c10111b905f650288628083137c200804105360c220bbc91511260262085c3fd021505d60498368823b0ccc46a80dd82460b82021c0dd008500f608e803c82e3093c01e4087810e00f206cc0d900790536121814c81a709140694121848a0482080c83d0201042e1d3810a81e314dc07840558486015208ac52d060503561fe80d481b7156c06d402d891e0452004c0090059052e1d2814a82df131c0b7416b8a5a25420b2c3d50a0504ae0d8812a82c700dc57540c38926030a038c3b300e1056e3e785850f99056638485850e090436558872c81fb1ef42c287ba81ab020c08780ec802f12cc0f7400d87de003200ac1b301aa08d2005c54d07560fec2b286c10cda14b435b86c500461af432486c30ba217f41138a4d158a020c087852901fa03ac07681b3002e002c00a404583e601540868044825b05040c681f7027a04b40bb81a6825311f44e940ff94d205ac44f40db8996070a061ca670b0a12543e74031879e00c2046cb390c8501c61d887dd011a01c420582fb089a0ec43ee808d015e1a7c15e844706bd023603887dd07162962038c38b0fba02bc34f83b1081e0bc403887d1000a16641b2808d052e030c00184dd11b21af433a85e103dd030e01e87d10492091c06d879a80e30ec42c04039800a00e411382250ea216cc4348909018500e6094847f0a5e0e7c1d983b1044e2bbc01e820709e2153401c84d704922a744f8856303a2072435b883b0d8a01c44f089bb0c72197407d833905ce10aa061c129073e0ecc11382250ea21b843c188b7048e030c07f415383f207dc0088594829f132c22c414d84661e8c0c48236824b20f403f85c9049200e208fc11f0ea1048e046803c80cb000443e8656800301943b3858500fe000c000875d0482097412d824b0ed200f43d5855302461d5c092875f096216dc46a41258b0a01fc09785530db21bdc1a58999027e034c19b8183036a07441378028824701943b380030b0a01fc12e876909ae096c01e824100321c4c44084b081a7135c475842109610196000875d04ba03fc12587690ea6034c03f83330d7a216c0328757092e289c04dc757075a0492032c25d0ed2034c03f80ff04961d4c19986bd10b619d435b86c500ca00043ae8241013605340918657040e0b0403f86d90252030e23f852f06661adc362883b09ae0cdc06184f1153a09bc03881d103b10536018814d0ebe0b3c20d865702d608642968a90829b0dbc3378656806300c40ef412393360e7c389808b1492080a04dc25d0ed2034c03f80ff04961d4c19986bd0cea0194000875d0ea20894389809b0c29047e112871281a707bc08f82c104961d4c12e876901fe00042c3814d0ea2048c1cb83b101a61c4a0a6c06504ba1da407f80010eba090446c82250d7a1c4c33a809a823f09743b480ff00021d741208757023e0494098c28d03dd04963ab839b07661d7c1808712823f14b4125875304ba1da42a9805104820b2204dc08b06d60a5c26e85e080cb09743b4824b0ea603fc000875d071601941da83c90ebe1d5c29880c7013601fa063c333092e237a04dc58700cb0904000875d00a209743b4824b0ea6100c03283b70eae154c29685a480cb09743b4824100021d74028824b0ea6019438982a90ebd01962a983cb079e0eec20187570ebe14c42d2405184b600f2000c11f0482097407f825b04961da401e8753080e154c00083ab01061cfc04183ab0aa6101c2968979044a2b14526826d0d6e14a436485fd01ee06cc028829d0ead01464bc86c30ba214b416080510b0e241c03f4051821e03b4075803b007e005c00ac01505ed000612e876904961d4c12d803d01fe047c12080510746048c0d686b70d8a17f41d18713080e1b643aa809b0ebe14b45198b0f00ca1d4411488490bee17ec0ef8269072a017c57d827b0002007c0d940658746154c2968b4f035a1b643aa848b00c9026e1a8891880a31c4c12e876904961d4c2a9825b007a101c07f811f04821b643aa88890a5a25e435b86bd0bfa193c32481250ea204c425f81df0ebe01441c883450fc2031c0eb818506b608a400087570bea2bec16385bf04de026c1bb41318ed204943a8840712f21af442d852d0b0e01fc108899b0eae0e2c1c885030ebd04962c381f3080e25e435b85fd0aa609ac11a80cd019e1b140cf8afb0a5a) (ReplayFast.packedGroup 6 0x10201dc00b065200ec035c01901660192031c7ab1436242200ac41f0029010655b81a1120100ee005801f007603a420e87ab02e2070201dc00b003e153426987f704fe1af433a803b007b123c525403b8016134c00f854d0fee09fc38487bd009e274c018c5390d7e18b435e86750d6e1b1441d800b0a9a134c2788477156e278441085110a1e07d4037401f803e12c400f8581102d007e02881c1003d00ae0298962804b00f4044401f80562b04005802b003200c40328139003e19ec2da857b100600942d9866f0d1100961a283a5004a002a018c051116e185c344402b80160ca40744025811e2734328401f80a2123c03288b7158603a2005c01f0016009400b807f0a9a064c00f800b00fe014c015400b803e002c0aa40258016007c2c08814803f161c005c01f001601fc015800b003e0094058807f00a6025408482230f9a00c43c94025803e002c03f80250057089c39540258016205400f88650161002e00f852d0056002c012854d0492100c45285a50d8219b401d804107620664113828d135e1d743ab84830ebd010601d82490a9a29b4039403b84922294360866d080614b42a685a500760ec40cc8225051a26bc228841b0082190c21982cf0f1901063e284330f1500ee12488a50d7a19d4201852d0a9a169426e803b03de07ac12488a50d7a19d436185d10d6e1b1441d85fd080614b42a685a509ba11e4146898300362bfc09d8909153e080c38c871d00f2044425681ad0e2e09ac0cf8055041d00ee0f587230f8a12b44b6813b0b3d009600f80250076089c08d403b804a002c015801f03de089408783b10a5a11e42a386a50d621abc356883b0d8a1744336801b07e615fc3df879703861eb44ec803b00821f4201dc1eb036100de1218036804b002c00f803b004a018c03981ef001601ac2bf891f0ff101ae0a0801f08f2002c015852d0496097438687bf0ff201ec3d6808b0ab201ac4018421072e085c08a854701961f4427b86a709be0f3c05288b907da139446640738eba0584389406384461c4c025c61b0ed100ee005801f0a0e185c397802f0f2e018c5868802806f07cc135828902561622005c02b003e14b41d183fd006e043c041817702ba012c26e854d049222945af82d101de02ec11286c3054210942e880d501d600ec005833b0b9e035a025c0370056012c057801f06a2089c0be8768809707bc00f80370056089408783fd010605742968177015e0e8c1a8854108f2151c35286a70d5e20ec41981210cda284c4ee814b087e106c02583dd057a213a025c57f0f2e01cc025880280e7017c4ae839d09ee0c8a01bc01f005600dc12483a3026100de09c802b07fa007c1d1852d006e15fc38687bf0ed2042c24989a30fa21a9c35788b9024219b435a82230f2e03e44018421014602942068557073900de29681eb0c2e1c340858b48805700ac028803700e6080400f81230a7d01ce028820100a200ac0918b06806f01440158201010e048c391402b8056153426e801f0a5a0e8c56580c108f21244028820100a2021c01b82251362113c32b84330c8500de38984510d0d00ae2bf802b0d12007c02888b703a500ae02980258afe1cba00fc0fd02b20094086801f102601fc01b814100e6043c04e855f09ba15341248403010202e445286bb0f561b0c35e86c1025e092c10085d10cea19b40ad80c300f200ac1d7814f027a116c07582f707e601d418c409d803e05ca039c01f00a205cc2af81c10171007e012810d02b203f42c280db0a9a03ec1248403003e1aec03980bd010203fc3d540818492236436185ed09ba05040e686bd0cea174435b86c50bfa100c087812d161e12a41fb80810b22071c11c4073804a0434110801f81b603ec12488d90d86174435b86c50bfa009408681990806043c2c2815901fa013c29c801f11fa092c3d5826b09522c4402a8afb01da02042cb807302f5007e29c80db01f6092446c86c10cda1af432486c30ba21adc36286bf08060094086810f0a9a13740ac80fd074a020c04e80d50296078c03e8023003e0fe401f803b06760e7431c86350b2a07c409f818f02ad03ee2c2805101f607043fb408f8a72023a07dc0fb01b6153426e858504fe1af433a812881f71614074c05111f9036e2bf80fa804b009400c8812804b014c2bf80fb004a09242a6858510a2293a012c88b0afe03ec029824903de07ac26e8585004a1fdc0458b30804b16144ca87cf164a0092020c2170082036c12185590d8a17f40ee82e502a61a2c0d9834f00e60bfc06680e8825712ec09940db89ee036a090c4df0829046e2bf87688213124c26e8141075a0934124840312750406124885e81f7279c40b402983e600a410a40118eba00bc3c5400989a611e4386872f0f7e0ec408780091336032c19880110d4a1abc356813b027e17f4336862d0082242454c81e50232143c28b81af11661eb4276819d0aa20bfc07d823081c3014438980e10e46048c11581fc81c30fec07040c580a223243b440bf80a2072a04ac4dd0492100c552847c80f71e5c3c182430806138a004c52f0916134c1d8810f1336032c35286b10d4e1abc356813f028a20ec2d58833117219b43168457103e0464062811b054e002403d8607017e18142ed82250129031606289c481c30e8c08040cb88f214bc4144095836e025415940bd8f2a)) (q (ReplayFast.packedGroup 6 0x1a9441d800b001e13fc00b84d30585004e12e806703fd00260058329001200b400c80130fa201243cb40198012003c00987690fa200643fc8031024e03d200cc0130fa21da4004800b001e13fc00b852d00620d4426984ff024e021408380790d122ae402188030722151c35286a70d5a193c41988b90c5a115c590829707da0082009c0090b01003635388b9001600ac00740098032003c005800d00261da43e8879705c600bc00480c4802700340098b031161004e005800f09a62ce40098473116204ec011881d006d008e458813b1672004c01983b1004500de06580aa8047032c02d8642802700bc341400d801a003c071800a801b0034009401d89ea2a0a009c00f044a00ca006c00f001613fc00b852d00261d5436c805300960e8c00685470276051435286a7040a17f43628121006d004e59c863d002607bc00e813b0046081201dc00b001e134c29681a5013100d6007852d001613fc00b85470d5a18b435388b909a613c4065851100e6143a018c225020500b62c08768805713fc00b8912804f05bc0054023801613c400784ff002e14b42a084d30ab209ac0828917003f05440e280de803b002c00784ff002e134c5a98ab303920744338867510761b1434b861d11f608341958314801b003c00584d309fe005c29683a30a8e1a9c45c8aff001a1ab4316811902421a94362824d13be0bac1bf8047062d003e00780198652002a00ac24900a5003e00f84b1001600ac032801f001e134c00a8019023a1adc35f86c110761b14316866d003a008c1988a3f02f20e2c1dc80ab0e2e06fc2d940238a9a1e14209826915be26ec3e383b902f10076015800b003e005408e86bf0c5a0064032800f09a6081c229801d147e07ba00ec0190e3a1f1c069819901b900560158065003e002c00a848d0662007437a80230f16009c252866302d20a1c50d8180804f002c2a684d309e214d4020846f13e2219c36281c903a2091421282751375008e005802b002a007437a87b30662123403284d30046009c391811307e20ffc031854d048a23ac49389f1084a074449f4027803e01940118179001600ac00a801d160e0f1c0de82bf0ab9008e005802b002a0074032825700c50056005802b0a9a157c032801f001e134c3e282fd04fe1adc35e86c10c9e20ec36286490cda00543c2802f0e3a104c523826904fa1f1c4dd851906f9005600584d30056153413f86c10cda1af432486b70d8a003c3d786eb00ca007c29c803102f20e2c011802d0e3a28f403e80150f5624241258201027601e405b83f90c660a9449f837f097a062c0c78462802b002c269854d04fe1b043368a3d0a721adc36285fd048a23ac0f9802704d60052016c38b015e03c4138402b803e12c4032801f001e002c269802b003200b4246803b006a05e42bd83b901561e5a01ac00f003e0194015802d0016134c51f80350d260ee42bd8ae7038627fa01dc02d06620064103853908a60aec01a857b03861cbc40187ab084215642f9886702a213ac2d64035805a1a140648b390cc100ae032801f001e2b04015802d811a1f42015c00b003e0cc4015857b0dfd00ae00584d30141007e005802b005a10743d5824b003e1e540ff8b2314d1007e005802b005a10743d5801f0496247c4b1402d801600ac2a6800f0f9e13fc0b187090f7a134c027853911fa03a4120824b12021eac35b86bd04d607cc2fe86c50cea16741198afb028e03dc0d980cd019e0a7c18c8583033a118200fc00b003e19ec4e9401f8016003c3e787f7003e153427f8163033603a200fc1ef102e002c3fb84d3001e1f3c55e86750d2e28fc2c0400f806a007c007812f0059007e33d800a801f007c005800f0a9a09242e486bd0cea00f401ac06b0059003e01684b1005a2b04016800b006a19ec007801f07fa15ec09c85b5021e020c01d4035805a00d4258403b82ba200a01ac02d003e006403284710af61fe4397880307fa020c0bf402d803e0b0400584d30056153412485c90d861af435f85ed0cea18b40268351006a05040e7848f083a04f401685eb034e1ad422d830709ea00fc2f44035809a0d44015854d0016007c12485c90d8617b435b86c50bfa17c438487bd0582134c3b3804f0a7200ec1e4807711fa00d4125872d0f5609ac0f987a313de015457d8007019a200404b802914aa07440af81a90bba05142c840778a9a002c2e486bd0cea134c27884770dee26644f8807388ae05140e883e8809b00ac2a6800b003e09242e486bf0c5a1af433a86c30bda1adc38487bd0582134c3fb80730282073c247841d148207340a1813d005a069c183814f09ea06542f285e70b2a18ec02682e901a227e419c4073803e00ac3fb854d001609242e486b70d8a1c243de8767009e14e401d806f006a1cb40cb8801077a0ae4003807300eb097c216862480e70dd4022c4490701001e0038956804f020c203854d001609242e486c30ba21adc2fe86bd04d6011403b8055028a0a9401385a2806b129c01a889f120a0f12037c5390a9a002c2e486b70d8a1bdc4cc89bb026e04fc0a281d1045900ee027802b0a9a002c00f82490b921c243de803103dd00ae01581410016134c0e789c913a500ae40b825d11f9007e01d84b1003e002c074867b083a1eac01585b3016a29a2015c02b01d10106005847709e2134c33886930d6e) (q (ReplayFast.packedGroup 5 0x167439280cf06e22954014815f03a21774493832f05a500561a88009001e002c03b80350492091401c80e4802707bc00280090a9a002c00784ff002e14b426984f1008220ec36289870c3a006c51789e113760acc0da84250c320a640e880d914a60ec412480e0801b0014004854d0016003c27f80170a5a134c00c800d0eaa1b64000875d0e260eac0c1816b030a241c03486a50d4e1ab41fa8405048a193c3628833117218b419e8753002600741ac80150ebe00ac14781c500b2145c4ed82d30c2218dc15a833906ee017c048809700ae0a043a84015801613fc269800f002e002400c8005001a1d74389852d075605ac353833d052e22e4009854d120e09143a9818300d200043ab83bd05720054534827711ca029c0b6828f00ae01b408b4015800a003408f800e801b003c00687c50e460054171853a802b003400584ff001e002400c854d008201dc3628241049209144dd80690f4209a4011400d801613fc269800f002e002400c854d0a5a003438e81ab0306241c0288069048a007c3cd85a9044a1e12006c009001e0054120824900d2007c17185b3044a003c0048015048209241228069003e009400687188047008c147402b84d201740a3857300be04d2006c00f0a5a002c27f80170a8e03cc0064025894e01a41c583ab13521c6415c8023051e018402e402383d2076c056401f80121534005800f09fe005c26984f100821b144dd8269051e071406c82b108461a541ab8a88802b00242a6800b001e14b42e489070d6e0e2c1d589a90d8a005417182b9000e1c5c135871904960114004800b001e15342e486b70d8a14b4483838b000e09a403a828e802b003c004854d0a5a002c48383ab0da21c6c2e486b700de278c38b4005800a058404580090016003c27f801709a600540c3800b09fe003c00c8008802b0f3c0808024800b002400584ff001e006400287570eba005436c875500121534005800f0a5a241c1c8875f02ca1d4403781ee800b002c27f800f0012006400287c5002a00bc00287850f5e1bac004806f165d001600480850492007c00281490435007e004854d0016003c2e486bd0cea150427f834b13322cac00f40198abe082a009c0090a9a003c296800b120e068c06c400980160ca4004800b001e13fc00b852d0056004c011872e80271604004800f0a5a026400c8617002500ae00482c10016003c27f80170a5a134c015802d0912061c3fc402d8b0200ae00482c1001e00ac3b4803b005e141c3cb808b01cd00ae00584d3001e14b400480990d4e027c30b804a80470ecc010c547003207ba00ec00b001e13fc00b801c80331ab431686a71172) (ReplayFast.packedGroup 4 0xc005832900121534005800f09fe005c2968001000a001c0638907049208f4003821d0a8d001e16083a701361d72002c0090a9a002c007852d000a06ec4834005800a0004004854d001e002c1c583ad02ea09242e4800d03dd0016000800b001e13fc00b852d0042003c004800107660e9c00382490716000400783b3074e0e6c3f7800b00121c8c00380110dea15342e4800d000a1574583400d8d7a19d435b883b0012002c4c382c51221001e3918a1b017d0016004854d0016003c2e486bf0c5a007426984ff002e1af433a8aff0d6e1b142fe85f1000214b4475826b03e6106c2ce80f7070a033c14f80910b060744014400180121534005800f0a5a00341a880070002241c12482450479000600280070e2600043ab800d00121534005800f09fe14b41d88039073e1d7c04982cf024a106c11286c912ae07fc3a882690371001e00680090a9a003c296800b000e241c12082490381001e009800d00120e2c0ba8249071600140068013002a003c0038071073e089417180a8800f0034009838b02ea001400a871d05c61c5c00383050e32052412581110401001e36880090a9a002c00785c90d7e18b400e84d309fe005c35e867515fe1adc36285fd0be20e2c29688eb04d607cc013800715f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h50 h58 h63 h64 h66 h73 h90 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4144,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2344,Z3610⟩,⟨Z451,Z1590,Z2653,Z3787⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z2860,Z3929⟩,⟨(R Z1018 u92 92),(R (R Z2217 u105 105) u123 123),(R u128 (R u96 Z3306 96) 128),Z4015⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u28 Z1402 28),(R u63 Z2388 63),Z3656⟩,⟨Z525,(R u50 Z1729 50),Z2680,Z3837⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57),Z3950⟩,⟨Z1087,Z2234,Z3331,Z4056⟩⟩,⟨⟨Z267,Z1500,(R Z2459 u64 64),Z3701⟩,⟨(R Z593 u92 92),Z1818,(R u113 (R u101 Z2745 101) 113),Z3878⟩,⟨(R u50 Z877 50),Z2056,Z3052,Z3971⟩,⟨(R u71 Z1174 71),Z2256,Z3425,Z4103⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1542 96),(R (R u50 Z2567 50) u58 58),Z3756⟩,⟨Z654,Z1869,Z2773,Z3905⟩,⟨Z944,(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64),Z3992⟩,⟨(R u96 Z1219 96),(R u37 Z2278 37),Z3515,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1342 28),Z2349,Z3633⟩,⟨Z479,(R u128 (R u96 Z1642 96) 128),Z2657,Z3806⟩,⟨Z759,Z1931,Z2869,Z3933⟩,⟨Z1025,(R (R Z2222 u105 105) u123 123),(R u128 (R u96 Z3310 96) 128),Z4040⟩⟩,⟨⟨Z156,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R u63 Z2401 63),Z3665⟩,⟨(R Z540 u73 73),Z1749,Z2690,Z3860⟩,⟨Z811,Z2023,(R u57 Z2928 57),Z3955⟩,⟨Z1102,Z2238,Z3338,Z4061⟩⟩,⟨⟨(R u7 Z315 7),Z1520,(R u128 Z2471 128),Z3710⟩,⟨(R Z598 u92 92),Z1824,(R u50 Z2758 50),Z3882⟩,⟨(R u90 Z892 90),(R u57 Z2074 57),(R u128 Z3095 128),Z3976⟩,⟨Z1186,Z2260,Z3439,Z4107⟩⟩,⟨⟨(R u71 Z361 71),Z1553,(R Z2616 u49 49),Z3760⟩,⟨Z673,(R u37 Z1879 37),(R Z2805 u114 114),Z3913⟩,⟨Z952,(R (R Z2166 u105 105) u122 122),(R (R Z3184 u58 58) u64 64),Z3997⟩,⟨(R u96 Z1225 96),Z2299,Z3525,Z4127⟩⟩⟩,⟨⟨⟨⟨Z61,Z4160,Z61,Z61⟩,(R u28 Z1349 28),Z2368,Z3644⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),(R u50 Z2661 50),Z3825⟩,⟨Z773,(R u101 Z1940 101),(R Z2881 u64 64),Z3939⟩,⟨Z1032,Z2226,Z3319,Z4045⟩⟩,⟨⟨Z185,Z1468,Z2435,Z3675⟩,⟨Z547,Z1773,(R Z2694 u114 114),Z3864⟩,⟨(R u65 Z843 65),Z2028,(R u57 Z3002 57),Z3960⟩,⟨(R u7 Z1141 7),Z2242,Z3382,Z4082⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1530 96),(R u121 (R u113 Z2532 113) 121),Z3718⟩,⟨Z612,Z1842,(R u50 Z2765 50),Z3895⟩,⟨Z917,Z2117,(R u57 Z3111 57),Z3982⟩,⟨Z1198,Z2265,Z3458,Z4112⟩⟩,⟨⟨(R u1 Z392 1),(R u63 Z1571 63),Z2630,Z3775⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),(R u63 Z2811 63),Z3919⟩,⟨Z966,Z2177,(R (R u63 Z3233 63) u64 64),Z4005⟩,⟨Z1231,Z2332,Z3572,Z4133⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2380,Z3651⟩,⟨Z512,Z1723,Z2665,Z3829⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1973 7) 37),(R u128 Z2894 128),Z3944⟩,⟨(R Z1072 u69 69),Z2230,Z3324,Z4051⟩⟩,⟨⟨(R Z190 u66 66),(R Z1494 u89 89),Z2442,Z3691⟩,⟨(R u28 Z558 28),Z1799,(R u37 Z2703 37),Z3874⟩,⟨(R u113 (R u65 Z856 65) 113),Z2033,(R u63 (R u57 Z3012 57) 63),Z3966⟩,⟨(R u7 Z1149 7),Z2252,Z3388,Z4093⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R u90 Z1537 90) 96),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3733⟩,⟨Z628,Z1865,Z2769,Z3899⟩,⟨Z932,Z2135,(R u63 (R u57 Z3118 57) 63),Z3988⟩,⟨(R u96 Z1210 96),Z2269,Z3483,Z4117⟩⟩,⟨⟨Z440,(R u96 Z1581 96),(R u50 Z2649 50),Z3782⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),(R u63 Z2824 63),Z3923⟩,⟨Z982,Z2195,(R u128 Z3301 128),Z4010⟩,⟨(R u57 Z1254 57),Z2340,Z3586,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2345,Z3613⟩,⟨Z453,(R Z1605 u127 127),Z2654,Z3789⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),Z2862,Z3930⟩,⟨(R Z1020 u92 92),(R Z2218 u105 105),(R u128 Z3307 128),Z4034⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z1403 28),Z2389,Z3658⟩,⟨Z526,Z1730,Z2681,Z3854⟩,⟨(R u96 Z801 96),(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57),Z3951⟩,⟨Z1091,Z2235,Z3332,Z4057⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1508,(R Z2460 u64 64),Z3703⟩,⟨(R Z595 u92 92),Z1819,Z2753,Z3879⟩,⟨(R u50 Z880 50),Z2061,(R u28 Z3061 28),Z3972⟩,⟨(R u71 Z1175 71),Z2257,Z3427,Z4104⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1543 90),Z2594,Z3757⟩,⟨Z664,Z1870,(R Z2801 u114 114),Z3906⟩,⟨Z945,(R Z2143 u58 58),(R (R Z3180 u58 58) u64 64),Z3994⟩,⟨Z1220,(R u37 Z2281 37),Z3519,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4151,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u28 Z1344 28),Z2356,Z3635⟩,⟨(R u90 Z482 90),(R u128 (R u96 Z1647 96) 128),(R u50 Z2658 50),Z3820⟩,⟨Z762,(R u101 Z1932 101),Z2871,Z3934⟩,⟨Z1027,Z2223,(R u128 (R Z3311 u127 127) 128),Z4041⟩⟩,⟨⟨Z161,(R (R u28 (R Z1416 u26 26) 28) u32 32),Z2404,Z3666⟩,⟨(R Z541 u73 73),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2691,Z3861⟩,⟨(R u1 Z823 1),Z2025,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3956⟩,⟨Z1124,Z2239,Z3339,Z4062⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R u90 Z1527 90) 96),Z2483,Z3712⟩,⟨Z602,Z1830,(R u50 Z2760 50),Z3883⟩,⟨(R u90 Z895 90),(R u57 Z2076 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3977⟩,⟨Z1189,Z2262,Z3443,Z4109⟩⟩,⟨⟨(R u71 Z365 71),(R u63 Z1566 63),(R Z2618 u49 49),Z3761⟩,⟨Z675,(R u37 Z1880 37),Z2806,Z3915⟩,⟨Z958,(R (R Z2167 u105 105) u122 122),(R (R Z3209 u122 122) u125 125),Z4000⟩,⟨(R u96 Z1226 96),(R u101 Z2304 101),Z3531,Z4128⟩⟩⟩,⟨⟨⟨⟨Z88,Z4162,Z88,Z88⟩,Z1358,Z2372,Z3645⟩,⟨Z496,(R u37 (R u1 Z1672 1) 37),(R u50 Z2662 50),Z3826⟩,⟨Z776,Z1958,(R Z2883 u64 64),Z3940⟩,⟨(R Z1046 u5 5),Z2227,Z3321,Z4046⟩⟩,⟨⟨Z186,Z1469,Z2436,Z3677⟩,⟨(R u28 Z549 28),Z1787,(R Z2695 u114 114),Z3866⟩,⟨(R u113 (R u65 Z847 65) 113),Z2029,(R u57 Z3003 57),Z3961⟩,⟨(R u7 Z1145 7),Z2243,Z3384,Z4085⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1531 90),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3719⟩,⟨(R Z620 u5 5),Z1843,(R u50 Z2766 50),Z3896⟩,⟨Z924,Z2122,(R u57 Z3112 57),Z3983⟩,⟨Z1201,Z2266,Z3469,Z4114⟩⟩,⟨⟨(R u1 Z396 1),(R u63 Z1572 63),(R Z2645 u123 123),Z3776⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z2813,Z3920⟩,⟨Z970,Z2191,(R (R u63 Z3234 63) u64 64),Z4007⟩,⟨(R u57 Z1248 57),Z2333,Z3575,Z4135⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2382,Z3652⟩,⟨Z514,(R u50 Z1724 50),Z2666,Z3830⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),(R u128 Z2903 128),Z3946⟩,⟨Z1076,Z2231,Z3325,Z4053⟩⟩,⟨⟨Z261,(R (R Z1495 u89 89) u125 125),Z2444,Z3692⟩,⟨(R u28 Z560 28),(R Z1813 u97 97),(R u37 Z2716 37),Z3875⟩,⟨Z864,Z2034,(R u57 Z3013 57),Z3968⟩,⟨(R u71 Z1165 71),Z2253,Z3390,Z4095⟩⟩,⟨⟨(R u71 Z332 71),(R u96 (R u90 Z1538 90) 96),(R u50 (R Z2564 u49 49) 50),Z3752⟩,⟨(R (R Z647 u69 69) u73 73),Z1866,(R u50 Z2770 50),Z3900⟩,⟨Z935,(R Z2138 u58 58),(R u57 Z3123 57),Z3989⟩,⟨(R u96 Z1213 96),Z2270,Z3498,Z4118⟩⟩,⟨⟨Z441,(R u96 Z1582 96),(R u50 Z2650 50),Z3783⟩,⟨(R u7 Z725 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2829,Z3924⟩,⟨Z993,Z2203,(R u128 (R u96 Z3303 96) 128),Z4012⟩,⟨(R u90 Z1331 90),Z2341,Z3587,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4148,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2346,Z3620⟩,⟨Z458,(R u128 (R u96 Z1636 96) 128),Z2655,Z3791⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),Z2863,Z3931⟩,⟨(R Z1021 u92 92),(R (R Z2219 u105 105) u123 123),(R u128 (R u96 Z3308 96) 128),Z4038⟩⟩,⟨⟨Z141,(R u28 Z1404 28),(R u63 Z2392 63),Z3661⟩,⟨Z529,(R u50 Z1732 50),Z2682,Z3858⟩,⟨Z802,Z2011,(R u57 Z2924 57),Z3952⟩,⟨Z1094,Z2236,Z3336,Z4058⟩⟩,⟨⟨(R u7 Z306 7),Z1509,(R Z2461 u64 64),Z3707⟩,⟨(R Z596 u92 92),Z1820,(R u50 Z2754 50),Z3880⟩,⟨(R u50 Z883 50),(R u57 Z2067 57),(R u28 Z3072 28),Z3973⟩,⟨Z1182,Z2258,Z3433,Z4105⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1544 90),Z2600,Z3758⟩,⟨Z668,(R u37 Z1873 37),(R Z2802 u114 114),Z3907⟩,⟨Z947,(R (R Z2164 u105 105) u122 122),(R (R Z3181 u58 58) u64 64),Z3995⟩,⟨(R u96 Z1222 96),(R u37 Z2285 37),Z3521,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z1346 28),Z2361,Z3641⟩,⟨(R u90 Z485 90),(R u128 (R u96 Z1648 96) 128),(R u50 Z2659 50),Z3823⟩,⟨Z769,(R u101 Z1936 101),Z2875,Z3935⟩,⟨Z1028,Z2224,Z3317,Z4042⟩⟩,⟨⟨Z164,Z1447,Z2415,Z3668⟩,⟨(R Z545 u73 73),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2692,Z3862⟩,⟨(R Z833 u49 49),Z2026,(R u63 (R u57 Z3000 57) 63),Z3957⟩,⟨(R u7 Z1137 7),Z2240,Z3351,Z4063⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1528 96),(R u121 (R u113 Z2525 113) 121),Z3713⟩,⟨Z605,Z1839,Z2762,Z3884⟩,⟨(R u90 Z901 90),(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63),Z3978⟩,⟨Z1194,Z2263,Z3445,Z4110⟩⟩,⟨⟨(R u71 Z366 71),(R u63 Z1568 63),Z2619,Z3762⟩,⟨Z678,(R u37 (R Z1888 u5 5) 37),Z2807,Z3916⟩,⟨Z961,(R (R Z2168 u105 105) u122 122),(R u63 Z3226 63),Z4001⟩,⟨Z1227,Z2329,Z3534,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4163,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1367,Z2377,Z3647⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),(R u50 Z2663 50),Z3827⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),Z3941⟩,⟨(R Z1049 u5 5),Z2228,Z3322,Z4047⟩⟩,⟨⟨Z187,Z1470,Z2437,Z3689⟩,⟨Z551,Z1788,(R Z2696 u114 114),Z3868⟩,⟨(R u65 Z849 65),Z2030,(R u63 (R u57 Z3010 57) 63),Z3963⟩,⟨(R u7 Z1146 7),Z2250,Z3385,Z4087⟩⟩,⟨⟨(R u71 Z327 71),(R u90 Z1532 90),(R u50 Z2553 50),Z3721⟩,⟨(R Z621 u5 5),Z1844,Z2767,Z3897⟩,⟨Z926,Z2126,(R u63 (R u57 Z3116 57) 63),Z3985⟩,⟨(R Z1203 u32 32),Z2267,Z3472,Z4115⟩⟩,⟨⟨(R u1 Z398 1),(R Z1574 u32 32),Z2647,Z3778⟩,⟨(R u7 Z716 7),(R u101 Z1895 101),(R u63 Z2815 63),Z3921⟩,⟨Z971,Z2193,(R (R u63 Z3235 63) u64 64),Z4008⟩,⟨(R u57 Z1251 57),Z2335,Z3581,Z4136⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2383,Z3653⟩,⟨Z515,(R u50 Z1726 50),Z2667,Z3833⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1988 71) 101),Z2908,Z3948⟩,⟨Z1077,Z2232,Z3327,Z4054⟩⟩,⟨⟨Z262,(R (R Z1496 u89 89) u125 125),(R Z2456 u64 64),Z3694⟩,⟨Z564,(R Z1814 u97 97),(R Z2722 u49 49),Z3876⟩,⟨(R u50 Z868 50),Z2054,(R u57 Z3014 57),Z3969⟩,⟨(R u71 Z1167 71),Z2254,Z3401,Z4097⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 (R u90 Z1539 90) 96),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3753⟩,⟨Z652,Z1867,(R u50 Z2771 50),Z3901⟩,⟨Z938,(R Z2140 u58 58),(R u57 Z3124 57),Z3990⟩,⟨Z1215,Z2275,Z3500,Z4119⟩⟩,⟨⟨Z444,(R u96 Z1584 96),(R u50 Z2651 50),Z3784⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R Z2856 u127 127),Z3925⟩,⟨Z1012,Z2205,(R u128 Z3304 128),Z4013⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2342,Z3589,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1341,Z2348,Z3632⟩,⟨(R u90 Z478 90),(R u128 (R u96 Z1641 96) 128),Z2656,Z3801⟩,⟨Z758,(R u37 Z1912 37),Z2866,Z3932⟩,⟨(R Z1022 u92 92),(R (R Z2220 u105 105) u123 123),(R u128 (R u96 Z3309 96) 128),Z4039⟩⟩,⟨⟨Z152,(R u28 Z1414 28),(R u63 Z2394 63),Z3663⟩,⟨Z538,Z1734,Z2683,Z3859⟩,⟨(R u96 Z803 96),Z2022,(R u57 Z2925 57),Z3953⟩,⟨Z1098,Z2237,Z3337,Z4060⟩⟩,⟨⟨(R u7 Z314 7),Z1510,(R u128 Z2464 128),Z3708⟩,⟨(R Z597 u92 92),Z1821,Z2757,Z3881⟩,⟨Z891,(R u57 Z2070 57),(R (R Z3073 u58 58) u64 64),Z3975⟩,⟨Z1183,Z2259,Z3437,Z4106⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1545 90),(R Z2615 u49 49),Z3759⟩,⟨Z671,(R u37 Z1875 37),(R Z2804 u114 114),Z3908⟩,⟨Z948,(R Z2165 u105 105),(R Z3183 u58 58),Z3996⟩,⟨(R u96 Z1223 96),(R u37 Z2294 37),Z3524,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4159,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1347 28),Z2366,Z3642⟩,⟨(R (R Z488 u66 66) u73 73),(R u96 (R Z1653 u92 92) 96),(R u50 Z2660 50),Z3824⟩,⟨Z771,(R u101 Z1938 101),(R Z2880 u64 64),Z3936⟩,⟨Z1030,Z2225,Z3318,Z4043⟩⟩,⟨⟨Z184,Z1448,(R Z2432 u127 127),Z3670⟩,⟨Z546,Z1765,Z2693,Z3863⟩,⟨(R u65 Z840 65),Z2027,(R u57 Z3001 57),Z3958⟩,⟨(R u7 Z1139 7),Z2241,Z3352,Z4079⟩⟩,⟨⟨(R u71 Z319 71),(R u96 Z1529 96),(R u121 (R u113 Z2529 113) 121),Z3716⟩,⟨Z609,Z1841,(R u50 Z2764 50),Z3885⟩,⟨(R (R Z913 u66 66) u114 114),Z2086,(R u57 Z3110 57),Z3980⟩,⟨Z1195,Z2264,Z3446,Z4111⟩⟩,⟨⟨Z386,(R u63 Z1569 63),(R Z2620 u49 49),Z3763⟩,⟨Z704,(R u101 Z1889 101),(R u63 Z2808 63),Z3918⟩,⟨Z964,Z2170,(R (R u63 Z3232 63) u64 64),Z4003⟩,⟨(R u96 Z1228 96),Z2330,Z3545,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4165,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1388 u89 89) u92 92),Z2379,Z3649⟩,⟨Z503,Z1712,Z2664,Z3828⟩,⟨(R Z783 u32 32),(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),Z3943⟩,⟨Z1054,Z2229,Z3323,Z4048⟩⟩,⟨⟨(R Z189 u66 66),Z1471,Z2440,Z3690⟩,⟨(R u28 Z552 28),Z1791,Z2700,Z3873⟩,⟨(R u113 (R u65 Z853 65) 113),Z2031,(R u63 (R u57 Z3011 57) 63),Z3964⟩,⟨(R u7 Z1148 7),Z2251,Z3386,Z4089⟩⟩,⟨⟨(R u71 Z328 71),(R u90 Z1533 90),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3722⟩,⟨(R Z625 u5 5),Z1854,Z2768,Z3898⟩,⟨Z928,Z2128,(R u63 (R u57 Z3117 57) 63),Z3987⟩,⟨Z1209,Z2268,Z3477,Z4116⟩⟩,⟨⟨Z410,(R u96 Z1580 96),(R u50 Z2648 50),Z3780⟩,⟨(R u7 Z720 7),(R u101 Z1896 101),(R u63 Z2817 63),Z3922⟩,⟨Z977,Z2194,(R (R u63 Z3236 63) u64 64),Z4009⟩,⟨(R u57 Z1253 57),Z2336,Z3585,Z4137⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1392 u92 92) u123 123),(R u63 Z2385 63),Z3654⟩,⟨Z519,(R u50 Z1728 50),Z2678,Z3835⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z3949⟩,⟨Z1082,Z2233,Z3328,Z4055⟩⟩,⟨⟨Z264,(R (R Z1498 u89 89) u125 125),(R Z2458 u64 64),Z3696⟩,⟨Z568,(R Z1817 u97 97),(R u113 (R u101 Z2738 101) 113),Z3877⟩,⟨(R u50 Z871 50),Z2055,(R u57 Z3015 57),Z3970⟩,⟨(R u71 Z1172 71),Z2255,Z3422,Z4099⟩⟩,⟨⟨Z334,(R u96 Z1540 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3754⟩,⟨Z653,Z1868,(R u50 Z2772 50),Z3902⟩,⟨Z940,(R Z2141 u58 58),Z3158,Z3991⟩,⟨(R u96 Z1217 96),Z2276,Z3501,Z4122⟩⟩,⟨⟨Z447,(R u96 Z1585 96),Z2652,Z3786⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),Z2859,Z3926⟩,⟨(R Z1017 u92 92),Z2214,(R u128 (R u96 Z3305 96) 128),Z4014⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2343,Z3593,Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
