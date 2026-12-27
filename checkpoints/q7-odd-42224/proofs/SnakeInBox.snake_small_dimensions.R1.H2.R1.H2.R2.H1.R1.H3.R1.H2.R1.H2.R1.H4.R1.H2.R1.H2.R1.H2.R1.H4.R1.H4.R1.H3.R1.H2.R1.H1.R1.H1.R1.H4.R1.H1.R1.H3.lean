import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2475748 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6789194545579406164104) (lf 5973401673) (lf 3522881)) (node (lf 5435957257) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3473789)) (node (lf 18143619768341) (lf 1144019321196232862) (lf 139104127639725) (lf 123157516910646)) (node (lf 123705863938201) (lf 14027432133) (lf 1024097) (lf 123705863938201))) (node (node (lf 4630683653) (lf 103915728511141) (lf 123709622509769) (lf 3244369)) (node (lf 5570224147) (lf 104465886920854) (lf 131407277777063) (lf 16912539772)) (node (lf 6789122479188201341064) (lf 97926090784102505085681668) (lf 17114718383) (lf 14362001472)) (node (lf 55528894275619) (lf 12396644407632502292496) (lf 3547567) (lf 55528894275619))) (node (node (lf 1368199) (lf 12819243183) (lf 68725718556749) (lf 3375461)) (node (lf 46732801187861) (lf 33539064504349) (lf 7047028777) (lf 139648446742556)) (node (lf 720662262378037388) (lf 56630687899719) (lf 1666396739890462770) (lf 126457259802696)) (node (lf 95119098552453) (lf 48933972369477) (lf 3408153) (lf 95119098552453))) (node (node (lf 6198790635083801870468) (lf 11879686313) (lf 123709958062288) (lf 3391859)) (node (lf 47832447000599) (lf 103916332482716) (lf 7181459499) (lf 125355869110316)) (node (lf 14966579355) (lf 128106595147913) (lf 2089147) (lf 138552827412566)) (node (lf 100616656707747) (lf 103367511432038939215151126) (lf 3391797) (lf 100616656707747)))) (node (node (node (lf 1597573) (lf 8560118009301034123400) (lf 6510288981) (lf 3211591)) (node (lf 10805715085) (lf 30239992635415) (lf 127558718357668) (lf 12214919222)) (node (lf 18143619751945) (lf 565315) (lf 16980484301) (lf 12482773050)) (node (lf 1335331) (lf 15906480269) (lf 3187075) (lf 1335331))) (node (node (lf 10000375941) (lf 8707655931444491223180) (lf 123709622493337) (lf 3424597)) (node (lf 1220629) (lf 11584834534455804051498) (lf 127558852591782) (lf 10201071640)) (node (lf 7969822190145161576584) (lf 125907840344261) (lf 15906513073) (lf 16912449600)) (node (lf 29139809902597) (lf 123709085556881) (lf 3227913) (lf 29139809902597))) (node (node (lf 40134925950981) (lf 16040452263) (lf 53332690034775) (lf 3539301)) (node (lf 117108257235091) (lf 35738221977629) (lf 15638257865) (lf 11274813480)) (node (lf 846764701413179532) (lf 7896134315035445444742) (lf 974903) (lf 16912449615)) (node (lf 1026915284316102818) (lf 12544200349672429731860) (lf 3244321) (lf 1026915284316102818))) (node (node (lf 95118293049477) (lf 3691421747) (lf 1013431976446263456) (lf 3375481)) (node (lf 84023517438318590189256710) (lf 1564735) (lf 68726792478821) (lf 12482723892)) (node (lf 1318945) (lf 8560262138234951729288) (lf 8389500989) (lf 139653010145376)) (node (lf 127005875314855) (lf 122060287959238) (lf 3522869) (lf 127005875314855)))) (node (node (node (lf 1597587) (lf 10994736874783114616866) (lf 5973385241) (lf 3457353)) (node (lf 11879456905) (lf 11437512784544503578646) (lf 57731273482311) (lf 1597575)) (node (lf 10330573015638421438472) (lf 1614019) (lf 139104127393965) (lf 138550948364346)) (node (lf 11476983971) (lf 778319) (lf 3260675) (lf 11476983971))) (node (node (lf 13221798021) (lf 3288719399) (lf 1794139) (lf 3359063)) (node (lf 46731190509587) (lf 12819325083) (lf 57731273498697) (lf 126454038577176)) (node (lf 102815008792731) (lf 125908377247941) (lf 130857454665904) (lf 14362894422)) (node (lf 55528894341157) (lf 15101206673) (lf 3260687) (lf 55528894341157))) (node (node (lf 40134926082057) (lf 35737416605737) (lf 140202833862875) (lf 3539303)) (node (lf 117108257235077) (lf 33538661785629) (lf 15638241449) (lf 125355600674856)) (node (lf 6375596055) (lf 40136939708425) (lf 974937) (lf 117661971955796)) (node (lf 1368103) (lf 118761551593620) (lf 3375401) (lf 1368103))) (node (node (lf 9961593105864873607174) (lf 3959873587) (lf 6778806307) (lf 3473785)) (node (lf 100615985504407) (lf 69823216705591) (lf 68726792429613) (lf 14227767348)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 16980476092) (lf 139653412798566)) (node (lf 1384489) (lf 999917878962077846) (lf 3506487) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1053944579064422562) (lf 5973286937) (lf 3195211)) (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 108203214782563847118798886) (lf 14227767303)) (node (lf 101715631349909) (lf 55531042054213) (lf 16040943847) (lf 13422362688)) (node (lf 29139809902627) (lf 1958095) (lf 3416479) (lf 29139809902627))) (node (node (lf 319495) (lf 4228243495) (lf 68725718605909) (lf 3211615)) (node (lf 29138736029701) (lf 35738222026797) (lf 57731273269289) (lf 102265050841116)) (node (lf 981886983952621714) (lf 7822338331541218279556) (lf 974899) (lf 17047249022)) (node (lf 88255274414894044026257412) (lf 6107619411) (lf 3211543) (lf 88255274414894044026257412))) (node (node (lf 92919001325701) (lf 97318524526761) (lf 140202699612375) (lf 3309935)) (node (lf 1237015) (lf 103916399599773) (lf 7449976939) (lf 11543150636)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 2072795) (lf 139652204838996)) (node (lf 56628540203047) (lf 1761367) (lf 3309867) (lf 56628540203047))) (node (node (lf 927837191354318982) (lf 3959840787) (lf 57731139264581) (lf 3219847)) (node (lf 118209782145171) (lf 140200551866551) (lf 13429788191944845393964) (lf 17046683700)) (node (lf 88521357631641) (lf 1053962173398220994) (lf 140203706269886) (lf 88521357631641)) (node (lf 10920940892388331929608) (lf 5973401685) (lf 3211583) (lf 10920940892388331929608))))) (node (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 48934106505241) (lf 3547567)) (node (lf 3288604689) (lf 11363464594523139899412) (lf 13134568226422339960868) (lf 3383707)) (node (lf 13745439023113) (lf 35738356162593) (lf 16980484325) (lf 126456051843126)) (node (lf 123705863938193) (lf 15906513101) (lf 1024065) (lf 123705863938193))) (node (node (lf 4630814725) (lf 130304812884133) (lf 123709622509721) (lf 3195219)) (node (lf 10134659219) (lf 101717107875993) (lf 130857454854342) (lf 17046757502)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 9372022478413690945710) (lf 15033172032)) (node (lf 29140078370853) (lf 123709085556937) (lf 3383707) (lf 29140078370853))) (node (node (lf 1630343) (lf 16040468655) (lf 51132995575837) (lf 3391845)) (node (lf 46732801122309) (lf 68723570860085) (lf 15638257893) (lf 94569274638376)) (node (lf 846764701413228692) (lf 98530627489893313900199942) (lf 1040503) (lf 138551887888456)) (node (lf 125905692598437) (lf 51132995624981) (lf 3424537) (lf 125905692598437))) (node (node (lf 1155085) (lf 11879686289) (lf 1013431976446263456) (lf 3473779)) (node (lf 47832446984211) (lf 138551150198956) (lf 16040960235) (lf 138550008840236)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 1925307) (lf 139652339056726)) (node (lf 127004935774371) (lf 103367511405016791359471638) (lf 3424565) (lf 127004935774371)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 53332287332377) (lf 3227975)) (node (lf 11879456909) (lf 34638307581975) (lf 129757741613220) (lf 12483354682)) (node (lf 10330573015638421454868) (lf 581699) (lf 16980484269) (lf 13087752250)) (node (lf 2617548835) (lf 1062963875027648652) (lf 3195139) (lf 2617548835))) (node (node (lf 13221601413) (lf 8707709976289488486540) (lf 119311307448473) (lf 3473749)) (node (lf 29138736029715) (lf 11584834534455804051482) (lf 130857387475110) (lf 109961363914776)) (node (lf 7969822190145161560200) (lf 125908377215173) (lf 130857723298000) (lf 17046683712)) (node (lf 55528894308389) (lf 14027432081) (lf 3162383) (lf 55528894308389))) (node (node (lf 22541666230281) (lf 8781505959783715651750) (lf 53332690001951) (lf 3359079)) (node (lf 117108525670547) (lf 68723839311925) (lf 15638257833) (lf 109962437656616)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 7986798679) (lf 16913129596)) (node (lf 1026913085091496068) (lf 12544182333624451366932) (lf 3178789) (lf 1026913085091496068))) (node (node (lf 112711552966797) (lf 3959857203) (lf 123709555343520) (lf 3408249)) (node (lf 87421443301523) (lf 35738356244535) (lf 59930565189677) (lf 524340)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 68726792364093) (lf 138553766936676)) (node (lf 100617059360931) (lf 999917878962077846) (lf 3359031) (lf 100617059360931)))) (node (node (node (lf 1597603) (lf 96218878664867) (lf 6510288969) (lf 3490121)) (node (lf 14026940553) (lf 11437512780695877238806) (lf 57731273252903) (lf 13422362631)) (node (lf 88520954929301) (lf 1630403) (lf 9298226494919463764140) (lf 139650460008506)) (node (lf 93469629776035) (lf 909391) (lf 3293443) (lf 93469629776035))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 6376104027) (lf 3473751)) (node (lf 46732801122323) (lf 855787295844155546) (lf 57731273498665) (lf 138548666662936)) (node (lf 102814874558611) (lf 117111747289221) (lf 129757943038128) (lf 15302418532)) (node (lf 55528357404677) (lf 5839167571) (lf 3293455) (lf 55528357404677))) (node (node (lf 79790579942186610048679940) (lf 26941055115281) (lf 140202833862871) (lf 3244397)) (node (lf 117108525670533) (lf 68723570810925) (lf 128108474212521) (lf 126455112319016)) (node (lf 6375858207) (lf 48933166948361) (lf 206716105719896) (lf 125358553464916)) (node (lf 30239321546787) (lf 14497259668) (lf 3408169) (lf 30239321546787))) (node (node (lf 1302673) (lf 3691405347) (lf 7181492323) (lf 3506553)) (node (lf 118208171548823) (lf 96114251527134608856825886) (lf 59930162339885) (lf 14362001460)) (node (lf 53328528744465) (lf 1679555) (lf 2089087) (lf 139654889193596)) (node (lf 22542605918217) (lf 122060220711062) (lf 3522871) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 123709622509781) (lf 3244363)) (node (lf 1204243) (lf 104465954168998) (lf 108203214755541699262988326) (lf 14362402902)) (node (lf 101715094446217) (lf 46734143692805) (lf 17114718443) (lf 647232)) (node (lf 55528088969251) (lf 1712209) (lf 3449251) (lf 55528088969251))) (node (node (lf 581639) (lf 7449468967) (lf 51133398294557) (lf 3244383)) (node (lf 46730922074117) (lf 35738222026781) (lf 7047258185) (lf 10469507100)) (node (lf 1286173) (lf 8412634141899923931268) (lf 811091) (lf 116561655005256)) (node (lf 95119098552483) (lf 5839151123) (lf 3227927) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 11879702701) (lf 9371954918371161129118) (lf 3342703)) (node (lf 30238247673875) (lf 139100906021037) (lf 7315742763) (lf 102266124582956)) (node (lf 14966595743) (lf 99135754527527676485877768) (lf 2072763) (lf 123159664394326)) (node (lf 88858040197222780681601030) (lf 48934106587159) (lf 3457325) (lf 88858040197222780681601030))) (node (node (lf 1187857) (lf 33538661720085) (lf 59930430971973) (lf 3391869)) (node (lf 118209782210711) (lf 140200551866527) (lf 15906726117) (lf 102266795671606)) (node (lf 123705863954589) (lf 7315529805) (lf 1040509) (lf 123705863954589)) (node (lf 10920940892388331913224) (lf 48934106603545) (lf 3277119) (lf 10920940892388331913224))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 5973401625) (lf 3178821)) (node (lf 5436088337) (lf 1387141674136010772) (lf 129757943210180) (lf 1105972)) (node (lf 48929945346069) (lf 4362592289) (lf 15906676941) (lf 138550679928886)) (node (lf 123705863905425) (lf 15906480325) (lf 794689) (lf 123705863905425))) (node (node (lf 10000343173) (lf 6936768500368374268044) (lf 119311441666201) (lf 3375445)) (node (lf 10403111059) (lf 12416516248) (lf 130857454854310) (lf 92369177608216)) (node (lf 7969822190145161576596) (lf 97926681115943859833552900) (lf 16040960177) (lf 15301640256)) (node (lf 24741763391493) (lf 14027432137) (lf 3178761) (lf 24741763391493))) (node (node (lf 1122313) (lf 11745452199) (lf 68725718556701) (lf 3457381)) (node (lf 83418980732527781374738436) (lf 68723570860077) (lf 128108608659657) (lf 11274715176)) (node (lf 846764701413228684) (lf 98531217821735768159698950) (lf 974951) (lf 139651399532616)) (node (lf 125905424130181) (lf 46734814781461) (lf 3490073) (lf 125905424130181))) (node (node (lf 95118293082253) (lf 11879653521) (lf 123709958062240) (lf 3539315)) (node (lf 47832447049751) (lf 138551150198940) (lf 1941739) (lf 139649520484396)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 1794235) (lf 126458870415456)) (node (lf 100617059377319) (lf 103367511432038939215052822) (lf 3473717) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 1400875) (lf 5973385289) (lf 3342663)) (node (lf 14026940557) (lf 11437260579116744491030) (lf 1062977070777794724) (lf 524295)) (node (lf 10330573011789929414664) (lf 680003) (lf 15906480301) (lf 116560715481146)) (node (lf 11208532131) (lf 663631) (lf 3227907) (lf 11208532131))) (node (node (lf 11074183301) (lf 8707709974640019669132) (lf 123709622395033) (lf 3490133)) (node (lf 46730922074131) (lf 11584825526706189451290) (lf 1908841) (lf 117657945423896)) (node (lf 1269787) (lf 117111478853765) (lf 130857723297968) (lf 13423370312)) (node (lf 55528088969221) (lf 15101206729) (lf 3211535) (lf 55528088969221))) (node (node (lf 40133852274697) (lf 1450033) (lf 105785658228184424664121374) (lf 3408231)) (node (lf 86321931657349) (lf 68723839311917) (lf 128108608430249) (lf 117659019165736)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 7986798647) (lf 17046683727)) (node (lf 1026915284114751620) (lf 12544200349672429617172) (lf 3211559) (lf 1026915284114751620))) (node (node (lf 918828891648401540) (lf 3557187619) (lf 6913040483) (lf 3424633)) (node (lf 100615582834835) (lf 35738356211743) (lf 68726792478765) (lf 1597492)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 1711436585126035516) (lf 139653278580836)) (node (lf 127005875364007) (lf 122060287959190) (lf 3408183) (lf 127005875364007)))) (node (node (node (lf 873787397950718084) (lf 102816082665643) (lf 53332287234073) (lf 3539273)) (node (lf 11879587985) (lf 11437512784544503480342) (lf 56631493189671) (lf 13422878792)) (node (lf 84122774184073) (lf 1613893) (lf 1957999) (lf 548928)) (node (lf 1351717) (lf 1695943) (lf 3326211) (lf 1351717))) (node (node (lf 73735) (lf 7449485359) (lf 14967070875) (lf 3490135)) (node (lf 29139004497941) (lf 1548349) (lf 7047274569) (lf 139648178307096)) (node (lf 120407194820755) (lf 125908377182341) (lf 974947) (lf 16912449603)) (node (lf 55528894275589) (lf 6107603027) (lf 3326223) (lf 55528894275589))) (node (node (lf 79791760533807327459983364) (lf 35737416572945) (lf 123710025162911) (lf 3309933)) (node (lf 702645114753925252) (lf 68723570810909) (lf 15638012073) (lf 138549740404776)) (node (lf 10805829787) (lf 99135754527527676485877828) (lf 2089213) (lf 126458065109076)) (node (lf 56627600613411) (lf 118761551593620) (lf 3457321) (lf 56627600613411))) (node (node (lf 1433745) (lf 3691405331) (lf 6913024035) (lf 3539321)) (node (lf 118209782161559) (lf 105015911309487) (lf 68726792233005) (lf 15301640244)) (node (lf 53330676293657) (lf 1794253) (lf 69826438225983) (lf 53330676293657)) (node (lf 10920940892388331929636) (lf 1777753) (lf 3359035) (lf 10920940892388331929636)))) (node (node (node (lf 4630585349) (lf 59926403964965) (lf 119311441764553) (lf 3293515)) (node (lf 1543675923) (lf 104465954168982) (lf 108203214782563847118569510) (lf 15301927012)) (node (lf 119309428007061) (lf 55530236715013) (lf 17114718439) (lf 1695808)) (node (lf 29140078338083) (lf 53331750395977) (lf 3482023) (lf 29140078338083))) (node (node (lf 1122439) (lf 7449600047) (lf 53332555767885) (lf 3318163)) (node (lf 46732801155093) (lf 68723839311931) (lf 7047258153) (lf 117658213859356)) (node (lf 103914654638229) (lf 8412670172895966150788) (lf 811059) (lf 117661166649416)) (node (lf 125905424130211) (lf 102157552558725185994768402) (lf 3277079) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 11879702697) (lf 9371950412022486253726) (lf 3482023)) (node (lf 30238650343447) (lf 139100906021021) (lf 7449960547) (lf 11543248940)) (node (lf 10671579287) (lf 99135754527527676485861384) (lf 2089195) (lf 125358687682646)) (node (lf 88859811084653856798556166) (lf 48934106488855) (lf 3309873) (lf 88859811084653856798556166))) (node (node (lf 2214731785) (lf 1387141674136125476) (lf 13134568226422340206660) (lf 3416479)) (node (lf 7896026205551422750854) (lf 140200551833775) (lf 16980484331) (lf 12214337590)) (node (lf 123705863954585) (lf 6241755205) (lf 1040481) (lf 123705863954585)) (node (lf 97318121824421) (lf 53332287348809) (lf 3375425) (lf 97318121824421))))) (node (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 53332287332425) (lf 3342661)) (node (lf 5436219409) (lf 1499191) (lf 129757943210148) (lf 12214255623)) (node (lf 48929945346057) (lf 11806208975238779502624) (lf 15906676909) (lf 139650191573046)) (node (lf 725166411895472272) (lf 13758931085) (lf 3162371) (lf 725166411895472272))) (node (node (lf 11074084997) (lf 8707709976289488486564) (lf 123709622493385) (lf 3391829)) (node (lf 84672462880915) (lf 1531963) (lf 1071984270166769830) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 117111747322053) (lf 16040927409) (lf 15435874368)) (node (lf 55528357437477) (lf 15101206733) (lf 3211529) (lf 55528357437477))) (node (node (lf 22541666164741) (lf 12819226791) (lf 1826911) (lf 3506533)) (node (lf 86321931657363) (lf 35738221977645) (lf 128108608659625) (lf 100066832859176)) (node (lf 846763051944411276) (lf 127008023060679) (lf 974935) (lf 15302516836)) (node (lf 125905692565637) (lf 12544200349672429731908) (lf 3522841) (lf 125905692565637))) (node (node (lf 112711552868493) (lf 797232803100295312) (lf 123709957996704) (lf 3252619)) (node (lf 84022336846697872777953286) (lf 138551150084252) (lf 1941613) (lf 12214255668)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 2072701) (lf 138553498501216)) (node (lf 127005338443943) (lf 122610110881991) (lf 3506485) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 58827831877675) (lf 48933972287513) (lf 3408201)) (node (lf 10805715081) (lf 11437512784544503578662) (lf 1892455) (lf 1105984)) (node (lf 10330573015638421454856) (lf 811075) (lf 139104127590605) (lf 117660227125306)) (node (lf 11476967587) (lf 647239) (lf 3252619) (lf 11476967587))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 977398781112287384) (lf 3539285)) (node (lf 29139004465171) (lf 12685107355) (lf 7047274597) (lf 123155503644696)) (node (lf 87421711769747) (lf 125907571875973) (lf 130857723101360) (lf 14227767363)) (node (lf 29140078338053) (lf 14027399313) (lf 3244303) (lf 29140078338053))) (node (node (lf 40134926016521) (lf 26941189365801) (lf 123710025195735) (lf 3457383)) (node (lf 117108525703317) (lf 68723839311901) (lf 15638241481) (lf 123156577386536)) (node (lf 4228112407) (lf 1646665) (lf 7986667575) (lf 17047347326)) (node (lf 1026915284316102788) (lf 14497259716) (lf 3309863) (lf 1026915284316102788))) (node (node (lf 918828892453707908) (lf 3557187603) (lf 7181475939) (lf 3449251)) (node (lf 118207768879251) (lf 69823350956087) (lf 68726792429645) (lf 13422362676)) (node (lf 35736342732825) (lf 876635) (lf 16980484285) (lf 138553901154406)) (node (lf 8486322024707295297670) (lf 118761685827734) (lf 3473719) (lf 8486322024707295297670)))) (node (node (node (lf 1089541) (lf 102815948431523) (lf 6510288921) (lf 3162443)) (node (lf 14027071633) (lf 105015642742935) (lf 108203214782563847118798918) (lf 1695879)) (node (lf 119307280507029) (lf 55530505183301) (lf 13503584176538449985582) (lf 1597504)) (node (lf 24741763391523) (lf 1827023) (lf 3350935) (lf 24741763391523))) (node (node (lf 188423) (lf 4228243499) (lf 53332555817045) (lf 3539287)) (node (lf 46731190542357) (lf 35738222026805) (lf 7047274537) (lf 10469408796)) (node (lf 981886983952629915) (lf 8412670172896167502018) (lf 974931) (lf 16913031292)) (node (lf 88253503491431971867082756) (lf 5704933395) (lf 3178773) (lf 88253503491431971867082756))) (node (node (lf 79791760605864921497911300) (lf 11215908654132681342992) (lf 140202833862815) (lf 3285391)) (node (lf 954848892909928580) (lf 68723570745373) (lf 1049465172316979368) (lf 139649252048936)) (node (lf 10805829783) (lf 99135164195684672269221896) (lf 2072811) (lf 138552693194836)) (node (lf 56628540153895) (lf 14295793812) (lf 3522857) (lf 56628540153895))) (node (node (lf 1433759) (lf 3959840803) (lf 1876069) (lf 3187075)) (node (lf 100615985488019) (lf 105015911309471) (lf 13429720636300764741676) (lf 16912449588)) (node (lf 87046201075363972919820304) (lf 1925325) (lf 17114587327) (lf 87046201075363972919820304)) (node (lf 10920940888539839889416) (lf 48934106603593) (lf 3391803) (lf 10920940888539839889416)))) (node (node (node (lf 2483200005) (lf 90673421238059478307602444) (lf 119311441764505) (lf 3342667)) (node (lf 1812111379) (lf 101167352037526) (lf 131407277777095) (lf 16912449543)) (node (lf 119309428072601) (lf 55531042021381) (lf 16040911023) (lf 14227767360)) (node (lf 55528357404707) (lf 53331750363153) (lf 3514795) (lf 55528357404707))) (node (node (lf 1237127) (lf 11879702699) (lf 53332555767837) (lf 3514795)) (node (lf 46731190509573) (lf 33539064504365) (lf 57731139051561) (lf 138548935098396)) (node (lf 103914386137229) (lf 1630279) (lf 679987) (lf 125357748158536)) (node (lf 125905692565667) (lf 1744981) (lf 3375385) (lf 125905692565667))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 1843297) (lf 3359091)) (node (lf 47830836387863) (lf 139100905906333) (lf 7449960491) (lf 117659287601196)) (node (lf 12819095707) (lf 114912455614661) (lf 2089179) (lf 126458199326806)) (node (lf 88859811120685952352403462) (lf 103367511432038939215151174) (lf 3375413) (lf 88859811120685952352403462))) (node (node (lf 3288473609) (lf 1387141674136125460) (lf 13134568226422340206628) (lf 3441021)) (node (lf 1253401) (lf 140200551833759) (lf 15906726061) (lf 117659958689846)) (node (lf 88521223381137) (lf 7315497029) (lf 1040449) (lf 88521223381137)) (node (lf 101716705222823) (lf 6510288983) (lf 3440961) (lf 101716705222823))))))
set_option maxRecDepth 524288 in
private def p2475748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65418a8015105603e42f3829f0b3e0a8c31686b510af02f41e5467f881a15542ad87130bd619fc3cbc76d06321e5c0d888518dca1fde16f85708f2f1f8c415467f8aaa216c3b187390e9e20342ad8713090e12140ca8315070220ac2f3859f0c5a0f2c05e86b50a56147c42b45eb8ab61554389826b0e721d3c40684e70a1e144442c876d0dca0c640d8879708f909262aa86f90ab61c4c13587390e9e203436082c1018209fc2f085e70b32167c335862d10ba1dc41248745081a17ac2a9853707960c5418c876d0a1e213a2f5c5550e721d3c406855b095a12ec260876d0dae143c428848703860b82124c55b0aaa1c4c16080c104d6216c3b1827f0bbe168c2f582490d6a10943fb867f01b203d4383829105d61caa124c55b0aaa1c4c16080c104d6216c3b1827f0bce167c31685e10b3217042648411068e155439c874f101a12a425182490a120e94299886906c60d9c21080450ed205c408848698e9e1a8c18a87cb0ed21084407884708c121762aa86f90ab61c4c36082c1018209ac13f85e10b3219ac39c874f101a1514436874510ba1ad42088553095a12bc3b6850910cd21762aa86f910b61d8c2ad87130d820b04060826b04fe17842cc866b10da1d142f3859f0c5a1ce43a7880d10d21b5c212805f10ba1da43e58315074a13541b6486d8a8a1034435c4b50aa521763a786a3074621740be850909aa20da434c5450aaa1be4360855b0e260b04060826b04fe17942ce86450bc2166433585df0b46197c39c874f101a1a8c25b8553081210343b48745074621743d78509104a0b8412d8533099e1db40d5846d0f8e0f042a0486786521212106c06b028e08b4096820d0559216e1fc854707b2156c2aa871304d61ce43a7880d10b2216c06080bd0d821ad439588610ae20b7c37288670e9e1a8c39c88630bc216643358553095a16143b4885d074e1d141a48533098212ec25a86d70eda1dc424381fd0951218e3d6827d10c61b5a433c18110cb16143b44863832a06c43b684d1090d21862aa880b8e721d3c405485b8aaa1ce43a7880d0a1215542ad87130e721d3c406885904d6216a42fc4d50a652176216880e90b70ecc1fc854704fe177c2f085e70b4616642cf865f0cd618b42a085530e1611e42568315090a1db242cc2b5057e1b942888570905f155439c874f105e203233fc5450a921dc438380f50fed08be0d281fa843301ac1174191848a064410c45e3895a12f4243876c8b8b18fc2e2459b8bc6166c33f856c90af1d3c35185850ed21ebc211846a90ab0afc13587ac8f5f05f43d7485381ea0a7a428c50f0ae1213e2618484909b15340eb828e909700dc01c8292909312cc0eb81f48c631df413e41cf817a0a120e4c6830c61001e0e48007039d17ee169827c8b6316c432b85fa908f056c2dbc09500f1031600080c50b0e19dc2db4845838e06fc00a484386620f3a420c32b098a122241fc3cf0aae15641988378907b03cc1f6483b8a32128a41cc44f07d120de0c28533106b097403c4833862a1c2a416c82d0d8215fc35d4831875a1182417c327079d20b635d85830aaa1afa30bc095048601e22c4c5890c2e0dc2415c26b056e09f2414c46d08fd209e33c858a904b15c4405c4fd0a12202a26cc4d909ba11f2040c35901020d52411c0bd081e09fc29f83ca904312043cbc79704f9207e290825d0a6118a633f866f0c511b3e2c286ce903b0cac24247f583861fd240dc34707e5186630c83709033140c39242f185e21caa40bc0cf07a520562ad85610ee5204e2bf86c090230be414e480f874611aa406c557101715641bc4809875a10b423546db858e0adc36d480783ca01e2402c7b30795200e16382cb0dc5200613081c304151ffe28184868ffb098428585328ff70bfc14e47d38a1609843e947f98b3a19c23fbc34707dd1fd6283848c8d03197434047f38e4e1f1c39247f1865612223f7c1e1053d1fb62be872a8fd71edc14047e984d20a023f3c01506220c4c1b447e585021f8e3cb84808fc31524134828e8fbf191432e862a8fbb09043edc15900f11f662ce85e48bb719742ed477f8efe190a3ebc67d0c851f3e20487cf0f951f561d983ca8fa70eb429947d1870a14ca3e7c7c90aa51f3613086dc8f9710fc20483cc8f931e3c33547c788da12bc24047c5875a11aa385c3b307f20f2a345c70b0d1600523e1c5eb0d0616fa3e0c07106e216b433c86188be716842f9466d8cde19b23dfc4c709491ef632586688f77075c24c47b9880a1cf23dbc5a10bd11ed62f0867d0b811ece3d085e68f6303241e947af830a01e23a0c4b70e8116ae32f854080af01c402b85ab0cee16922dac54d093214f4149459780e2165c2da47ad834609f23d5c1b104f907be0c881ee8f5317a42a985a10ce91e9e28384868f4b06ac13e47a3876615023d0c59f0c591e7e135827e8cf719f433d479d8762119a3cdc7990cd1192e341864a8f331a0c2f5458f800201c42c586790b591636000858f0b191e5e2f287958cba19123c9c26904fd18062d086008f230364148478f8cfa189a3c6c00106e21634333861a8f1716643c4c66b0aa51e1e2cd85e28f0b0ec413285308b2b00042cb85948f071d0c3c0c5830e311dfe33e866a8efb19ac3bdc67d0bc11de60c1817b00f1082626581e904111dde0eb84990a7a0a3a3bac32b079d) (ReplayFast.packedGroup 6 0xc4419b433b86220cea22ec39708b90d36189834c86930c4c1a443998732148a1a5c3130695221e2368498910b114c2324883868e128a440c3b301c20f82413c001104e16e243fc26f04da06a42c6458b8b16000243ec1d703ed1a0e3388795090517d634185f48fbb02543ee487b8a7a11fa43cc0f9053921de260855290eb114c1d6842108c116ae34185aa90e7098c12d807881d703ac0534871862a0f1a313c5530bd319d433586030cfa17a431385e18bc209fa434c5210a5d219e07a83ea90c712ec2a943f1868e0fc22d8c2f30b6201c2383c5430e0d21860d586e090bb09a442648598a8e152437f48458a1a14ba19ec311067920fe264851d0a6120de1348549097a06ac318479185d21e42403c2810bab17540fa43c58a760f1424047418af61caa369c29d053603c440346178a86185a368c1b103461b42365c6cb098212d436946cb8e821b2a417c2fd05fe01e2415c0f5025120360e486689017160439147db87660f8a3ecc4cf090919de38485610e55190e206864288930ee422483de80cb01940bf81488b0f19dc2c380008b53199c2d4479f8a3a128a3cbc27f0f660f223c5c2cb0e55187e30f837089c7138c298476d82221ed413f475984d60adc13f474f84d20a4a389c2c104fd1b5e1cf835a8d030a7c14e82470fb50e8e29e856d074611fa337c2690bf5163e06e80db0b1d19160d587e88c5b0b0c3cf462986321e5a2fbc2810bc314fc1e445d58fb217522e3c56d0c520f222e1c1d103f11706070854f052116761a0849a8b33125c28a852e87471a043224171882a05c2106c66f0b8504262aa874f0e7209243ac880d0ab61c4c316876902121db42878331107e1214245857107ea106c2568195056a1d8c37c854704d618c2084c5550c5a1da41d186b50e9e1ce41248759101a156c38986f910b2218408483d307ea109c20d87450ec617dc2a3878b041904262aa86a304921d6405485c7105e1d3c39c83a310c215c4406862d0ed2217409e83cf066603540518559070211840ad845d07de0d2c18a87450df2156c389885904d61ad408484190bee09fc2f085e50b3216742e0866b0c8a04442a980510a6a1b5c24081b10dca132c3fe45c78aaa1be42ad87130e721d3c406885904d618b43b482490eb20fd4213841b0e8a1d8c2fb854710dd16862d085c68b5b16b403847718f6a0442316c5550c590e8e2aa83a30e5515be2368496874715542b783a30ed915be2aa874f0e7209243ac880d0d46156c28783310ae20f5c24580cf0192211417043a38aaa1be440586d70e9e1ce41248759101a156c38986a30ab206ac41585e50b3a19141d185850ade1da41d3842910c611841e783d3027a044c3d7817d062a0b8412d845d0f8e14cc29783ef093e1dc2405c5551016219c2aa874f0e7209243ac880d0d4615642c28769074e10a4431846107a6044c0be883708ba132c1a583ee90cf15541248759085620ba432c1b10c6318c42a941098aaa1ce43a7880d04921d640b4810910ca1ad2316c5850e5504262aa86f90aaa09243ac87390e9e20340b4855b10ce1da442e84270e8a17dc395816f0d82106c3b1854707ea1c4c13588590aa619ac338862d0b3216743b885e10c220d0413f80a902120f5c18a83588bef155412487590e721d3c40684bb10d20cc43b6420d84d617842fb827f04fa02d40ca81b1041921be3d4827e90d3155439c874f101a12b425d876d0a121212433c1750e55219643188650e5504761e7811d07ad218e214885d88d60e041e7416182c204e2116c06b04591fe63fc85d490b716742ea48518f36154a3e4c5470766154c3e483c8901f0e1c24547f78986121a321c6430b3219ac2a985350a6e12043ef83ca8f4703e414f47078a921c1a30dc61b06e1190e31386430ba51e5e236847c8cbf11b41d9854b07961e8c31286830cbd17ae07a83ee8bc701140fd420d8dca08343604407818210fc20345d3890214ec1e54407880e0c641e645a381ea0a720b8c1710749167e20783a580a20442124c55504921caa1d1c7390e9e2092124c59f0aaa1ce43a78249101a0e941fa840908221da435a83a3030211aa1d2c5550e721d3c40685090b3e155439c874f04921be442d8763101a17ac2f085990ba619ac2d183a50fee1b5c37282510f2e12b42f18867000d1e5e2a981f50a8a07443b88347099212a21d2c3a5095a13342a986178a8a1dc21d2c74f0d4616143b483a50842203c295853302f6185a2d1c555032a1fdc37281a30b4517ae2ad85550e260adc135882b10a206543d685a383621b5c3b684d3090d167e2aa87390e9e092437c855b0e2609ac40687450b3e1dc443684b50cd219ac2d185990bea17842f5872b056e20ac13f81950152083443186e48cff03d4151829c8bd7155439c874f101a143c2f5846d0ed9167e2aa8745081a092437c885b0ec6167c39585550e721d3c40686a30c5a154c2c284ad09821da436b8509074e14ac299851f04ca1de403c845508cd18b62ad85550e260adc39c874f04d62034334866b0b4616642fa85e1105609fc0ca80a910c2083437287ad03621b5c3b684c7090d083616f820c8b3f15543a2855b0e2614d429b85490e0e1cac2cf84ad0bd6130c3cb459f881a155442d87630e721d3c406855b0e261a8c33f84bb09821db436b850f090e12140f481bd038a)) (q (ReplayFast.packedGroup 6 0x1c4a314c4b10c511a76282869c91971324465484f8a06213a370c50b0dc1238e2b188e2869b010c1a6434b80860d2a478c5c10be616ca455c46d07660d041fb8319093622ac1e548ef83ae23ba18ec31d036a1202477c4b90c6d140616f85010ae122860e4864b11420f8a476c4c709510d26021834885eb079417a829a81f303e41f948eb85b204cc0a3459d896211b42ce439f873e0d7218bc317063a1e320b1c29f02c60a6a311c6230c8d23a601f8041053d082e0e0820a908f211c1f148e7833a163234ac1c50415105602f820a80af140c02b848a82eb05d420a45198a3212aa012c125004a04a225fc40f097e1a52472c005001e072a103c2030122081a2dbc2d505921ca20aac1550b6d105602884150221238e2ad85650f91203e1c4880e91c309a42a4863091bf030428b47c5884e1f12458c8b1052523461e5853b08f911fe29c853d08fe154a432c8d10e1119562a4826905a22192237c46f0ca9237607a841f07dd1fe60fa86438ff2154a302c3190c850c862c38605064111fe3bf847e91b70d1c44748d987a6235e1e780a9062a1f8c14248d5846a08c424c48d384fa14f424048d18b06233438848cf83421632466c57f0211232e28c88829193146425248c78afa0422462c4c30f3d230e42383de9183069c45dc8bb077922fe334886c917b1ef424e48bb8fae1e2245cc67b0ad922de134827c916b098429648b386820f92458c1f30219225e18a83ce8913065424446378a9a038420183410c6e0f8c29f853b0526225c24d46378a9a18dc31985f30c3a0a4c29e849a915f14fc1f140bb815a02ec2c5428b8b42175c145810e915b033c1e848ab8c3a18aa3b8c771050921ee43d827c8d2b0c6434a487f850a21fc13f48a9804a00b410348a7813a039a452c1a303f500c6018848491470ecc1ef48a18a76125a44fc2e9060d22763258496913714cc2958243073119e60d58678806300c403047a584d21e92403c26903ae201a44cc5ed0525198e05e86628fbf11f43ef83c68d2b02f434a443d82b611720b8c6750b4205c21f0c3e1087a042a446c50300ae12123ffc4d10ffd0af615e888c8f671ecc13f48358b1618241a1482384ca20d2402c77b0f1e208a34ac1ab0d2a14f429d880505011a560d58694912f18742f7489587a600bc19d4893874e11aa389c0b50e2521161dc83bb0f1909ce13982750b150eae070840510a20a52131c26307562112448c429111f114c1f4488d85961ba2445c47d0a760f1a444c0b702de167a3eac3fb0fa9137626e85aa909b21343934881876e0f2a13bc27708e216ba191c607064509e613c83b70b5d218611d823503e9052e0a5810c909b0eb441f484b88de11f2423c53b0935195630d84710b190a2e14581f88bbb0af416186ea89ef09c442642578bba095a1b8c4f706e21952414c083022120961da83c690030c3418483c68fb3212c343422f809a04420e9c1d30b1a011c11741d3832e074c0fa479d88a61e7441785788f931d2c0098009002200523dcc5570ab2087a2ecc5030bb11d1e12981fa8e73142410f45d98e8e142400980090bb11cde1d684668dc3140c370473384d60842398c1f5003607e2396c05103ed1c5e23a849a8ddb0f241be83ca8da702f43ac46a387960c7c2c5469d86521f6234dc329098a121234bc1f503a2129234ac4810c92191c3db87a1050214fc42b469181b20a8210fc71d043d1a160d188608cfb18742f2467988da12cc23f443f86b212043eb860e887b07242df440b881602dc21f83c8886f10dc21e861e8ccf142c2b84173809605cc0884619808e07da2ecc0110c31087e0098011001218fa108c0bd04fd000600085d90421018e031821e8be317c431183e282bb074c0cb81f681fb1224243838500c102960ae80a501f9046e102811b040519962b180128cc709a432b827f0bdb1dec2f646618cc21ee4355466188021064356465d84da09bc2c6465784d20a42327c22b044a13fc28380130012072a226c54f0899005635080148c7f1a3c32b463d8d0a193a31ac69b0c7d186634e863c872b1a8c31a438f8d2a18621bcc69706f10c4e021831283df01040f7434d872a0d321a4c39506910d2e1ca834a868b0e3c1a24343871e0d0a1a2c30b06890d0e185834286f31a441bc401380260de2004c00906f100460088378802b1cdc00a46578e2e0052327c6ed002918fe39880148c7b1ccc00a46358e72005230cc72d00290c4e189801486e70dcc00a4311862200521b8c63d06e101c631e8070800318f400045918cae16422ddc6670b75182e333860a872f19e41cb46038cf218622c5c6790b15175e30185d68b5f19f42d746238c7e18d2309c63f0c25187632e864e8c23197430845418cc615022d9c6650a8116be3308540872f188c1cb43718c3a0dc2038c5b300e1164e2d780708003164c00045918b2200022c7c2a30da5148e01b858e8a2f0fe43e440578622209201ac03500ad11361fd8880877b12bc41443a189a220020efc03903bd076e01c81da81cf00dc07341dd807207721cbc30d07790e461c9851686470c24191438d87221132192c30906490c86184832080ab00d402a4053806a014a1a2c03b06890d0e01d834286730e341d040e9806e03a2122c397108d01861888338807b00f403040fd807e03f20f7c24503dd116e1cb845a866f) (ReplayFast.packedGroup 6 0x79410042998afe1c8a0edc58b0b9a076a0bcc059019a05fc090817900f105fe02d817f024101060208615053116f63bd878f0bc1039e2de80e68d4f140c26784868d131c641a484bb11da1c9231ac0cd0c791446288872b0c2f15f439145118b0a15fc3b442cd90061bdc16686d88a0307443fc42b98db61ba415c86d8857b0af42ee86f6894b031c0668014848f0b241424043808615142a482470c6a185c3588703094a25243b244a5848e15143ce42478a92010c49185010a22129442c86a70d8e1a2421184530a3a132c41887850af2091c41e8078894b248c25285110a02248c2a380430d4a252436645118a921444380892111f51abe1ac808100a5144602186af0a02151c3ad80f512861b3a280c9230086144428089330846254a280c5111246151c2a280430e421ab44928429085a1d4439e85010d7a1d543ae46bd89822082280c54705960b2416382b70a021d82288c9230a92151c4aa89330d7a1c8428886fc8d7b15244aa892112661af449c46df8aba157c00946bd9246246c288c45301ea0fb2280c5470d7a1b7c3878501121a157c288855092ab248c021895392a61aa2357c6af0d51254e2aa89518b061aca357c5850d5d253e395891f8212247a4a6c3af107d22d626588b483cf079c03c4817883e205a4a5c29d0aee0fb2104c8230411252607a842308a60fb24a3c55f0669163e474882f0b1d25161748515088e15e2410c1ab063214d429c882092870a8c0f4829e804b016401281270fba00b41004941879e155c2ac8334927f031c31f4043808615143938921127b160c3b7404380861c1e38385490dfa155449cc5830e09010e49184a5008524a605483d29237151c2c1876091b7132c3b6c51d094d1d7e3b6878a8bbb1d7c2ee82cb0e111d7e3af87288d231a44420c2c9056e1ae2418c4cb122d1e762c287268edb15542b089290e521774384475f856e1c42348c70905821aea31ac5450a8e1d7a252c4cb0a3a07a4252461583ca01e2234c42108d115460048011002618d225fc1ed0d210cd619a833106f30de41d4c01100260c42048c77f0901010e02186c90b06010c49185550da9010e2a885490a8e151449989230a72024439387210dfa0ea438f80bd0aaa1ca430a871900a212fc39288c50a3a010c2b0879d0e1205a42ee876c8c2b151c39084530a8a1c9c1a3842107d10ea62a3872108a6152437e85450e4e106c48e851d0af215742af882f043e0ea423040918b060242244c3ad1275024604883bf124618542448555123512262a2854302121dbc3a184c3098201442af848911e624f230ac9230c2a24cc210892308a620c230ac547052f15543b040918b0615242a385451266248c07f8091052e15543ab87610e861dac20d84c10c290a5e2a385450aaa1d5c3b78761084e236a048c0910eaa114c2aa87570e0a1dbc20d84c30a3a0fb42bc829709491d561a488c50ebd02464208421012224e43aa48418ea2109c048c32b075a133c1b683630122183c1a640a381460352048c841107e009c04847378e6e1f742bc493d8a3a130c462852b067e0e6c1ad493b8a3a132429549398ea20d1c46249378b0a160c3b34935865a0f42499c921125e1d9c498c5830e4524be2c2892d8b021ca2495c013071d24a616582b7124f2054388473989fa1ce2367c6cf0d9118560d58614924b151c3adc7210b0a1d6a491c5430e56247c490c5430211247e2c18772923b00fc02183ee92371b543a1876b097e1d5a020c03f00820a6248cc14f021d245e28e84a48f4f15743e446c380a21db2342c6d10d0a1b0a14ac1c30f4d051614a81448a5b0a542964155852a055202bc29500ad223614a888c90470a54411479d852a1e72004c2950011004614a801080270a5400947dd852a1f72417c295105d163e14a858e90e70a544394681852a1a023d7c2950f5d01e614a80788ef30a543bc491590061ca416986dc90af16dc35f82cb0d751e2e3c587728fcb0f3c01783d28c2b14d429c83cf07a602a418a87e48c1f10743ba4489817a14dc29c86150c1e1edc3c784888dc31b8428386e28913215c14083150911244e208855292230384331490f86820f7a3a5c0ed053d1c760d18284852b1c7414a88cd0e95243616e85708b5301542d485929217075c1464909834619ba47cc2850d070ad42b846658ce6154a327c40d06321a0c2a942b3835607da04ec09d05250ac647c85e481b709d406d8292852b160c38e422b829e042a0a2c21705b200341158145056508ae14a82d9042e193c286822a828b00343ee82d90c9e0ac40a242958aca1992146c2950a720a323dac7b502150246048803c914f14f429a828e904f030c0598827114d241e2c186ea85670acc0988872920b160c36449038b061caa480c77d050923fe2bf872891fb1dfc3e346d784d21702327c56500d61992296c22b0a1a193a027c04f0dad077e2c585cd03bd0e0e29883830a5923ee2c0870491f31e541de48f78976234618c840d11a11fae3f586748cb301c432c45f78f1e17da47ac4fb090d23ce28284fb0f911f0e3e182908bc712cc23681ab10b61e5433c848109ce0c54299836d049a178a450c4b308da15340eb86450cfa126a18bc50d09fe1f22184c309062d1dde2a687768757153c1d548458a962282190c30906410c3618688448d0323a4340471384d6))) (q (q (ReplayFast.packedGroup 6 0x1cde3ba842710151afe37586fb008600b438c84c10d7e19d42a984190802104c35487210e46223406487290c7e15ec0c6872b1122245c1a546bf8dd61bec05481950f6e0a1444686be8df71bac02180a9032a12b426784c30e320d2c37d86750f6e0a1414086bf04d6156c38446fb8aa6106420084130d521c8439188910dcb19b43aa872a8d831bac01681bb0c7e032c42b855b0d211afe375802d10ae245406581bf0c7d19b62b885590e71199620085528cc712ec32cc4190c61180626888028b8b1c641a485c48bfb21d439045c5896a12ec39388c50e4913de17584f68b7f0f5c2ae89468aef061428844bf8a8e0d0425a849a83f706ac0fd414d829a24621f8c4010a8a08342ce4393872619641c842bd84e20bac2e041e78836114c1f6891d057a0fc443a846102ae0d2c1d881e71061124e282853287e3106c44243e1866a24421efc1e911b50c1e0de8202860b06c445b42bd8836223a124c7b50f2502ee2bf824901761be416386e505921b04333878a84f306d446742498afe092405d8561057909de2a9879b0b8100f602184bd0f5200f2131c043082212ec18c8553100a19aa05dc0bb125508363de855281bf0ebc42f40bb817615fc1248936817715fc12483df0b06104424980b702de0c14350855f0aba24843e483f10ec20ecc2a380bb0ede147406f82630dc609dc2bb86630daa094418385ff041a22243a18737129909de28e85470766160c20880b702de0c142bc844707c203643e186d504a20c1c2fe85ff039219b44518553067e12b43cf40df905e15e4223845707c212fc03c40bb8b061d841d387350e921a7c1df80ff01761dac34e8743085e21b433481c9127e118205dc5470766104405b816f060a11b425785530cd219d4335864b0c0216843c7827704f20c1c4618111017601fc46a80df0b590fc62c1855f0aba1f24350841102de0c1422985bf0a3a198c2bc86d5105e098c3718251060e17fc10688c3111203641f887428b7f160c3b78453082221d43a1834b10da19d42d088c301b20fca249c6650afe0f7c124858310b2104418287610e0a038446185bf0b8a1e642348673051a0cfc2a981d1095a124c3b6876e8ccb15fc12483df0ac224e4229855d08220c142a485830d421c44138875b01b2157c1f983ed0f9210843a1834b0cc61b5444484c10b8a1992331c3a70a3a132c1c185790fba119a244c26904d61bea1efc55507bd11a62a788ae87bf160c35f89370dee198c20880bd00861f8410885df0bce1dec0e487a10cd6154c1ef86d5098212dc25e87430ede1dac2af850309110f7e2088553095a1a843df8743075a207c3bc84690ec20ecc3ea831508ce111c22b83df00f20cfc1b3c05d06cd1efe43684bb0ede1dac28e87be8fc309ac49046638dee010c18287050cc622ac47680d90bbe1dec3b087990cd6114c3f081d10822154c25689490daa2174260876f10361d0a4a4c6a110621dbc4368743075a11a440f877888d30eb42298468927f111c41e46a382a20e3205dc0bb0d451dfe25d85530efe2342182c305125715fc2c182490ee51b4e23f8630860b15fc124892b017a010c2c182e901fe10442af855d12421f2417586d30e0a179c3bd8305126e171433583a70216154c06c84ad053a0a8415281e903fe1dbc29984af0a0a1daa49ac2a5053924ce17587049257248c2bf8248924b0ed41e449238b061bda490c5550ac21c42115c14d04551ed607087b4923715ac1e648eb828e01ac471412f91d601ac09740318062121a44ec0c3035e0a1232ec58d0cba06742fd42cd84360b32167c2cf05921bda412c4391049091e06082468fe3135429840918a7a02421bcc89d0cd1024e3f283cf064e0de201ec1ab0509009e195836906c6024c01e80270fe124462828484921b159419a48af81c21e640e488ae91fb23f41e948af915e170247ec3cf0fca032c18848fb89a61fc22c8c0d11269039e2c880e68bdb1e942f6885c91e71c3c0a048f1896a12bc39f48e9807600e424d48c189de11f23e1c1e905410fc621083f08eb71f0c461464f8976193a237c54508dd15362a6875a8ed3153c478420191d20802259c54b0ed111be25988c0861f0c3c237402580060092318c0430c611ece13787b282f3000c0bc475b89661d6a2c7c2a30b1d23b62a789109043152c41046638086198a41ec54b107916762a5859c852b130c14a46578086195a370c4770dc10c5e28583168a07140c479470f870e1c3a059c0b301f709bc13f403f807e03ec03c48c382de02dc08548ab84d2084244ac011001224aa443c05103f104be2b1801081ef03dc09780a68c6b031c31a488186160c3c24b483d87660fdc4874821896222aa401c5070a6508060b1882304010d5e1ab835d096a0d122fbc77b0bed1efe0f487be8e7b15942b1873c8f6702cc3d987848f3b22541e7456f895e15ba0c5c18b03b91e1605988808d7b032435e476987fa12e41a088c28ecb0ecc1db80e88ccf0b7c33343eb81e60faa3adc1d7110d1d562bd87288e7b0cd41eb470f80560cea381c0cd127d1c06436831911f91b6e18c87c686c30d841a546d983620a12367c3590c2219c2363c6b10e491af6068863e853315f414c46b18656133c1b14615858e1c72047c0f5024e0494047868086430dfc19042bb85760adc35b45e1800601640bc82590382) (ReplayFast.packedGroup 6 0xd22195c32b00be23ec0de81c50e3a03241ea4741818211143cb43c3878615b2005c2d309e2002a0c7c931031d1ce61a3804e894f132c25347378da6120c1fa8896858309ac160827c8d8702d4361418f831e1d9a11fc6750f6e23e20aac23f02a91b6616886d88c5303c403c46238f0a030c18745a98682152c3ed86230c510cb60e4864b108d01fe0eb826900860a4c42e814f10920acc119807f0b51000e001832c8e4f000c47e4209800608220aac00302a91c8e00188228623000c188471d80061f9a1b9c00306e51c5e00187dc8e07000c43942458006091203cc00300f11b96200886a8daf0d0c38b465985a21c72183c2bf060d173e15f826b0346130432c441d883a0fa21d7c583002a173c31f436789aa0ebc1b346cb899607a425145c785aa1e4a2cdc44501820b541ef848f8b360a0a1efc53f0b8d07ce24781f287730f7c1dc46c190760ee235fc7c307711a8644183b88d131a241dc4361891e0d8234dc8b507710a5614a83b8841308241dc469792760ee234ac9430771146628c83b88d1f123c44d466d91960ee2317c8c90771185e3fb83b88bfb23141dc45fb8d360ee228fc6970771147624786ca89af20fc1dc41ed83da0ee20f1c1e307710d1e1a383b8899b147c1dc44a189420ee20f4c1e90771127e24f83b88997132c1dc44c7898e0ee2264c4cd0771131624784d6898713141dc44ab89920ee20f7c48f03dd12a625583b8894f129c1dc44a389520ee2225c4a307710e6628e83b8869b123c1a6434b891e0e62158c48f0695003626183b88007000c225400b84d21eac0d882b080071a3c00680030016173e2bf8555072916f60d184b711c1144621c892489671fe403f81f688b3014443e444b8d1e160c3504449881a21da131c411017a010c2f68263063219ac3c7891b0efd0eee16a84450b790ee6393893d119a1c9a1cec2790c350cf6212882a858709ac161827c861b12ec23f8662860f09ac0d886628503016434a422b83c20c1a111c26b0559062e267881c81f713ec282800881c7151425a834104450126260854703ae0d0425984bf08921274225853d08ea11cc4538293047a038c02440ab815603ea0a1c5dd122a051438182d9028a05240a18069026618fa0b0c3e910721164288407d886a058201ac02b070e0cf200dc0e1017a09a402186250c5e1e640e487b70b421b5c14987db05020434085822b047222c400d807d006a01c41a085cf031503be021826b0b55013e07783ee8093013c3e085ad073a162c024835a86130eec1dc830d06122302074c293051e053c07443a9880a154a196c32d064e0ea22eac0430a8e1bca2e2c2c70db107ce39086c90d521c9c392840508dd062e0f9818a87cf0ad413e828504d602d438482dd0d750b9e22388b285cb0f9c1a442e3897a154a14cc4b9110d088e07081c908d221144a283e484431f8c141418d834606320f3c563121907360d1826903ae17542fd41cb84d606c415f827c831f0a64084418d80a21dc206ac7b90a1e0f5c2458007832a00b40e6818d03ce1c9400381cb11ca088411180d50e561b242aa818e81ab1b2437580a9056a0a143bd866b008612f42a983f50d1e185c06a857b0e52155c2ac88d9043e11b444983a70e4e1ebc28f852e83cf02a40e682b50dd606540c686c9050a1dec335804303ce0b8c25b84c10e4e1c64195884f0ea90b8e2a9857b07ea250439441e78e56073401681e7019618fc0df85550ac20b8a0f3c72b039a079c2aa872a83cf158417240d581aa0b7c3aa41bb882e154a0c6c6eb03ce06f439281bb031a073415a8043015206542e282850ef619ac17380cf0d5215f420b872b0d82154a2e2c1e7037a06ec0e6802d032a1c8c00785fd019e0b9e2e282e68bfb1bac39282b5008602a435480d5027a0a143bd866b0bda1f1438c45ed8832218a125c55309761c620f3c1cd005a18fc06581e7049617162ad82e08497079c37580a9039a0ad40ca82850ef619ac2f2879501921aa402181c304460b6c392870904d6198c38c824b0e4615f420b872b0aa612bc393851d1169092e21383cf062a1fcc26687d283cf1bac05481cd056a0654142877b0cd6032c06486a900861ca4173858103860884391872503ce1d020e6c66d0d7e0734472802d0396001c36487250212063e3758729031e215c0a285dc831f1cac3758043005a02a40ca82850ef619ac2e280d5097a154c1fa85810e4617f439084010e320eb40c7818d0dd61a3c40481130f5e061408c852104b61a04125883f0dfa0ba42f687268bfb114c36f83ed0226224a2e2c0a9050a1dec335872b019e0514354870904d6010c25e86630b02154c38c8723080a17f20e6c6eb0d7e1c9401680a9032a19b439585c50dba07340c68109122a0a142f287950e6d1b0625684af122e1c9a2e2c66d0e561b9435486eb0d7e1c9402180a9032a098436082850ef619ac0f387230b021bea0f3c1e70e4210142a984af109a1712372c6eb0d7e1c9401680a9032a0324067863f0d7606340dd86dd05a20a142f287950e6e1b92336c66d0ea91cde2b9873710621c9a39bc3bd09e21bee08487288d7f1bac01680a9032a1bec35f81c3037a1b7431f80c901961aa435d82d1050a1dec33580430e721c8c33687290e82079c39084050aa61cdc2e247398b02223439446bf8df6223436486bf0e52)) (q (ReplayFast.packedGroup 6 0xa8c07a87ef006618fc3d18879011e07940f484250562008a019c0f5054601640938423006601d403b804105fa1fb2019c2a301ea05e435d80f505460164093841f0e3e1bac06084250242064442985a30d0207a438b8577011208ac408803309a20a02019c70904d61c7c38c872508da0c641108195036200cc36e8067066d008e151808f084603d401180a701f2057c21a837b102204da0c8c19101ea0a8c37582a70e1219fc40882f505ee1cac03c805b0aee1eba153c191054603d43f782a7057e1a4436e838f0bc218fa0c8c2a301ea1fbc0c882a7056e0aec15c838f0bc218f20c8c2a301ea1fbc0c886e9057221041c785e10d15064615180f51022064416483958afe1be20c8c2a301ea19fc17b82f500f2016c40885770242204c15180f50fde15fc1ca417f8d6e18d40bf406786ee0e140338190852f1d1414b87208e8b1c842bf87628ae7016c03c42978b060a5a0edc23b03b50e3e151885303ca008a1c4c71907121c642b9858302121d0a1c4c57f0e89082e02c820a84570a8c25684b5095e1c6439f816304560e241c781c505021c8c07887b1024216140be47b1805e15fc24687450abe03ea1c4c4b5095e1cfc15184ad04560e8438c800501da15fc3a287fb0b1e1c8c3d880c70b0a06141c447b1824216140c2422b80b6163c3a2857f0e31058e15181e10456058c39147af825215f421147ab89a21bd23d4c05f085a04a23cfc75701a2005234ec41b0d391e360c2817d00f10b8610d82e08f171e6442e474d8346130431841e383c61d32217c46708ca0eb4217477988ba119a3b8c42908c91dbe213874f875a11aa36bc375074e119c0b3845c8d7310a43d8461f875a14aa30cc1b109e20c321c4c3b100b60264299838900dd01861d38060817306a405c87e88bd3038406e85930a46182c36b459d835a1862221c0430e9d10ee0d884bb0c610f1e1d68181085a11aa1e2c0b505aa010c22284110bd2244a040c34108da0c64334866b0ce6072432587d70c2620f43ed859d092e02040a8823b09b20e4a1dbc4d5075a0db21dac33d01ea15dc34040b1881a12ec18c847d11a2120c425853b08e2007c05883c70b2a10ec221861e833f132c0f4862e817f1e3c3eb83c7079a0ed41db80bf078a067c35c40f78f1e1f5c445402381da031c0bf80f700f10086011802105090e5606680c707291db63ad871e8ecf06c44704379896a1b941a083788eb715fc2c181090ead0d961d683648e8303c4090470d830601e228cc485070214aa280c5010a310c06266839906011a7622983e88d130e6434d4683884211822fdc7030a5d170e0d8866e89f30eb41b544c78762063a247c1d700a210ac14c815d034a093c129852288071354201445b85aa092220ec57f0e3d0dee21a845a843315ec48141fd868e10742558740828f0dec27c40d5919a08642ab85590212149434185fb0e3207f436484c101aa1c7c20685430ab61c240a385530cea1edc0ca848f0dd507f606a871f0432155c2ac81090a4a17ec38c840d0ab61c240a381950386131c36e86eb090a0afc13583810c6214cc446857d0e4607f4170868902f6170a341c8cd01aa1c7c084855b0e12155c2ac85250432051c0ca86eb091e1dec335886d0d3a1c62247c26b0d0609f21b8c48f06e1074e24781d28c47123c311407f891e01fa024c48f00910c2624783088037123c00d46b9891e1e32187c48f061d10de24784368b63123c2d84589891e1622301c48f0c05187e247861e8b2f123c2cb45ad891e16b2038c48f00e1186e247861a8b27123c2c94523891e148a2ecc0bd0fd6244a2e1c45508cd143e1d3846a845b09f4142815584d6055210cc5590aae11dc2ec41558e1a030435c414781aa04242a185590aae156c3ff88cd043e1b24375871f0e12143c407826b09160ca438c840d10ee19d43db88550dba1a0c13f80a901821aec16f8219045a051c0aa814881ab04242bf80d48a4b15fc10f4171816e05c448942898a7a0a2424d429f8a4a1d6a088c5d70b42012c086811101b2020c2e1829e892b07243cc854908220ecc07085ab07c612541494245848a11823adc4570af10d8e1a3842106c51d061d68427089e0d1c336800306c512e61d38460812f119404b846088070eb4299436986d60da41c0800881c7100c071439d8a960e7222cc2d50e8110ae25c845883b700e40ed43e186ea0f82195c42b06551ce62a5890e8dcb152c37243f189620fc22c8c4250e710c1616383048127109c049446389a21fd222fc42b0b21116e22f845a831f118c0c7446788ce063a232c465031d1186230818e88d711ac0c74185830a063a0bdc17b031d05f60be818e889f113c0c7441b8836063a211c423031d1086210818e885b10b40c743b18762063a1d6c3ad031d115622a818e88af115c0c7445188a2063a229c453031d0e9e1d3818e830306040c741838306063a214c429031d109e213818e8127155c2ac80928e9b0d1c251467d8f4a19f42a64749896e18c21cec39d101a1b92393c2d10f551c6e20c886a891f1c6c2c1857f0e9215543a6439d8802243a19ac1450e4d03562ac8557066a0352199c0d311c60ccc1eb4371873a0dc21d1c26b0c61097e1d1848e84b3097c12c8078882b135420a4191832208a21eac67b05ae11142b641d383a607e4025859287730a8c1dc820900be) (q (ReplayFast.packedGroup 6 0x22040438083082e127433a80db028e11d43bb86730c2619ac33d806f08ee01ca043c1d7096e15240708405071e21442da408386ae12dc2a48105010608642c185530e360fd41be408386ae0414037847703ae12dc2a486690cea19ac33987990c961edc33d861301b616d44408147093a1ddc01b847500e610641a186090b1602e415d4073896e075c2eb8037020608cc06e85a100e60d0c304860d0b16165c0238179105101ce11980dd006e175c2d081d7096e10ac2478073020201c418183a480e701440418087074a0d740bc85950b0e181c2e581b9017a09ec192837f00e501c60388256820b01bc06a806f0516041c1ab81050ec20d3c158869d0ee612dc2a485530cd21e64325877705de1ca2145c35705161d5c05d8728851703540374255896e1524321410588320414083c0d50e86183c3b04105882203543ab406f86ae075c25b85490516095403785d10cd2244c1ca8419080a0dcc2a686510be60e8439786f1020e110c08288a0874312dc2a4806f0cd20a2c1ab825512260e5420c840506e6177c1d0866101261d821d0c1e30152191415d43738ed61d4c049873e80df0d5c12a81d7096e15243cc864b0b6a153424e80d901c20cfc3ae8373017601bc3a94395896e15242a94255896e15240dd841703ae12dc2a486690cea1e6432585a10bae036c3bb85b51102051c2a6849d006e038406e8475020608cc0b98343072a095439241738c1218342c5859702f205ca1cac64b03ae1e642da854d0eee168408081750e490e3e32586690a920ea2145c35706f6160c14582bb02bd0df639087190337114c05341078b3a036c01d83430c1209cc2c582930336041c0fb428b88da1c92081c2990e6220d2080c5d7020604040bc828b0466148a1bdc37b0cfa160c392437b859615a41b986410cf21c921b9c64b06e31534392435786ae0d962aa86b50afe1aa21b1c36d08420d321adc5050a310d5e35985830d510cf62298578866f13f428485248643093412883138a660c3e28380d086131d7437986ff106e1b32183c5450add0afe1d682be85ef009437342f5876603842e083fb0be106fe0df80d085db004c004801106250b7635680bb0ea1070e0e180d0857f1e340c742bb882e104437884190dde024c15cc9230dd502b60568441061d0ade381852c821f0eb424183bd062a12ac1b140858e262192026c6730c2619d42d0804d06b6021408742a78aae15642928108853f11b4334864b11d215fc040429788360fa205fc4f309d61e3c25d8319100202fa148c17b0e19090e13c8719075a010c26785330a56090c14884b70d2e0862148c9130aa61aa41fa878d08d509e6021844880c30eb40304275800e0f5a020c0410e321c7c4638092841b175c28f404180821c7a044c0cf0112060421486b900fa23cc456404181a2083413a80410d52033c029404181a2083437582dd00821c2213ac6eb05ba1c2415a82750d520106183804084eb09ac40b872107fa035421d8724847306c4241420d8ab60354384872509761bac39280d1057e072c2f287950e4a03440d8857109ce1cda103c53b0611078e20d83d283bb109c3ba419185da0a420bfc5830afe205209cc005027105f6223839c81c71e6413480e10b82038c221823903b905e600c801f03ed027613a809c82cf09340fc415f8a9212dc10681478a9212dc3dd413789821cb2094c15700f1049e20c86c2822f010c1eb83cf01520fd443740f988360f3a010c27d11a621ec136826f00420c82078c3f103b60de2068c6dd119a1b742c186e2814f0eb423040a38992078a04cc0cb01a60dca047c4770d0a01fa044c1810ee101ce1be856c80df106c1f7406789d213bc1b840358fca028c1e9403389aa01ba014c7c7062a0d92012c5850112061402d8073004a00cc2bf86f900461bc41d986f507b20a8c1dc872307620d342a5846d013200d41b386ef07ee12c41a080670052048406c83e30b5218cc273861d0b3100a601182a30152045c01488210fde18f40e8874a80cf061423540338b0a019c019811301120ec4214846a8067023c2c28429054600cc3408128811f016c044c58f0729019e2c2805388520f4a012c067038a016400284770b0a0a8c3d5802500a603c40be8121005e0e5424682ff053d019e2bf806680df017c21684f880cf161415186f900ce078431e80ed0ff6163c02d818502fe04ec1d88723074202240378098811311dc3d587230925019e15186f908ee1d2c31e87ab054606f4103858e804b0a8c012405385461c8c012c163050218f2011c023004a0a5c07a82a30846214c0f281e900661a0403c87a902ce0ac4433403380b6061409440258cfe0a5a011c585052e03d434a8297004a108c2c0872900820a5c0128423004602a415180f50fde00cc31f80d10e3e1bac021805304561c6406686bb06321f3a012c297054603d43f780330c7e014c33f802503d20ac42f540538546016419e8023005a168c1518717082900ce14b80f5054600cc02f842512960ed2019c2970dd6008c064871f018e1aec15187a303d207940e8887901361c5434680f501fe07c438c82b10bd60fcc1fa842302ce01e4115807b0b021ca4019804181aa1c92019c0430632101c23686250c56192c308879509321f1c23e831d09b206c40d082790b2a162c329860d0b4e051c02983568047) (ReplayFast.packedGroup 6 0x21a0b0c94f0afe010c0b0877b0cd6092c4a7882d0afa0f1a0c0c04305c505864a7857d0301028e212805f09aa19b41a380a302c20da20c0c82d0afe04ac02180ff078e1c6425d81810aa507ae23686ca83030c6425d868d0e2a06c433586730f1e1f5c30987850db608e42e9848109ce030c29e84710ae2162c15a85a7024a1eb435786fd0d920cfc365412b8afe1d5208ec1811059046615383d3023a0e0408c40578bba015c42b40cf819e20b2092c4bb0ecd016e3c6812b024a016c31441ad83d606b40c9425f85aa1114060825e84ef12bc1cc427390ca06ac16040a38992017c05185910e3909b61d3821c84cf051c2b84199833209b43184261874e124a010c7b70fae008212dc0dd080509661e787e506760dd41d384b9087a11aa0c8c04503f50396072819084af13c42cd42558376051c299424f8d6602ec3ab423d8d5602ec39d4119823211aa119c0b508b5088e13580430bea16ac2708222844b004c11242298a9209da113c0430bda1aa2112c01100120eba097c565025d086e1c283ce81a30adc068420b84160342020c21b0081023e10d808e843b17ec068412f825e034210cc68901a1085e12c80d0842b1a6c06842138c020342107c46301a107e647580d083ef199c06841d3843624520e3c29501a105160a280d083830c5c06841bb8e060342032c06501a106e63fe80d0835b084c06841a584b603420cbc21b0a2501a603480d082f3085c068417585be0342036c21b00d905ce10d826682cf08a4068406b80d603420afc22701a1057627f80d0829b143406841478a160342083c2db01a104160e080d08207071c06840dd84c2034206dc2d901a1012e0258746808f15240eb84b7122619a43cc80db0cea175c2d0864b03920074208810301ba07dc2598861008e17a4485829304e6041206ec1d701b606940cb858b0c120374453828d093603841a140dd832e075c06d81a50b1608f4082829301ba148c12981d2820b08f42fc8609017614f4138849b068611342ba815305e5040e0eb80510856123c14c815d034a242c129824f0b1a05342c9410187660fe42a482f5092a1da433484910aa503a60218713018b1df4489409f84fa06740d7827f05520aac107821d013e15b4062865d0872110430d40b9842a0342041c4d3065501ce11280d080df1bf401186c880af0cd4068404984a60e4a01dc2eb05e1007600e803b00921be201dc03b0a9a19442f9801d0dd6160c05c403b803a1bd4375801d0b06020a00ec06f003a00ec21181d7096e152403980570afe160c48f8453017217bc30e849d067e0fa205cc4f7124101ce134806f01fe075c25b8549050e11b42a681ab02be194432685f30bae1f5c3ec82b30f8e0d4c039405780de007401d84230e4a0354394857b0e56114c1ec83e906fa0d3c158403b8076241c02b403b80ae0d3401d85830e4101c61d684cf0a6500ee0388549096e075c01d8781003a01bc21683ad0d620dea038c549096e075c01d806f01fe03a41fc869900e601c405c85d081d309540af846d00e102e63cc864b08860f7424e407180e21d4c1fc80e880e3152425b81d70076007403883f507f21cec1d684cf06d601140fb81f90346093418940718a9212dc0eb803b003a01bc05c80d10a0e03a439d842d075a133c1b580710a6503a62a484b702be14ec13481d70076007403784590b06027205cc2d30b79027635d8087878e1c6202bc34d003a01bc07f81d7096e152402b869f0ec21bdc01d8743085a0eb4039876b0d62133c3ab836b07f2011412a8729064207e2039c1d70a9a06ac32887b70be6175c039864480ff1e34287405783ae152408480570afe01fc39084b700761c6203fc721003a0eb4037842d04d20d340eb84b70a9201fc2f786710886154c1ed83f90a821c7c23686c680ff187406a837080af0424024c57f0dd500ee1a088bd0dc9007602483ff0b0215f400e87610aaa1d8a00ec01d009216042c2841308121c7c23b87190e5220640c5401d809216141ff8413096e152402b80d900fe00ec18583430c1200742f7861d06e100760eb84b70a920a4c2da844304e6194432686f50bae1f5c0d681f7003a1f1a03fc1d7093a19442f984430dd5015e024858508260fd403781d7096e152402b849d0ca217cc2eb872501fe12dc34686eb03ae22840d5807382f201fa02bc33f07dd01262c2857d072a19a43cc84b70c961ddc0eb825500e607d411985490966012402b85b5029e00dc33a87b70b620b1442a808680e7015c0d180b880e301140b3405780920ad403983950cd2192c3cc84b70eee075c2da814f006e09542a48071032a015c496407183ea12cc1198070809301cc1ca86690c96051c23984750a7614f40eb84b70f3216d401b8549110219cc309866b0f1e19d43db81c904aa01bc07f86eb0f261eb413e809d02f206542c585950b7203a402485810dc204043a1818b099e1d5c246843710e10406353871881731604043c0730107035437b4073872a19a4325854d0b0a1c92037c4b70a920d5c043808303760d5c0438083082e095403781d7096e152433486750ce61e6432585a10c26036c2da8881028e12743bb803701ba11d4081823302e60d0c028842b091e065403986e101720e7c18a848a817308cc06e80370b4204040ba807080e719a432581d7096e1e642da83570a92))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec3ad803d066215fc4a7855d0abe1b7c04985be80d7160c466806b007a010c416857f129e023c05c86750f6e1c4c49040b981761d6c2a9858503ba1d0c062871b038e1b52047c583119a01ac416857f129e05bc05a803d01761d6c032858503ba1d0c0c686d509a2157c0a487a680e711444a7406b807a02ec3ad8419082e077404a403d8b06161401a803d07ea1064202874300d602fa01ec1130b0a00d401e882d01761d6c2c1804300e61dec33585ed0302154c2bf87430daa12b44a783ad0ede207c148407380e6044c2c280350b06072c0bf871080ff15844a74073822616142c180bf1242160c05f8555007a20b405d875b00ca010c13580730e86198c2f681ab036a068433a86d50f6e02ac03f855f0382086203fc69f0e6a162c2e680430e8617b4334846d05621a743b080e301e101ce21383ad014e1dbc22b8451052206ec0e08868807b23340b0816f016a02ec3ad80650086160c2c2857f129e00d403985c50ef619ac2f68743084e01ac2028249007a154c04787050daa09dc03f872280e7161401a857f129e160c05a804300e600f436a80dd011e19d43db85610109023e2f685530e8612bc047403d80ca00f2039c3f50832101404a806b8b06066c3b04065858e0b2441681f7059220b416582c7056a17740a2812f094a01ac03281f9028a04cc098801500f201a405c807280cb0514252806480d7059409785dd059220b416582c7056a0514252856500ca07e43e4813100d6034403c41658ac61772097c2c7059220b42ee82cb049e05140b2812f066600520b2c0d3019600520aac3a70fa105261bb83e0827b227405988e704f900e601b803908861a1a094c2eb051d049e0f7816681b7036c416411f88a6253a08cc725022723340b04107829220b2077c57d01d300d43aa40c58982026601a8742812b1e0c20b8034804319d4010866a812702ec11280990ed90226127872880ff115c17f857880eb113c3414055818a073a020c4bb0cc900d62ac803480770eb429840358aaa253c19b8055077e024c2ad8035007601d403f8365008205a42b882b5105a0b8406e857f0dd61c643648489024d01fe01d80350aaa253c19b80550ab615c404980d501121e3417081a480eb00d401d80950e2e15544a7833700aa01d403f80e9054a047c08c40e98e2e1c8c0ab86be80ff0a6c14e81ed025100ee01a8555129e0cdc02a855b054e0e9c04980d500ea11ac233842908360b9422e83650dae059401d86cb126900ee4a7807f007612a203fc94f0a4e128c01dc1d10afe1c9438c87090e421bf425d803b075500d62aa894f066e01542b882b50ab60a9c1d3809301aa01d42a185330a5e12b426584a1093e133403f8365054a00d433085530cd219d43cc87b701d21b5c14d857f0e4a1bac36487a50df903a6266829101d220b414d80850dce0c2437582bd0dd103a60ac830080ff10a403f4063874e091428740558aaa253c20e8555129e155c29283a701aa0a5403a857f0dd6018c1fa8411081a143c23083650e32056c02a84ab04a9018e06a8555129e15fc37585570ae20ad429283a7052a01d407486c9099606e4299825703620154126872309760d9438c80bd07ce179c2f287a10bb6018c3ea8721068e108422a83e880c70c5423d8063071503a606a8555129e15fc3758571056a0a5425e8181035603bc11f863103ee041c0aa40a3881a1e3c3eb80a280eb035403a8377054d01d603a83ad0aaa253c29285090ae21a3c15a84ad09aa024c0748107083a03be4a782950afe0a62074c555129e0a54236876d0afe1c2437586c904d6095c0d581f70e9208b42ef85e50f2a03ba03ac555129e03a403a804183ee15fc0204075856215544a785570a4a14242b880e9083a00d42ad83a70d1e131417080dd0a5e0d2c03a807704b100d620d81e307de143c09e8113006909662aa82590852061c3bc40e98aaa253c2ab85250a120e9c34784c503e223c42bf82950e321bac2aa825703ee20b42b880c1081a0c6415a810704f61c24074826b06ca197c03742998dd6095e4a7854300aa06c412b42958afe1c92145c1a70e0109ee06087930efa21b212bc25706c903be07783c10901095e48980bd047d092e0d5831911a509062578545117508f611e871884430b743904217875a10b4163857f129e010c36a825103460f1c41682470f0e1dec2ff866b0aa60fe43b08453057e063c2908169113e0cf20eac247078e20b20c8c0bd07f60ecc1ef8796820b1bdc45286d480e7085c082807282c3160c3b540d181b602e406840bf8afe253a058c3410659028e05f80b0811f0eb426b40878a7611e41e5407b8362095a02ac1b1129e15fc04380c105a2058412583f508120fe41d6872100aa1b2403784d500be028c134836d095e11b418a822080ab15fc12583f90e4203040b08409075a0fd41a7868d0e2a06c402180ff03e212f436c85df0bca1edc3cc864b10b61e5408784e703221f1c23685e3063e0f0404786fd01ea09ec014833f060e126c28a81d103aa14bc2d982a1049a09bc12081fb0b1605cc2d3807b00a909ee1b085ea832312ac1a3853306d609340c8424b8182092c0c0877d0db1092e2bf80c102c2010c364805f0db2179c3bd87a10cd6154c257857d014610b41db88330e4105860d8871909761812043c94f0afe20b40b08409081a) (ReplayFast.packedGroup 6 0x69c02883190c9e120c29a854703161924323843f0882175c309834500960d743058621067104be010812f0212160c37b803d044f0d9435941cf877e02ec1b281ce825f042409786ea8427151c2a487210dfa047c0dcc1b903d904be39480210d52046425e81ab00aa1db40448719044e19d43db82c30ced02263b783ad084e05ec0c1846100f201cc0cd8213043a053410f407d8d521c643af812e80ab010c05e841100aa244c2ec866b08fe15ac2fb4021804207540448021023a046401a872904a20a243b680cf085209243b784650a1e1c3c19d8141000a01fc03e428984fa00d40d384bd0e860a2c206817f0512108c3b083490a8e1fe40e884a8851300d4232850f023e01cc3b083490f92151c2804265806a12f4032821701221d0a044c0210112075601a86d48113008409b811900421bec03281ab006a04e43ab80910e86075421683ad0ef60224335876107f20602048c1ab097a0c642068279012218c2010c583004104e62148249019e04743b7850f08ca079c387833b03c601cc06d8139028106de2ea80f50e0d007e2068319097623dc241847d1096007c23886230b12172c0db40218d920084132876c8043046408e802104fa1c62010c11d00421baa13ec42d0e9d00860d585670e0204a4010427783c6119a0ddc25b00be000e00183b6834b06940dd827183c6044a07ac0f50061037e20680de82c305440b040b182e2089414d80d903a202c2137c11f10cd097e1af818e83cf10a406781e680ab010c02a42598a2a00740bf424f8836047c25c879c8497152420280e10aa61e6c149424585d20f944228447048908c63c684c700f108960b8829c842306e414d40ef8afe03ba101c42303c60faa100c11f02ee07b419f8515060e05fa0fec9330e21041e390803d0de5033603480cd020d07de394803d0ded079e124870f020d022601a8729011215fc08e811f031d028e25d840d01461e220f0c03511fd077e01086c8839f160c12741a982de059444a418b8a6a14dc02186f106321f7a0bbc11f052d051613881448297132c0f48202826f00d437b4135844a087a08ac3ad09560db2075c16f02ca0bb42254011802204d40754111806a1ca206ac6bd03c20a8c00387ef022a0802055c17f094d00c620d811f07d9009e255861e8043010c01886a904ae009c39284bd035602ac01080550ed9008638c80430d1a0efc0108553080a07f2055c0270e4a06ac25e80310d521c5434682270832198c02886750cd620dc0cc853d04de175c3eb81fb026e0c7411881de804f009c06a8728804f00c40f881a9004e02ac0c58719008621dc33a87b702221c2416181950c2d044608880a90e790446142819503ce122a055c1f10062009c23b81a904ae0a9435480430e2a1a343b680bd039e06642a986750cd61edc2d0878f11561ccc43f80ab0dfa1c242e4859f029604442ad817701be1ca20e7c4ad03ed06a6273824b0e4a141427d8259043d02ae05580bd039e08440d4853f0b2a0f2c3768322804f1aa41fa809308221014261876d0e420d1c013424b84ae00c435484bd03561b4c0498411080a1db40fec1fd0e41086e22288de8063086c12a872904ae097c3b6827d013a04741a784c104f219d433587b70fae092c392800d0c2e09dc2428031032a02a41c382c3020e0504157870884fb095412f876d0436095c3948445018209dc39284bd0af6237c0b781650e42087c211811f097109de12a87290c2e090c0ca890084bf086c12b842904ca097c3928617000e0f4a132c429019e0f4a12fc1ab097a095c12a87290af601fc0bf816f02ca09cc10f85e5074e1e5429780630e6e13c40d2421b84aa1ca42c084e509ce095439481f104b2087c0a685050da21c9425e86d307ea086c287876d04be047212cc2550e5215ec0b74257925a0956463803481a70fd41fc8465023e1c82065c0cb01a618fa124c0cf07a1091628a81ec8297103c028814b0b3d08fe223811f107a1c82063c0cd018e18fa04bc465012e08b60bd807884570f1437541c7875a1a0a0acc18308cd040617481ad038e056437e8709031e09c421081010e4108a626a83ad00f21c8c114805d02aa0d8a114c72309aa05541b342198e461fc2109c15d0439056e28a817f08da04ca001c3ad0ede1354230815b00e61c8c271800283f30b4c1fa842708521c6430c86a883ef130438c84b701d20eb40c3c17f0a55027e135809e827704ec0c340d78276035a0a0c141105905d60ba882c82f705ec4164183830620b2034c06910590336066882c81a7034c416413f827e20b2063c0c71059032e065882c83db15e44a741e388ae253a0e3c2fb129d06e617e894e835b0bfc4a7419b8a42253a0c6c51b129d05fe1cc894e82e30be44a7416f8abe253a0b2c55d129d058e2a5829e8103152c0404161806e209a0a4c40d0efd051620282288163152c058405783a6015a024c2350091050e2a5832c8267152c1bc4131898205c2097c4190619006e1fd801a8253050c42b411784e204a2072c54f01c9016e151805a822710b415f40f18a720a22071c5450e35037e06083ba81a306fc0d640c58456147205fc4d102c502e606e8212812b099406f409388320252047c315076d01ae148882c807b02ec3ad803d0b0a077403580f9069223342c1874300ca02fc49085fd04d612d408b406b80d6)) (q (ReplayFast.packedGroup 6 0x1d8401281b1008a1d0c02f803300ee0d341044045869e1c040ad8349008901563b083f900771c1415c82cd024a1d9c04687428053160c001401b875a0222005c00b0036000a005c1190042000c00585830846047c00f80f30052066c0bf80790562080a014c185098d002e005801b839e1db2005c76d0036008c2c1801f0e8612ec1fc85470015006e42c85830ec20fe400d801f81ba10b41d6810f0805006e3a184bb0017154c1fc815b02c608540b781c0800700d400d818b00521aa439084050dd6007c005872905ae0464278801b000600a43548021036207e430c86d304821c64256803b033e0eb40c3825d00c6065a00dc00b0052007c08c876d02221aa4208807a801700d400580030036047c20d81b9012d006e08c801f001600a435480210e421014375872909e206c403e824100a9002e01a872900521aa408c800b023e006c0e3871880371db413186ea80171db40018029003e0084390854700ce0eb400587230432100c0c6819b02fe08a40cb400b82f6078c21740038016006c01486fd0d52008408c818b00da109c1d6876f08c2078c09d805d00060252005c035003600a437e801f0042046400586ea80db1c8407084050a921c641a485ed02b619a43cc81c900da07b41748469051a0d040e884a680db111c0f1807307ca1c8c1a0808080171ca427881b1001601f402ac17f0ede0eb40bd8218803700d43948119003e00a435486fd0a921db4036871908221a3403786eb0e4206c413480bd0b860ecc00d80550bbe021c2d5406f823e071a036c68d022217b433587d70f1e0c6425d841109e22094327814901ee11f40d980ac80530084014842900de0214010811900da023625783ad02fe022603b821880db046401086eb003e00a4042808907b201b437e82690e4e17943ca805f08520444278808f047101b602f8429023a033c124845f02460c9c052814100da02342354089810a1bf4014801f02321c8408f8177011210a408e825f0491021637e8029003e046438c84bb010a100404886550dd5024638c8119023a079c15a81250dd50216042872081131c8401880d90dd609a439385df0f32192c32b82e90401021612780288103132c0bf86c10706087a03dc07b0dd5019e1fc83d902321a3438c83490976154c040815b008b07a425340298eda044401081f10052007c38a868d0232159c022844501461c64216805f09aa0eb403b83b704321c8c0aa818d032e100a022c09d023213c40f880290c9e06c4375401f8222007c08c80210dd6010c02280670d521f340c5803b0e4210142a986750f6e01fc0424067803e10a4010806703761c62033c1190dd6011401087cd0076007c214834f049e1c8403386fd00df0a8c06a805b8096016a033c0430802154c33a87b71252171a01dc4ad095e12ec0bf803b0e31012e0f28210808b007c375804302321a3401080450d52022438c8093097617b433486750cd61e640e487b70fae093c390834902b6012c37e807f03d61c2418e826b058618b42d781a101520f5c103831509d2212a025c04304d2170412580e105d207440f682e7094d011609c801e8053151c2a4806e803f1bac3b6801f088a008408c82d501821f340148719075a135412d853102ba05340cd817f043e12bc03983c502261aa2014c04309761034313401f804204643e6876d03e21bac00f86a904c61c6426a83ad04b614c40ae814d0336087c0398159045a119a00fc0430ace1c54346811d013a04a406984bb0632154c3d986750cd61edc3c787d7104a234c03383190f1e20943eb801f088222e2010c02103aa2414010c04b0042060a013c4df0721008608c84bd009606040488429004200d437b82cf0356041438280f50ec207cc03f81a704e6219412885e504d6216c3ca863103f607d4200804503a21d0c013834d005107ce01a819b02b61e343b78742834f01fc08a83a310c9041608c80350dee06ac25e842904b21e9447085e510b604541288105109207d402281d1004e1d0c200824f0ec1045601a80f30ec210043a183ad00ee04520c0c58300950246025876d017602442c1822681e70594211811f02de0fb40e0813501e609b208ac21d021f07040398460804f05fc25581150c5e009c1c281968123046402580210302160c09b84bd023e1db403281ab012207cc2f28795006a09943a181a709ce043a0c0c04b023200842c181370eda07cc3bd866b03020fe4106c0350ec107ce0d5824680970084025811883bf044c0dcc19b0371069e1d680770226066c10e418b823e106c25c816501f305bc09a40b58cea168408580d907d901de03b82708097044437581ab097a0b540ef846d00961aa405a8055050a1db42f2877b0f2a19ac2408181062a101407c872080971bac23682d5035612f4025876d0852235c025876d08521bac23681ab097a0f4418a84810c921edc03f827280971bac16a84bd043602443908719023e108c05340218042012c36486a5007a1b12025c0210096060e2c1812f844e00f409b404b822200843548119097a04bc0d384f1009608341d6876f084e05ec0c1846100f2047c0cd82130e4207cc20284ab0aa614c4126818a841b13c42b381a700fa1baa025c4f1097a069c3b6841108de05fc0258719075a12ac298824d0316244c2a386a10e41062e1068674809713c4208846f097a) (q (ReplayFast.packedGroup 6 0x44436486fd012a02e433482e90f1500d60128041010500c62c180148027000c012802101ba01b449780130057018403b40138016003404480590056049c10240078eda000e0058031000e029c01a80c9077e15fc2c1879f0016029c214800302de004a014c043013100762c18136800f029c01a800b001a00c400386bd019e02a401484b70dd6151405384290e52015c04b82b10e32007437e88dd0e420d0437286690cea192c3db827f0cb218b429e8709093605e40e88192803b003439480a7003a075c2bd851502ee02bc390402984aa002c00686c900fa0ac401486eb014e1ca401880a9019e035437e85c70af61dec0bb866b0dca1c82018c00b014e014a014c00b0d9201f438c401980360d6435781af00320a1200dc0ff0017002c2c1801b025e002a00dc585001700342a286a90d1a1c54077800b00521db4208803d0222006c05b8445006208f415884b510da145c33486750cd6088432585a10f1e0f5408f80ad079a14441e484f509da14ec30183f301b20434085835102d6125c24d823b0b5900c6006876d088a1aa405b80ef082215141d680310d9212dc2a985170442047c21080b502d2063a018c2d7075a01043b684450d521bac01885330122139c02d8135032201d41104031801a1bac1d680ef0d521db4208872303c604042308467084205a40ab822104661bf414e81ff0541006e00680ef007a00a43b686a90822002c2a2868d0e2a013436484b7008e154c37e86690392006c11e82b1047e06e40358467085e0ec401f83f2803703bc01883ad008201c4295818d033605cc04580510036087a028c07302b1013601e80290016008400680ef006a1db435486eb03a6013411e886d0cea1edc3998676809b03bc1d680510a660244298805b026a066c039807500d610ba01ec6a90b0209540fb40298d5203bc12b80970e3200a4375800d01c619d43db87130ced00a600680ef0d52002c12b809701261c6415881770e4200a437e80e30ce6184c334804d001a1b2425a86a901de1bac15285cf0079013607786a9012e024c010804d006300c402d80f8809b003404b8719056205dc3908341096a013418a8355073614cc028c25d0e4601ac13b404d84ea009a014c00d01c619a40e48341096a1514346808d0099002e00685450d52002c01486c9096e01443b6891300de0034335878f004a15142c0813108161ca438c853f04ce010437582b5010d014600686c9096e151435480ef04aa1ca42c080970316024c38c872100a2154a037c22b0221014633486750f6e003435486c911de1bf425b80ef0dd60a94389803d81621c22005c00b0e52160401486c9007a00342a284b70d521db448986750f6e1ca407786eb017a18b433b403d801a1b2401285450d5203bc04b82b1012600f40bb81070682014418a806e805300940108089005101be03780cb07ad00f6377803d0e31023600681c9096a15141a0814501c20912026c0e10c6e11a41f2804d03b2054c2d84049811a228a021c00d03ae007428a80af041a047c21183e8806f003413482d30a8a24240e681d7003a068c2de85df046a094c0218799006e21740a780490b5a164c1b784dd0b760f6c0508765072d02ee2118203046102e600681d7003a14540f68073023e078c012821d074e06a405781650aa102be00684b50a8a1b941a084010cd2050c3cc864b01e20a3c25f82e90a7605f40f640ad82da08ba052c807001900b601680d6810f030433a866b0f6e1e3c052828280df021c037401b80360e2a046c6a30fb5020e01d808d004d003605380350256003404140ab8636030c385408382fe020c07540a784aa24ba052c7cb032a028e18a80268087010c44c866e80a321dc26080510d9d000e4218002812f077400140958486000a048c2610005023e0688002811b040c00140898386000a038c0710005021e0df8002810b02fc001408386b6000a040c281000501f60418002801b0034001407b81f6000a03bc0b9000501be245800280db083c001406791ea000a031c0fd00050176281800280b713ec0014055837a000a022c1c500050106267800280770cbc00140318a0a000a014c4870005009e2468002804b0c3c001402189a2000a00dc3290005004e0b280128007006c001857b03c2000a00fc11d0251006e2be80028017051c0ba85708007042400585850005002e4968003806a000c005803d00521bda005c00312a2002c0018021023206dc01282f7003e160c382802303e601fc43281cb0ef619ac020801a803f000c010802505ee019400581b7085204640f880290e6a1c14151802301ea009c06e801f03e61d0c1a4811500fe12ec0f588650aa6069c3348675032a06840da864b0f6e052c3ac84bf026602bc0ed4027854610a4067805a804b000c143800b0042046401282b9060a09a42ef87990c96160c01d80270ec210040f9801b80361d0a013c54900621e4410040258016000c010811900521bdc012801f004e05dc07982b102fd009e3a184bb0d3e1cd413480650a920a1c3b083490802154c47086690cea06840da87990bea1edc13f80af0b2a196c03f871103fa045c0e880ab08da076409980270551009609c800b806a000c3b680bb12a2002c3b6800300420464012811f084600a402280a70e8501161ec8023081a00ea012c1190006008401480550546) (ReplayFast.packedGroup 5 0x2c003800d000200d40208585059a15fc01882b90b061b5425b8217013210343a6826b124d00c60068007001616142bf854500460a8c042803b07660fe406283890aa60e741a08669088e07240dc87db0f1a0364090805900610106003800d006a0004375872903a624bc02086c9096e014e2bd80450e3210343a6826b0ced01160058007069e077c04e811f04361c82020c00b00420a8c042863f00b2020412e87230f1a1d0201ac00d0016001c00082b903a601042c28015002f160c38286d5096e16f410b840d01310056003800d0afe074c0f88021002a062402a803b0072160c39a8705013209a425a840d10da09ec47086690cea19cc02981af0f3207243db86130ec204f405983b30682039439c863b0b0e0e342d28431003201740514015801a001c01081f10afe074c2a280350072160c04c87350e0a005425a840d10da09ec1348017008a238433486750ce606740e487b70c2604f4059863b0b0e16940298761068200640248315086201ec013405380160474211811f08c900e6006800700721a4c3cc88be806b002c216805f006a1c72020c00d0036000415c81d30e521bf42c080410d9203a425b80368083000c2c080010042002431f80550af6018c01dc00b001a0eb4216803308c2047c1a640098016003400386fd04d21a3438a8545008a15ec03380350e321034436827b0cd219d408e81c90f6e08fc09e846708ca18ec1d3842300121c842188341009100d60058059085a00ec1db400184aa0034003801b00820a1c2a2892f000200d40c4857f1246019401f82b1009a160c34f873501321d84206886d07660d0433486750cd60e740e487b70f1e1f6c05980478156014a01fc00b004a0694038403580160034003801b00020104021892f050e15140238017006a0ac4062857f009a0074032803f0b061a7c39a80990ec2103443683b3068206643348675073a07243db87db0166014e0a880e680a305c4150404d8016108c137404780620006005800d0036001c0208043125e0a1c01285450e2a1bac08886c9012a19a433a81c90f6e000431f8189011e1e342bd80d304fa0ac438c807f047e1c2405d862d0e4220f41a081610fb50006006800b000e009425b80950cd619ec33a87b70cd217d43468715002e00d438c840d01be04740348129019a05040cc80b301b604b4384826b0c5a0aac15682370002136c1e182228087002c01080dd00da0a8c042820b0621010612a8013802624bc095803d008e24e401282590082010a023c92f007e00f601286c90dfa00f412c8041875a01042954043801a002c1588583005100fe2c181d4807b001c00680250dd6)))) (q (q (ReplayFast.packedGroup 4 0x1bac00080050dfa15ec01d8719096a1034470819500c500461d883a7002201e2004c003005601b2000c255001a002c0038001015200242c2801500520ae42bf802d0b061b5425b8615042e1dec01e8098805b002c00680070a8a008c151803b07f203141c485530cd219d405887b70b061d6438840298016003400380150012161400080a90a8a010c014857f00ca00fc15880c5009a160c34f87350daa02643b0840d04f20ecc28b8341073a19a433a843303921edc024887f0c7500a600485850039005600680090b0a00040548029057200542c187050daa12dc12881a3014900a6006800b00121614000802d0afe00fc15885830e0a00a436a402d804200c2004c00d000e000405486eb0e5224bc004802d0d9212dc00f802f034615ec14280450ef61c6401ec66b04f100be0038025012a19d43db802e803f002c2db801e805f02a431687090af601fa016c003001600244978729000200841518085018e18fc016802f115202042bd802703ca1c8c294878d04ed0026006801b125e1ca437586fd00121b2425b8035006f15ec01b40358e5215ec01e40098006002c003800d0dd61bf44978729000202a4010803103a61e4c004877b01ae19ac436809c8063002c0068003004a022406e806d023600bc0f780d702be04fc0b3400184aa) (ReplayFast.packedGroup 3 0xec15885830072003c39a870501321d8413484b5081a21b41a086310cd219d43398195033a06bc0e487b70c26161c2c585a50c720064024831508620174013400f8016108c0274003800e003400086eb0e52000c49786c9003e12dc00a8053001a001c005800f004a0254334866b039215ec01f871901be08fc08e80c702ca06e40088466802b003400d80030d9212dc39486eb0dfa00dc001892f0069000e006800b0e521bac0008005125a007c00180ed00460a8c1ec834d00660314004800d000e006c1fc868d0e2a151410d85530af619a433a866b044a17d43db867b053a1c24174809e8007000c00680070042)) (q (ReplayFast.packedGroup 2 0x304025829d023a06b42b98120800b002c00680070036003c14380030b0a000404d80050a8a15fc01f80090562031400e804d00ca160c34f87350daa02643b0840d04f20ecc1a0839d033219a433581c90f1e011c3ed400f801a001c00580030b0a000400982cd0572005c00680070afe026c2a281f10042) (q (ReplayFast.packedGroup 1 0x1c00085450006161400780ed000a0b3415c857f0012160c36a84b704a2068c10b8099081a1d343fc826b03a201443884009800e002c01682a30152) (ReplayFast.packedGroup 0 0x12a800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475748 : (runProg 6 (evenMask 217) (s2475748,get4 s2475748 0) p2475748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h96 h110 h120 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475748 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1017,(R u60 Z2231 60),Z3619⟩,⟨(R u7 Z341 7),(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3877⟩,⟨Z547,(R Z1603 u96 96),Z2788,Z4043⟩,⟨Z797,(R u101 Z1932 101),(R u64 (R u60 Z3276 60) 64),Z797⟩⟩,⟨⟨(R u1 Z44 1),Z1113,Z2254,Z3691⟩,⟨(R u1 Z402 1),(R (R Z1393 u89 89) u123 123),Z2627,Z3936⟩,⟨Z593,Z1734,(R u120 Z2841 120),(R Z4071 u96 96)⟩,⟨Z873,(R Z2035 u56 56),Z3339,Z873⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),Z2346,Z3775⟩,⟨Z459,Z1506,(R u60 Z2667 60),Z3979⟩,⟨(R Z700 u110 110),Z1773,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4109⟩,⟨Z902,Z2119,Z3433,Z902⟩⟩,⟨⟨Z188,(R u120 Z1221 120),(R (R Z2482 u110 110) u128 128),Z3835⟩,⟨Z503,(R (R Z1547 u90 90) u96 96),(R u37 Z2719 37),Z4011⟩,⟨(R u71 Z746 71),Z1854,(R u125 (R u121 Z3144 121) 125),Z4145⟩,⟨Z945,Z2193,Z3564,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1021,(R u60 Z2235 60),Z3644⟩,⟨(R u71 Z362 71),Z1355,(R (R Z2591 u113 113) u122 122),Z3906⟩,⟨Z557,(R u37 (R u1 Z1666 1) 37),(R u120 Z2793 120),(R Z4050 u96 96)⟩,⟨Z811,(R u101 Z1941 101),Z3318,Z811⟩⟩,⟨⟨(R u65 Z66 65),Z1125,Z2262,Z3710⟩,⟨Z440,(R Z1469 u61 61),(R (R Z2644 u113 113) u123 123),(R Z3945 u96 96)⟩,⟨Z597,Z1750,(R u120 Z2901 120),(R Z4077 u96 96)⟩,⟨Z878,Z2052,Z3353,Z878⟩⟩,⟨⟨Z157,(R u71 Z1174 71),Z2383,Z3783⟩,⟨Z470,Z1512,(R u120 Z2679 120),(R Z3984 u96 96)⟩,⟨(R Z704 u110 110),Z1813,(R u60 (R u57 Z3003 57) 60),Z4128⟩,⟨(R Z912 u90 90),(R Z2140 u58 58),Z3471,(R Z912 u90 90)⟩⟩,⟨⟨Z290,(R u57 Z1239 57),(R Z2486 u128 128),Z3858⟩,⟨Z515,Z1553,Z2758,(R Z4018 u90 90)⟩,⟨Z758,Z1868,(R u64 Z3173 64),Z4152⟩,⟨Z952,(R (R Z2217 u105 105) u123 123),Z3570,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1046 u5 5),(R u60 Z2239 60),Z3656⟩,⟨(R u71 Z366 71),(R Z1364 u28 28),Z2597,Z3914⟩,⟨(R Z572 u28 28),(R u101 (R u65 Z1692 65) 101),Z2799,Z4063⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),Z3323,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1135 7),Z2276,Z3716⟩,⟨Z447,(R u125 Z1489 125),Z2650,Z3955⟩,⟨Z628,Z1755,(R (R u120 Z2910 120) u128 128),Z4088⟩,⟨Z882,(R u120 Z2057 120),Z3386,Z882⟩⟩,⟨⟨Z161,Z1193,Z2411,Z3792⟩,⟨Z481,Z1517,(R u120 Z2686 120),Z3993⟩,⟨(R u7 Z723 7),Z1822,(R u64 (R u60 Z3058 60) 64),Z4132⟩,⟨Z917,(R (R Z2165 u105 105) u110 110),Z3508,Z917⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1248 57),(R u57 Z2497 57),Z3862⟩,⟨Z525,Z1566,Z2771,(R Z4025 u90 90)⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4161⟩,⟨Z970,(R Z2221 u123 123),Z3578,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1075 u69 69),(R u60 Z2243 60),Z3663⟩,⟨Z386,(R Z1388 u89 89),Z2616,Z3921⟩,⟨Z584,Z1726,(R u120 Z2833 120),(R Z4067 u96 96)⟩,⟨Z866,(R u101 (R u71 Z2000 71) 101),Z3331,Z866⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1146 7),Z2335,Z3752⟩,⟨Z454,Z1502,Z2657,Z3964⟩,⟨(R Z651 u69 69),Z1760,(R u57 Z2922 57),Z4102⟩,⟨Z889,(R u57 Z2076 57),Z3424,Z889⟩⟩,⟨⟨Z181,Z1209,Z2420,Z3824⟩,⟨Z493,Z1534,(R u37 Z2703 37),(R Z3999 u90 90)⟩,⟨(R u71 Z739 71),Z1842,(R u125 (R u121 Z3137 121) 125),Z4139⟩,⟨Z935,Z2170,Z3524,Z935⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1254 57),Z2544,Z3868⟩,⟨Z535,Z1592,(R Z2777 u56 56),(R Z4033 u90 90)⟩,⟨Z785,(R u101 (R Z1904 u69 69) 101),(R (R Z3262 u123 123) u128 128),Z785⟩,⟨(R Z995 u28 28),(R u60 Z2226 60),Z3608,(R Z995 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1018,Z2232,Z3620⟩,⟨(R u7 Z342 7),(R Z1313 u58 58),(R Z2567 u58 58),Z3881⟩,⟨Z548,Z1614,(R u120 Z2790 120),Z4045⟩,⟨Z799,(R u101 Z1934 101),(R u64 (R u60 Z3277 60) 64),Z799⟩⟩,⟨⟨(R u1 Z45 1),Z1120,Z2256,Z3699⟩,⟨(R u65 Z415 65),Z1428,(R (R Z2641 u113 113) u123 123),Z3938⟩,⟨Z594,Z1735,Z2858,(R Z4072 u96 96)⟩,⟨Z875,Z2048,Z3341,Z875⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2347,Z3776⟩,⟨Z460,Z1507,(R u120 Z2674 120),Z3980⟩,⟨(R Z701 u110 110),Z1787,(R u60 (R u57 Z3000 57) 60),Z4112⟩,⟨Z903,Z2124,Z3434,Z903⟩⟩,⟨⟨Z247,(R u120 Z1224 120),(R Z2483 u110 110),Z3839⟩,⟨Z509,(R (R Z1548 u90 90) u96 96),(R u101 Z2729 101),Z4015⟩,⟨(R u71 Z748 71),Z1865,(R u125 (R u121 Z3149 121) 125),Z4146⟩,⟨Z947,Z2194,Z3566,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1022,Z2236,Z3645⟩,⟨(R u71 Z363 71),Z1358,(R (R Z2592 u113 113) u122 122),Z3908⟩,⟨(R Z569 u28 28),(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z4052⟩,⟨(R u1 Z814 1),(R Z1957 u110 110),Z3319,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z68 65),Z1126,Z2264,Z3712⟩,⟨Z443,(R Z1470 u61 61),(R (R Z2646 u113 113) u123 123),Z3948⟩,⟨Z598,Z1752,(R (R u120 Z2906 120) u128 128),(R Z4078 u96 96)⟩,⟨Z879,(R u120 Z2053 120),Z3382,Z879⟩⟩,⟨⟨Z158,Z1177,Z2389,Z3784⟩,⟨Z473,Z1513,(R u120 Z2680 120),Z3987⟩,⟨(R u7 Z710 7),Z1814,(R u57 Z3013 57),Z4129⟩,⟨(R Z914 u90 90),(R Z2141 u58 58),Z3488,(R Z914 u90 90)⟩⟩,⟨⟨Z293,(R u57 Z1242 57),(R (R Z2487 u110 110) u128 128),Z3859⟩,⟨Z520,Z1554,Z2760,(R (R Z4019 u90 90) u96 96)⟩,⟨Z759,Z1869,Z3178,Z4156⟩,⟨Z954,(R Z2218 u105 105),Z3572,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1050,(R u60 Z2240 60),Z3658⟩,⟨(R u71 Z367 71),(R Z1365 u28 28),Z2604,Z3915⟩,⟨Z573,(R u101 (R u65 Z1698 65) 101),Z2804,Z4064⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1974 7) 37),Z3325,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z87,(R u7 Z1137 7),(R u37 Z2278 37),Z3721⟩,⟨Z450,(R Z1494 u89 89),Z2651,Z3958⟩,⟨Z631,Z1756,(R (R u120 Z2911 120) u128 128),Z4092⟩,⟨Z883,(R u57 Z2067 57),Z3388,Z883⟩⟩,⟨⟨Z162,Z1194,Z2414,Z3813⟩,⟨Z484,Z1518,Z2689,Z3994⟩,⟨(R u7 Z725 7),Z1833,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4134⟩,⟨Z919,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3509,Z919⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1250 57),(R u57 Z2499 57),Z3863⟩,⟨Z526,Z1577,Z2772,(R Z4026 u90 90)⟩,⟨Z776,(R u101 Z1890 101),Z3211,Z4167⟩,⟨Z973,(R (R Z2222 u105 105) u123 123),Z3579,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,Z2250,Z3665⟩,⟨Z387,(R (R Z1389 u89 89) u123 123),Z2618,Z3924⟩,⟨Z586,Z1727,(R u120 Z2834 120),(R Z4068 u96 96)⟩,⟨Z868,Z2011,Z3333,Z868⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1148 7),Z2336,Z3753⟩,⟨Z455,Z1503,(R u60 Z2661 60),(R Z3965 u96 96)⟩,⟨Z652,Z1761,(R u57 Z2926 57),Z4105⟩,⟨Z891,(R u57 Z2080 57),Z3425,Z891⟩⟩,⟨⟨Z184,(R u120 Z1212 120),Z2432,Z3825⟩,⟨Z496,Z1535,(R u37 Z2710 37),Z4001⟩,⟨(R u71 Z740 71),Z1843,(R u125 (R u121 Z3138 121) 125),Z4140⟩,⟨Z938,Z2174,Z3531,Z938⟩⟩,⟨⟨Z334,Z1305,Z2553,Z3874⟩,⟨Z538,Z1595,(R u120 Z2780 120),Z4034⟩,⟨Z788,(R u37 Z1908 37),(R u64 (R u60 Z3265 60) 64),Z788⟩,⟨(R Z996 u28 28),Z2227,Z3610,(R Z996 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,(R u60 Z2233 60),Z3632⟩,⟨(R u7 Z343 7),(R (R Z1314 u28 28) u58 58),(R (R Z2588 u113 113) u122 122),(R Z3904 u90 90)⟩,⟨Z550,(R u64 Z1616 64),(R u120 Z2791 120),Z4048⟩,⟨Z802,(R u101 Z1937 101),(R u64 (R u60 Z3283 60) 64),Z802⟩⟩,⟨⟨(R u65 Z63 65),Z1123,Z2258,Z3707⟩,⟨(R u65 Z424 65),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z2642 u113 113) u123 123),Z3940⟩,⟨Z595,Z1737,(R u120 Z2889 120),(R Z4073 u96 96)⟩,⟨Z876,(R u120 Z2049 120),Z3351,Z876⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2348,Z3780⟩,⟨Z462,Z1509,Z2676,(R Z3981 u90 90)⟩,⟨(R Z702 u110 110),Z1791,(R u60 (R u57 Z3001 57) 60),Z4113⟩,⟨Z906,Z2126,Z3437,Z906⟩⟩,⟨⟨Z287,(R u120 Z1227 120),(R (R Z2484 u110 110) u128 128),Z3841⟩,⟨Z512,(R (R Z1549 u90 90) u96 96),(R u125 (R u101 Z2734 101) 125),Z4016⟩,⟨(R u71 Z749 71),Z1866,(R u125 (R u121 Z3150 121) 125),Z4148⟩,⟨Z948,Z2195,Z3568,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,(R u60 Z2237 60),Z3651⟩,⟨(R u71 Z364 71),(R Z1362 u28 28),(R Z2593 u122 122),(R Z3909 u96 96)⟩,⟨(R Z570 u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z4056⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),Z3321,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1127,Z2267,Z3713⟩,⟨Z444,(R Z1472 u61 61),Z2647,Z3952⟩,⟨Z599,Z1753,(R (R u120 Z2907 120) u128 128),Z4080⟩,⟨Z880,(R u120 Z2054 120),Z3384,Z880⟩⟩,⟨⟨Z159,Z1182,Z2406,Z3786⟩,⟨Z477,Z1515,Z2683,Z3991⟩,⟨(R u7 Z713 7),Z1817,(R u57 Z3014 57),Z4130⟩,⟨(R Z915 u90 90),(R Z2143 u58 58),Z3500,(R Z915 u90 90)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1244 57),(R u57 Z2490 57),Z3860⟩,⟨Z522,Z1559,Z2762,(R Z4021 u90 90)⟩,⟨Z769,Z1870,(R (R Z3183 u58 58) u61 61),Z4157⟩,⟨Z961,(R (R Z2219 u105 105) u123 123),Z3574,Z961⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1051,Z2241,Z3660⟩,⟨(R u71 Z368 71),(R Z1366 u28 28),Z2610,Z3916⟩,⟨Z574,Z1712,Z2806,(R Z4065 u96 96)⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z3327,Z864⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),(R u101 Z2317 101),Z3722⟩,⟨Z452,Z1500,(R u60 Z2655 60),Z3959⟩,⟨Z638,Z1758,(R u57 Z2920 57),Z4099⟩,⟨Z884,(R u57 Z2070 57),Z3390,Z884⟩⟩,⟨⟨Z163,Z1199,Z2415,Z3816⟩,⟨(R Z487 u90 90),Z1519,(R u120 Z2692 120),Z3997⟩,⟨(R u71 Z733 71),Z1839,(R u125 (R u121 Z3132 121) 125),Z4135⟩,⟨Z921,(R (R Z2167 u105 105) u122 122),Z3512,Z921⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),(R u57 Z2503 57),Z3864⟩,⟨Z529,Z1590,Z2773,(R Z4028 u90 90)⟩,⟨Z777,(R u101 Z1891 101),Z3231,Z777⟩,⟨(R Z992 u28 28),Z2223,Z3589,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1083,Z2251,Z3668⟩,⟨(R u1 Z389 1),(R (R Z1390 u89 89) u123 123),Z2619,Z3928⟩,⟨Z588,Z1728,(R u120 Z2837 120),(R Z4069 u96 96)⟩,⟨Z869,Z2022,Z3335,Z869⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),Z2340,Z3756⟩,⟨Z456,Z1504,(R u60 Z2662 60),Z3972⟩,⟨Z690,Z1763,(R u57 Z2927 57),Z4106⟩,⟨Z894,Z2086,Z3427,Z894⟩⟩,⟨⟨Z186,(R u120 Z1215 120),Z2434,Z3830⟩,⟨Z499,Z1536,(R u37 Z2712 37),(R Z4002 u96 96)⟩,⟨(R u71 Z742 71),Z1844,(R u125 (R u121 Z3142 121) 125),Z4141⟩,⟨Z940,Z2179,Z3550,Z940⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1310 u28 28) u58 58),(R Z2562 u58 58),Z3875⟩,⟨Z545,Z1597,(R u120 Z2781 120),(R Z4035 u96 96)⟩,⟨Z791,(R u37 Z1910 37),(R u64 (R u60 Z3270 60) 64),Z791⟩,⟨Z997,Z2228,Z3614,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1020,Z2234,Z3641⟩,⟨(R u7 Z344 7),Z1341,(R (R Z2589 u113 113) u122 122),Z3905⟩,⟨Z555,(R Z1627 u28 28),(R u120 Z2792 120),Z4049⟩,⟨(R Z805 u96 96),(R u101 Z1938 101),Z3317,(R Z805 u96 96)⟩⟩,⟨⟨(R u65 Z64 65),Z1124,Z2260,Z3708⟩,⟨(R (R Z436 u89 89) u105 105),Z1447,(R Z2643 u113 113),Z3943⟩,⟨Z596,Z1749,(R u120 Z2892 120),(R Z4074 u96 96)⟩,⟨Z877,(R u120 Z2051 120),Z3352,Z877⟩⟩,⟨⟨Z155,(R u71 Z1172 71),Z2382,Z3782⟩,⟨Z467,Z1511,Z2677,Z3982⟩,⟨(R Z703 u110 110),Z1799,(R u60 (R u57 Z3002 57) 60),Z4121⟩,⟨Z909,(R Z2138 u58 58),Z3439,Z909⟩⟩,⟨⟨Z289,(R Z1229 u96 96),(R (R Z2485 u110 110) u128 128),Z3854⟩,⟨Z514,(R (R Z1552 u90 90) u96 96),Z2753,(R Z4017 u90 90)⟩,⟨(R u71 Z751 71),Z1867,Z3158,Z4151⟩,⟨Z950,Z2201,Z3569,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1032,Z2238,Z3653⟩,⟨(R u71 Z365 71),(R Z1363 u28 28),Z2594,(R Z3910 u96 96)⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1678 1) 37),Z2796,Z4057⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z3322,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z70 65),Z1128,(R Z2273 u124 124),Z3715⟩,⟨Z446,(R u125 Z1483 125),(R u60 Z2649 60),Z3953⟩,⟨Z626,Z1754,(R (R u120 Z2909 120) u128 128),Z4085⟩,⟨Z881,(R u120 Z2056 120),Z3385,Z881⟩⟩,⟨⟨Z160,Z1183,Z2409,Z3789⟩,⟨Z479,Z1516,(R u120 Z2685 120),Z3992⟩,⟨(R u7 Z722 7),Z1818,(R u57 Z3015 57),Z4131⟩,⟨(R Z916 u90 90),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3505,(R Z916 u90 90)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1245 57),(R u57 Z2493 57),Z3861⟩,⟨Z523,Z1560,Z2770,(R Z4022 u90 90)⟩,⟨Z770,(R u37 Z1885 37),(R u125 Z3193 125),Z4160⟩,⟨Z969,(R (R Z2220 u105 105) u123 123),Z3577,Z969⟩⟩⟩,⟨⟨⟨Z35,Z1054,(R u60 Z2242 60),Z3661⟩,⟨(R u71 Z369 71),Z1384,Z2615,Z3920⟩,⟨Z576,Z1724,(R Z2830 u56 56),(R Z4066 u96 96)⟩,⟨Z865,(R u101 (R u71 Z1999 71) 101),Z3328,Z865⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1143 7),Z2330,Z3724⟩,⟨Z453,Z1501,(R u60 Z2656 60),(R Z3962 u90 90)⟩,⟨(R Z649 u69 69),Z1759,(R u57 Z2921 57),Z4100⟩,⟨Z885,(R u57 Z2074 57),Z3412,Z885⟩⟩,⟨⟨Z164,(R Z1206 u56 56),Z2418,Z3823⟩,⟨(R Z491 u90 90),Z1520,(R Z2697 u124 124),Z3998⟩,⟨(R u71 Z736 71),Z1840,(R u125 (R u121 Z3136 121) 125),Z4138⟩,⟨Z926,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3515,Z926⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1253 57),Z2541,Z3866⟩,⟨Z531,Z1591,(R Z2776 u56 56),(R Z4032 u90 90)⟩,⟨Z782,(R u101 Z1892 101),(R u125 Z3253 125),Z782⟩,⟨(R Z994 u28 28),Z2225,Z3591,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1102,Z2253,Z3670⟩,⟨(R u1 Z392 1),(R (R Z1391 u89 89) u123 123),Z2626,Z3935⟩,⟨Z591,Z1732,(R u120 Z2839 120),(R Z4070 u96 96)⟩,⟨Z871,Z2029,Z3337,Z871⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1158 71),Z2342,Z3763⟩,⟨Z458,Z1505,Z2663,Z3978⟩,⟨Z695,Z1765,(R u57 Z2928 57),Z4108⟩,⟨Z897,Z2117,Z3432,Z897⟩⟩,⟨⟨Z187,Z1220,Z2435,Z3833⟩,⟨Z500,Z1546,(R u37 Z2716 37),Z4009⟩,⟨(R u71 Z745 71),Z1845,(R u125 (R u121 Z3143 121) 125),Z4142⟩,⟨Z943,Z2191,Z3563,Z943⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1311 u28 28) u58 58),(R Z2563 u58 58),Z3876⟩,⟨Z546,Z1598,(R u120 Z2783 120),Z4042⟩,⟨Z795,(R u37 Z1911 37),(R u64 (R u60 Z3271 60) 64),Z795⟩,⟨Z1001,(R u60 Z2229 60),Z3616,Z1001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475748 ok2475748)
