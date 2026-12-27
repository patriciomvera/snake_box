import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2480304 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 15637717129) (lf 6241787981) (lf 8389501005)) (node (node (lf 14027071633) (lf 116559775957036) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 9003002018649834406084) (lf 16443547861)) (node (node (lf 32437539397651) (lf 1695939) (lf 32437539397651) (lf 32437539397651)) (lf 105015911211163) (lf 121510733455517) (lf 9445881521099734106302)) (node (lf 123705863938193) (lf 140200551833775) (lf 15369789603) (lf 3195205))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 129204227498147) (lf 1695943) (lf 1135037413527748780)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 9076798002144061571270) (lf 8523849851)) (node (node (lf 18143888187405) (lf 14227767368) (lf 18143888187405) (lf 18143888187405)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3285391)) (node (lf 8338730055520019054755) (lf 9445602264933595480224) (lf 130307497435301) (lf 3391829))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 130304812916909) (lf 1728595) (lf 7315726417)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319574692) (lf 6510288969) (lf 2072701)) (node (node (lf 8117414157133615890572) (lf 15436734566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 9371954918371161129118) (lf 3244315)) (node (lf 12148121765) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 48933972369429) (lf 2007251)) (node (node (lf 10805764245) (lf 1597632) (lf 10805764245) (lf 10805764245)) (lf 100617327796375) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 141302345474209) (lf 3178801)) (node (lf 12282290339) (lf 647245) (lf 15638257893) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 127554490237064) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 9003002017000365523092) (lf 17114783975)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150619963546) (lf 123709890928797) (lf 9408965512754617893054)) (node (lf 15101075617) (lf 9371810785588483047582) (lf 1876069) (lf 3375433))) (node (node (node (lf 11074117765) (lf 1572999) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 53331750395977) (lf 8523735143)) (node (node (lf 10537312403) (lf 139650057355316) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 9076798002144061472918) (lf 8523833451)) (node (node (lf 85837127663781805736230924) (lf 15435874376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 69825498701911) (lf 3514795)) (node (lf 55528894275619) (lf 581699) (lf 9003056068993060733092) (lf 3359063))) (node (node (node (lf 1187977) (lf 15435874311) (lf 1187977) (lf 1187977)) (lf 8707709976289488486564) (lf 6107619411) (lf 1657385142991847472)) (node (node (lf 7822230220957683957892) (lf 13087752250) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1098981675319459988) (lf 15101272279) (lf 14020088513050138345532)) (node (node (lf 4228112407) (lf 17047347326) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 12986944728738600517712) (lf 3277089)) (node (lf 15369412773) (lf 954875284410613892) (lf 9076870067985174806694) (lf 3514795))) (node (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 12544200349672429731860) (lf 2023635)) (node (node (lf 14563942551) (lf 14228652116) (lf 14563942551) (lf 14563942551)) (lf 855784546461073558) (lf 68725718605853) (lf 9335178535360133824700)) (node (node (lf 1297054836638056464) (lf 126459138850916) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 106115691405471) (lf 9445746397716005191840) (lf 3473717)) (node (lf 15503646887) (lf 12175328519692063703106) (lf 16040960235) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 15906611405) (lf 139104127590605)) (node (node (lf 10403111059) (lf 12886376500) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 52232775721031) (lf 16577781943)) (node (node (lf 102815008776339) (lf 15302418532) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 139103053717709) (lf 141304224555201)) (node (lf 2617548835) (lf 141300197744829) (lf 59930430971941) (lf 3260747))) (node (node (node (lf 13221798021) (lf 647175) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 6510223433) (lf 131407411994799)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 48934106603593) (lf 16980599019)) (node (node (lf 121506572181645) (lf 14228774996) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021045) (lf 140202833862875) (lf 3211535)) (node (lf 55528894275589) (lf 1630403) (lf 61029942616103) (lf 3490135))) (node (node (node (lf 95118293049477) (lf 17046757502) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 14295916691) (lf 1007667)) (node (node (lf 12282159251) (lf 116560715481146) (lf 12282159251) (lf 12282159251)) (lf 34638441930791) (lf 6376087579) (lf 141304224768189)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401632412) (lf 123710025212113) (lf 3227943)) (node (lf 125905692565637) (lf 98531217785703672605851654) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 5436088337) (lf 98967589650476) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 121510599237843) (lf 2056371)) (node (node (lf 87970997764232) (lf 15436611686) (lf 87970997764232) (lf 87970997764232)) (lf 1107989974220062870) (lf 68725987057693) (lf 1720444884832075870)) (node (node (lf 123705863954589) (lf 139653412798566) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 1859683) (lf 3408183)) (node (lf 11879637157) (lf 1925325) (lf 16846282987) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (lf 96218878664867) (lf 647239) (lf 1135037413930598604)) (node (node (lf 1220629) (lf 12080242740) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 12617969311018801217558) (lf 720952)) (node (node (lf 981886983952629915) (lf 16913031292) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3162371)) (node (lf 11476967587) (lf 141300197630113) (lf 13134550210374361710628) (lf 3244369))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 97318390292645) (lf 101553310987325458780586000) (lf 1144045712696787118)) (node (node (lf 14295474325) (lf 116560447045686) (lf 14295474325) (lf 14295474325)) (lf 103915996995749) (lf 5973401673) (lf 17114816731)) (node (node (lf 8117288054694580748428) (lf 15034081376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 140202699612375) (lf 3326223)) (node (lf 15369281699) (lf 55530505183301) (lf 13208364209916567142438) (lf 3277151))) (node (node (node (lf 918828892453707908) (lf 102265050841116) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 8043744303020015894674) (lf 1666398938913718322)) (node (node (lf 14429905047) (lf 126456320278586) (lf 14429905047) (lf 14429905047)) (lf 11437260579666835947542) (lf 16846135515) (lf 141304224653501)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 123709890961617) (lf 3309867)) (node (lf 56628540203047) (lf 48933166964805) (lf 860261) (lf 3408231))) (node (node (node (lf 10805715081) (lf 13087637548) (lf 10805715081) (lf 10805715081)) (lf 11879702701) (lf 121510599237781) (lf 9224480056518695862450)) (node (node (lf 118757994446984) (lf 1597512) (lf 118757994446984) (lf 118757994446984)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 141304358887647)) (node (lf 10805813393) (lf 105015911309471) (lf 6913024035) (lf 3277119)) (node (lf 15637815463) (lf 1925315) (lf 8389501035) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637815433) (lf 100344827939109294114897932) (lf 8389500973)) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 8117540287063797563540) (lf 16443547829)) (node (node (lf 50029725442067) (lf 14227767363) (lf 50029725442067) (lf 50029725442067)) (lf 7010609527555859234970) (lf 139103053766813) (lf 9445881521099733975230)) (node (lf 123708011454621) (lf 140200551833759) (lf 15772475619) (lf 3227973))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 1827023) (lf 1957999)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 12550824099) (lf 8191327264458147414166) (lf 8389615723)) (node (node (lf 33537319477269) (lf 14362001480) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 9298167940976408625308) (lf 3293443)) (node (lf 1351717) (lf 1153027620231053472) (lf 9003074085041039229124) (lf 3424597))) (node (node (node (lf 9731907717) (lf 15033491552) (lf 9731907717) (lf 9731907717)) (lf 103915460010125) (lf 5839167571) (lf 7047094321)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (lf 1098981675319574676) (lf 12691792317210438565960) (lf 1711436586065690716)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 139101174472861) (lf 9371950412022486253726) (lf 3522845)) (node (lf 11611185285) (lf 125908377247941) (lf 8781695141208057757862) (lf 3408225))) (node (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 46734814781461) (lf 2007219)) (node (node (lf 10134659209) (lf 1572936) (lf 10134659209) (lf 10134659209)) (lf 105015642742935) (lf 1810525) (lf 9445872513900345131196)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 11732412989545260630046) (lf 141302345441489) (lf 3375413)) (node (lf 15503515811) (lf 745549) (lf 15638249700) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 127555161342088) (lf 14832738501) (lf 139104127639781)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 9003002018649834291348) (lf 17114783959)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 9224218816401005428890) (lf 139103322218701) (lf 141304359002337)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 59930430972003) (lf 3457353))) (node (node (node (lf 13221601413) (lf 1597575) (lf 13221601413) (lf 13221601413)) (lf 837765199746654370) (lf 5436448841) (lf 8523735087)) (node (node (lf 12147925139) (lf 102266795671606) (lf 12147925139) (lf 12147925139)) (lf 31339638579221) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 121506572230797) (lf 16912449608) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472891) (lf 69825364451359) (lf 3547567)) (node (lf 29140078338053) (lf 680003) (lf 9003074083391570215076) (lf 3408215))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 8707655931444491223180) (lf 102157552558725185994768402) (lf 1657384043480219696)) (node (node (lf 1237015) (lf 12482838586) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 15101272277) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 139100905906333) (lf 12986944728738600517664) (lf 3178789)) (node (lf 15369281669) (lf 1026932878448541828) (lf 1908841) (lf 3309923))) (node (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 12544182333624451366932) (lf 2023603)) (node (node (lf 14563860617) (lf 14362869846) (lf 14563860617) (lf 14563860617)) (lf 1107989974220161190) (lf 68725987057749) (lf 9445872510601273245884)) (node (node (lf 1297089471455674384) (lf 138553766936676) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 140200686117051) (lf 9445746397716005126304) (lf 3506485)) (node (lf 127005875298467) (lf 1695949) (lf 15906726115) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 14832738445) (lf 139104127590573)) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 52232775720983) (lf 16577650871)) (node (node (lf 120409073868947) (lf 15435874371) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 121510330736797) (lf 141304291885280)) (node (lf 2885984291) (lf 141300197744817) (lf 57731139018789) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 1695751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 53331750363153) (lf 140203773485231)) (node (node (lf 117110136283283) (lf 12214403126) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 5973401685) (lf 16980599003)) (node (node (lf 121508719730837) (lf 14362001487) (lf 121508719730837) (lf 121508719730837)) (lf 103916399599773) (lf 140202833862871) (lf 3244303)) (node (lf 10773348923200854310916) (lf 1728707) (lf 13208364209916567371846) (lf 3342681))) (node (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 14698602707) (lf 811091)) (node (node (lf 14429642899) (lf 117660227125306) (lf 14429642899) (lf 14429642899)) (lf 34638441930775) (lf 104576584825608357357961242) (lf 139105067180253)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 141302345490653) (lf 3309863)) (node (lf 125906229436549) (lf 963883583311200390) (lf 860263) (lf 3457381))) (node (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (lf 3288719405) (lf 119311307530437) (lf 1859795)) (node (node (lf 972865490509791368) (lf 16913006716) (lf 972865490509791368) (lf 972865490509791368)) (lf 9076653868811560468630) (lf 51132995575837) (lf 1720444884832075838)) (node (lf 12953329823) (lf 140200686117039) (lf 6913040483) (lf 3522871)) (node (lf 11208532105) (lf 1794255) (lf 16040943787) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 11543830572) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 778319) (lf 1135037413930598572)) (node (node (lf 29139004465171) (lf 13893009460) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 12617996333166656798742) (lf 6980042808)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3195139)) (node (lf 12013838499) (lf 869299194305052832) (lf 13134568226422339960868) (lf 3342673))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 97318390292621) (lf 123709085556881) (lf 1144045712428351662)) (node (node (lf 12147925125) (lf 117659958689846) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 53332287332425) (lf 17114816699)) (node (node (lf 8117414157133615939732) (lf 15301640271) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 140202699612319) (lf 3178773)) (node (lf 99517413499043) (lf 55531042054213) (lf 131407277777063) (lf 3293535))) (node (node (node (lf 647185) (lf 12886179868) (lf 647185) (lf 647185)) (lf 11879702699) (lf 1744981) (lf 2023669)) (node (node (lf 118209782145171) (lf 138550948364346) (lf 118209782145171) (lf 118209782145171)) (lf 11437233557518980268054) (lf 14832853147) (lf 141304224522429)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 141302345474265) (lf 3326251)) (node (lf 10846928735012479320070) (lf 48933703852103) (lf 7047258185) (lf 3424615))) (node (node (node (lf 11879456905) (lf 11543314476) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 134704738771093) (lf 16980549861)) (node (node (lf 118757994430600) (lf 647235) (lf 118757994430600) (lf 118757994430600)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 141304358887615)) (node (lf 12953329821) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 15637733513) (lf 1925339) (lf 59930565189677) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (lf 96768164659336) (lf 14027432133) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 123156845821996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 50031738724379) (lf 14228676692) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029098) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 12953329809) (lf 7084410014100092207262) (lf 15504007331) (lf 3162439))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 1958095) (lf 7449960551)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 51131384602653) (lf 15033172040) (lf 51131384602653) (lf 51131384602653)) (lf 106115557187765) (lf 1826911) (lf 3326211)) (node (lf 29140078338083) (lf 1153027620096835744) (lf 9003074085041039229092) (lf 3473749))) (node (node (node (lf 9731907717) (lf 15301640199) (lf 9731907717) (lf 9731907717)) (lf 130303739076749) (lf 6107603027) (lf 1657385143260479568)) (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (lf 1098977826827436180) (lf 123709622509781) (lf 1711436586065690684)) (node (node (lf 6375612447) (lf 16913129596) (lf 6375612447) (lf 6375612447)) (lf 103915996946589) (lf 1843297) (lf 3178785)) (node (lf 15369347237) (lf 117111747289221) (lf 9076843046387410583718) (lf 3440993))) (node (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 48933972254741) (lf 2056439)) (node (node (lf 14563860629) (lf 1572943) (lf 14563860629) (lf 14563860629)) (lf 135802505322647) (lf 53332555816989) (lf 9445872513900345000124)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 9445746397716005191888) (lf 3391797)) (node (lf 12282355879) (lf 745551) (lf 1925227) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 127555161325704) (lf 15906480325) (lf 130307900350637)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1761367) (lf 17114783927)) (node (node (lf 120407060603027) (lf 15033983072) (lf 120407060603027) (lf 120407060603027)) (lf 9224227823600260169882) (lf 123709890863261) (lf 141304359002305)) (node (lf 8265006124671624773776) (lf 106115691421873) (lf 57731139264581) (lf 3195211))) (node (node (node (lf 11074183301) (lf 589831) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 6510223437) (lf 69826438291503)) (node (node (lf 14295408787) (lf 12886392886) (lf 14295408787) (lf 14295408787)) (lf 33538930286613) (lf 1777753) (lf 8523833403)) (node (node (lf 121508719730843) (lf 17046683720) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665325) (lf 105784551419033653416149022) (lf 3383707)) (node (lf 55528894341157) (lf 811075) (lf 9003074085041038983332) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 16912449543) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 14430150867) (lf 1007715)) (node (node (lf 10256777031044682629126) (lf 12482895930) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638441930803) (lf 123159866687700) (lf 141304224768237)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 12986944728738332016672) (lf 3162407)) (node (lf 99517413499013) (lf 1630279) (lf 7047274597) (lf 3375461))) (node (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 12544200348022960848916) (lf 2056419)) (node (node (lf 14563942549) (lf 15033958496) (lf 14563942549) (lf 14563942549)) (lf 1107989974220161174) (lf 53332555767837) (lf 2089087)) (node (node (lf 10805829789) (lf 139653278580836) (lf 10805829789) (lf 10805829789)) (lf 106115691372719) (lf 9445746397715736690848) (lf 3522869)) (node (lf 127005875364007) (lf 1679555) (lf 16846266603) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 15906480269) (lf 130307497500845)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 12617996333166656897094) (lf 852056)) (node (node (lf 837756402579759250) (lf 15436636262) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 139103053717661) (lf 141304291885248)) (node (lf 2886000675) (lf 141300197744801) (lf 13134568226422340206660) (lf 3342667))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 59926672416805) (lf 5436416017) (lf 140203773452463)) (node (node (lf 10537312389) (lf 12214460470) (lf 10537312389) (lf 10537312389)) (lf 11363446580124630417428) (lf 53332287348809) (lf 16980598971)) (node (node (lf 121508719730829) (lf 14362992726) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021037) (lf 123710025162911) (lf 3260687)) (node (lf 11611185315) (lf 1859779) (lf 13208364209916567371814) (lf 3359067))) (node (node (node (lf 918820095555379332) (lf 98966515908636) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154468903) (lf 14430134419) (lf 811059)) (node (node (lf 12282224791) (lf 123157785346106) (lf 12282224791) (lf 12282224791)) (lf 31339772698647) (lf 14967087323) (lf 139105067180221)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 123710025212065) (lf 3195179)) (node (lf 8412526040113556504708) (lf 1035941177349128326) (lf 7047274569) (lf 3539301))) (node (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 3288702993) (lf 121510330785941) (lf 1859763)) (node (node (lf 118757994446996) (lf 17047224446) (lf 118757994446996) (lf 118757994446996)) (lf 3825655861) (lf 68725718556701) (lf 1720444884831944766)) (node (lf 15100813471) (lf 140200686117023) (lf 7181475939) (lf 3359035)) (node (lf 15637733541) (lf 1925327) (lf 9224444023324234498218) (lf 3449251)))) (node (node (node (node (lf 4630683653) (lf 12080021511) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 909391) (lf 1067481769849749676)) (node (node (lf 46731190509587) (lf 116560312827956) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 122610110881943) (lf 6980042808)) (node (node (lf 1286173) (lf 647240) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 9298167940976811344028) (lf 3227907)) (node (lf 15235063971) (lf 1153027620231151792) (lf 130307766132933) (lf 3195219))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 123159329751244) (lf 7449976937)) (node (node (lf 14295408773) (lf 123157516910646) (lf 14295408773) (lf 14295408773)) (lf 134702322458773) (lf 6510288981) (lf 16846250171)) (node (node (lf 8117414157133615939724) (lf 15302516836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 140202699579551) (lf 3326231)) (node (lf 125905692565667) (lf 55530236715013) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 647199) (lf 13087506460) (lf 647199) (lf 647199)) (lf 11879702695) (lf 51133264076883) (lf 2056437)) (node (node (lf 118209782210711) (lf 139650460008506) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 16846151899) (lf 139104664395965)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 141302345474257) (lf 3375405)) (node (lf 10847144907794593103878) (lf 48933703852101) (lf 7047258185) (lf 3457383))) (node (node (node (lf 14026940553) (lf 11543371820) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 121510330671253) (lf 16980549845)) (node (node (lf 1269787) (lf 1695811) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 123709890977949) (lf 140204578824383)) (node (lf 15100813469) (lf 140200551866543) (lf 15504023779) (lf 3547567)) (node (lf 11879620745) (lf 1053962173398220994) (lf 8389501029) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (lf 127555161342116) (lf 14832771277) (lf 59930162339885)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (lf 864788446912544912) (lf 9002984002601856041108) (lf 1135041811574325428)) (node (node (lf 10404368998033204142098) (lf 14362001475) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029082) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 15100813457) (lf 9371810785588751483038) (lf 15772442787) (lf 3227975))) (node (node (node (lf 10000375941) (lf 1572871) (lf 10000375941) (lf 10000375941)) (lf 129204361715875) (lf 1712209) (lf 8523735147)) (node (node (lf 10182981046450943836164) (lf 138550545711156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 85837127663781805736280084) (lf 15301640264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187757) (lf 53332690034775) (lf 3449251)) (node (lf 55528357404707) (lf 565315) (lf 8707908163813707907236) (lf 3490133))) (node (node (node (lf 1122437) (lf 15301927012) (lf 1122437) (lf 1122437)) (lf 6936768500368374268044) (lf 5704933395) (lf 1657385143260479536)) (node (node (lf 117110136283269) (lf 12886425658) (lf 117110136283269) (lf 117110136283269)) (lf 9002857884217955877012) (lf 14564384981) (lf 1711436586065559612)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 53332690018385) (lf 3211553)) (node (lf 12148056197) (lf 125908377182341) (lf 9076870068535266164902) (lf 3490145))) (node (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 12544200349672429731908) (lf 2023651)) (node (node (lf 10805764233) (lf 1695936) (lf 10805764233) (lf 10805764233)) (lf 135801968320663) (lf 51133398294557) (lf 9445872513899808129212)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405487) (lf 8302034753247350751392) (lf 3424565)) (node (lf 15503581351) (lf 876623) (lf 7449960491) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 13758931085) (lf 139104127639725)) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 48934106587207) (lf 16577781975)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 139103322218653) (lf 141304358772929)) (node (lf 1335331) (lf 106115691421857) (lf 57731139264549) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1105992) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430763) (lf 5436448785) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 53332287348821) (lf 17114833147)) (node (node (lf 121508719763613) (lf 14227767375) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 123710025195735) (lf 3162383)) (node (lf 55528357404677) (lf 1614019) (lf 1892455) (lf 3473751))) (node (node (node (lf 112710479126669) (lf 16912539772) (lf 112710479126669) (lf 112710479126669)) (lf 8707709974640019669132) (lf 14698586323) (lf 1007699)) (node (node (lf 10671546515) (lf 13893058618) (lf 10671546515) (lf 10671546515)) (lf 31339772796951) (lf 1794139) (lf 141304224768221)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697948) (lf 123710025212121) (lf 3211559)) (node (lf 125906229502117) (lf 56630687899719) (lf 7047274597) (lf 3391845))) (node (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 2056403)) (node (node (lf 14563844233) (lf 15302393956) (lf 14563844233) (lf 14563844233)) (lf 1107986125593821334) (lf 53332555702301) (lf 69826438225983)) (node (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 9445746396616225063072) (lf 3359031)) (node (lf 8486322024707295297670) (lf 1794253) (lf 15906726059) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 10470088732) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 663631) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 12080185396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 12617996333166656897046) (lf 852024)) (node (node (lf 981871590655615122) (lf 16912449603) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 139103053652125) (lf 141304291655872)) (node (lf 11208532131) (lf 141300197728433) (lf 13134568226422340206628) (lf 3490125))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 90673421238059478307602444) (lf 6510223377) (lf 1076488969238724782)) (node (node (lf 12147990677) (lf 13893025846) (lf 12147990677) (lf 12147990677)) (lf 11363464594523139899412) (lf 6510288983) (lf 17114816747)) (node (node (lf 6936696433977169445004) (lf 15033172047) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 140202833862815) (lf 3293455)) (node (lf 12148056227) (lf 1613893) (lf 13208337187768711561254) (lf 3211615))) (node (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 14698569875) (lf 679987)) (node (node (lf 14429708439) (lf 125356808634426) (lf 14429708439) (lf 14429708439)) (lf 11437260579666835947558) (lf 14832853203) (lf 141304224653533)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 123710025179345) (lf 3244331)) (node (lf 1368103) (lf 44535120453701) (lf 7047274569) (lf 3359079))) (node (node (node (lf 10805715085) (lf 12886310956) (lf 10805715085) (lf 10805715085)) (lf 1369121227842879504) (lf 121510599237829) (lf 1728691)) (node (node (lf 118757323341960) (lf 589891) (lf 118757323341960) (lf 118757323341960)) (lf 1531963) (lf 68725718491165) (lf 1720444884026638398)) (node (lf 123708011454623) (lf 105015911309487) (lf 6778806307) (lf 3522875)) (node (lf 11879637129) (lf 1794243) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 12080701492) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 1712335) (lf 1135037413930401964)) (node (node (lf 46732801122323) (lf 117659824472116) (lf 46732801122323) (lf 46732801122323)) (lf 12282388643) (lf 119311441649815) (lf 2056315)) (node (node (lf 51129505521691) (lf 1695816) (lf 51129505521691) (lf 51129505521691)) (lf 68723570810925) (lf 9298167940976811278492) (lf 3252619)) (node (lf 11476983971) (lf 1153027620231151776) (lf 130307766132901) (lf 3375445))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 130304007577765) (lf 114912791199888) (lf 7449976913)) (node (node (lf 14295670933) (lf 125356540198966) (lf 14295670933) (lf 14295670933)) (lf 846776247694688404) (lf 5973385289) (lf 16846119099)) (node (node (lf 8117414155484147122316) (lf 15435874383) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 8265145767599913156766) (lf 3195163)) (node (lf 125906229436579) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 647215) (lf 10469572636) (lf 647215) (lf 647215)) (lf 12819243183) (lf 48933972369477) (lf 2007267)) (node (node (lf 7896026205551422750854) (lf 1572931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841239) (lf 14967070875) (lf 139104127525053)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 123709890896033) (lf 3522861)) (node (lf 11745419427) (lf 99135754527527676485877828) (lf 860233) (lf 3506535))) (node (node (node (lf 11879587985) (lf 13892943916) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 134705007206549) (lf 16980549813)) (node (node (lf 32437673631771) (lf 1597519) (lf 32437673631771) (lf 32437673631771)) (lf 138001394393259) (lf 139103053766869) (lf 9445881521099734106334)) (node (lf 106113677893777) (lf 140200551866527) (lf 15772459235) (lf 3178821)) (node (lf 15637815461) (lf 5436448837) (lf 7315693613) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2480304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24b2281c54107aa12aa027c6b50d5e237425984430a06013c4378313014a2b44569846909da259a027c5030d9e1b4435a86af1236252453288510d6619c4332872914160bd446280b50152005c0f088f505d60bbc0bd815b06da0554036804f02791ca628186cf0da21b34357891b129229942598851123623d450582f5118a05ec0a0840f0ed61ca2375c35704e20e6a281c6af1236252453286b10dd60264052886f0a0623d41a1817b0dce10540a046eb8d5e246c4a48a6509661bac3088729956a25b2375c6af0dd625b42ec8a468dd71abc35a88dd051a1974358891b12922994375872905ea231422184b310a21dac1db8ad108d51e9e07382048ed719c433686650cba16ac2d181b903ea072c177872d81a2005a394c44309661a7c336865d05661d8c3b5872d0e521fbc3d386590d36281c2c685cb076e168c4b646eb9292246c1878313062221bc44585030c2e1baa569c71111e92b4635a86af11ba0a3448d894914ca1a7c336865d0f3e1e9c39687290fde1dac32c8695056e172c2c781a312da18442d24acf83c20baa3c8c3c30b551c861f487210f2105560aa811a954715f42f08aa2959b2aac0e582090b4a16a42068025079127060ba89c09597036417780f501f22b2601089d8958f03641774ac585ea130434d4a618d4e0d6453086c49587177c34a42c98bc2081a15fc2bf0cc60b22560c5970c9a1b12186c679061a113c0aa8116956313fc55847a990161ea255fc29d06ca0c1a55ec31f05612aee0c2828507452ae63418ab7864a0a5c16047798e6a1f8c3bc4ab58bb21a5239dc07f00d9029e00180a70e321fdc39d41d183a206f400b4ab387861202558c44f091127ae19e89ea955f0cf43724aad8d2e177c42f4aab8d02072c1e385a89553035c2524aa781aa01b24e5c9cb0ee92a962278480954706e42d24aa1817a121a54fc07f04c201b254ec5730b2d2a6e35086c495330a3418a82b713621b1254bc7f510012a56221849695271ab417c446d89d61c9c15b86510cae1b1c2368a91900228f63fa87a28e4f1d9c3b587270e5220043d38a3c94f309fc53c4a8f86b20b62373c6e70cba1baa546ca8700da04241bc8306950f086c5434a8b84d2082a544c6290c8927ae38689ea8f1b1e341f44a8786ee0c12542c37900d92a0e0e482c495031a341764a7f85ea1a5a53ec5cb0d290df61be837f00d929ee299868b0e05276614f89d894f306d41024a77897a1a6253ac21f061529ce05c85150cfa11342424a2f86ce28ba538c5290de9294e0a68a5294df172c34b4a53860e0c2c0a88a5294db09e40364a6b8cb61b92534c6730909299e0bd817d11d9299635886b307f9298e25b869894c31bd452fc9dd0ff529761b9837500d927ce105819704191f5e4f987d694b70d941764a5983ca01b252bc21f0491295615282a3002d294e132806c94a3184c2d24a4b8cfe06ec5254a4f881a102c3704a4d83d20822525c347058129263448702948f12cc34a4a458d42290e30286c49483078400b4a3f8d4e1b1a51ec46d0c9e1b1a51dc5d90d2d28e63f68802946f078414f82ee856b0a2c17a82b4946b0dc4346870094670e941cd83710e2528c61238249082a0152517c36900d91e963e987ed0f49288e0f28a2306da28b633582f09457005c514c1e1053e0ba2513c25f144b05440364a2386da0ba23a1c27d03ca082a395c72b0e85288613e806c943f1f9c3e7c7ff0f9d2876106820b032e075250dc1b70581286614c82c0942f113c2424a15888611aa509c6810b49284614d80ab0585283e3fc8754941b19cc2d44905920a005a505c4b30d3128262e98696940f110c259846a940b114404b4a038fea1f42500c8c9104a005a4ffc70b11d927f6477818912c127ee0c480f893f319fc342895293ef1a2c37f49f593ba1f024f9c80b0fc927c61ac86f493df01841f487310ff21e324f6c3fb0a3d27ae35786e28f8f1f243e349e98a961ff43ff87c293cf113425349e593521f9a4f1c9dd0fc9278614d80b305851f6e3fa87da93bf034417647738e561dca4eec80b101125fe16082c3016625fa4edc57d0bc217024ecc2a1002d275e28a86e893ab203c3d6c7f50f59274e085830a93a3143427e83fc939f1cac3b649cd889a12824e5c80b0ff526be4d7876a939302b4228848493871a0c41788f9017e02ec05580170b0216a44e185a4938f13d436349c5834608324e1c40d079127060c3806c937f1fbc32c49bd818a0b1a4ddc019000526e627186c2936f1a1405f82c8936b0c7c4d9c1ad056126c64c68800935f1ca43d349ad851a0aca4d5c251049a066411849a98ffe1ff24d3c4570cf1269640587d69347202c3b7412981b2248a093c129024e012c08080ff1343000c030871b0ff21cc24cfc0030e3f1c7c38e499d8b2e266e3b489998fda1f4a4cbc28b0565265627f851107f91e863ff87a0870b018c03283849327000c1f4871d0fe61e3a4c8c33d0dc5263e1fd8520931b1c9c3b3498b8d4e1b123b2c7ff0ec9262639787f70ec1261e19983010499261635b86b907f9260e0c0817100d926062e781e9125125fe0db81c7002d25f60cc822d0a4f0fe400b45038a06145c1fe44e589ca149c2a5497b92f612dc260892292f7255c25c892492f3252c25b894c92ef174c46049758ba6258a4b9c2c1058602ac05d81b7002d) (ReplayFast.packedGroup 6 0x1db43fd880b0ede16bc39c8b43095a12fc25e892d11c620bc47c882d11ee248c49281890abe22cc17a828b157a0acc0d581a50132027c00180f50e36032c3fc82d905b61d3c1af81dc8abf1a3c2af4b438e721a542e5831f0c061b2c3fd880b10121a6434a82f50bb2177c493892d123e20bc45988f9124615f4350869303d22cbc2e083570f37188c3794739891a12cc34c8695156a0bd42e585df124e247c41788b311f215f40f4869107a6171226bc4d709aa12821f1c6a10c52174c37886f30c8a191c0a5807304e6018439c877b0f7e1e6c29683e3087111961b7836d00d90abe157846516862d12510c28514412d164ba818906e22aec1d1827d148215442a78b4494831a343828703084a19c42f882eb03d218da4bacb3d12e90e0e3468049008e27641c082ed05d60344520438187020e0c036497592ea1a525a1c70f16862cf434a4b439052239c470868d0b9617642e988ef11e215f40f48b2f0df617022afc1e91595119615784650e1e2d02232c2af08ca2d0c5a482330d820aa42af4b49963a22b25a1c465055e12fc11986c10552238c2afc5590abe2924142804915760e9407d836b02660d4a524c4070fa3107c21f4465855e08cc5a0818908ca0a1413e8b43168a153c5a387d1163a22da3e8c23308b61b041548a5d073e292428684fd16921a6417a87d096931c1431783fd116223e417a872894931c141a9898f0d76292431b4b47958620ba5a2c56d084614dc036803d007603e25a1c4ad096615b421185330a6e20fc0364b41915a2cfe17a8699167b12fc47144658d820aa40c483a3074a0dac1a981350e0e119421188b70ada0bd459dc4ad0d311c1e02480848e0b1c1c332870488cb0e8c1d2836b06e60dd41a9806d026611924c7c3f1131d119601e803b01e10abe23282af15f92ce655a88ee95fb2cdc4bac5df11c511b62e98694855f1b0422d823312ea138c23284bd063e11b40d18afd14fa16b41db86030d9620043fa87a308de0abc34c4b37897a1a522d6c5ad0cbe169a57ec1ad097a2bf434a446d88ca12f42368b358d2a2cc62ec8afd8bbe249a4bbc443093111b623284bd0d320bd42368b2c8fa325dc34a446d88ca1b0422d851d02f608cc4ba8b3306e21a343e8846d0cbe19d42c082ed05d600f406c80d1002e02d457e85ad03f605ec05a8b3095fb009459847d18d82116c1198975166612f428e8afd05da0bac01e80d1032e1f4257ec6750cc61a5457e85cb007a168c01889d896670fb41fb851895fb0bc401f89d9016a008c078446d897a1b0422d823312ea11b42058afc88db0c7c25e869905ea1b0422d851d02f608cc4ba851907f60fdc1f986b909aa2bf41db846d01322ccc53e85a49667116c331865b165a0dc417682eb0e1200f406c80d101aa09ac036863703d6005c0218b31899a03ea596c6950bbe22ca57eca7d0b4d25d6208861f07f61462291ca2305e203c401f81e900922504036412d86e205ec06a82f10a4603c40fb812d0735192e218864a8fa3072c00b446588ca23b229ec57d0b7d148e0b080f50a7a133228ec52307de1472232c4e3165a0bd445e83710d1a0c7c30186cb10021fd43e888070efa1db44ba8961035a176434a859b15fa119415b49759272210c4868b2f12ea2cae5958694965f17840f4857d05e2171406c83d2965b1a64595c4bf12492ca654b82b2964f20940364af78c062bda54bc767152e1b1a592c5f3045910ee0268b23002e01140e18085048e10ec11183fc964706d410f82469643087c0d04b1f851a0c5415b4b1d85ea1a6258dc6a10de92c66026817902811e0e3f987828f030bd4456474782d21e043fc8746962f032c24c4b158d12161433c4b13895a1a52229c4a70952114c2a04b1188260152587c6a7161b13c436347958f2a0fa2585c66909012c2628a8484960f13fc2704a2585de0bb41348a24960b0ba417681f30cb60b12581c315147d2c0634282c50cee121a245c33b057d120e241866109152bfe05a80a9002d2bf632886550d922bee3e9859695f313ac2344adf8d062b7a55ec28b157926b618a89ac95ef1b2457aca9108d1299636289e50c9516de1e785b694730a0c13d806c931309dc4c480608fa728e43e9497f86720b02281c5fd0d89013e357804f12aa2b9c368850310a2246c4bf45038d5e22a449685df14ca140c4af8ad389721a52532c6af125a2b9c34c84c115a6259a4cacae70d9a1abc4a486b11236013c4aa899514ca2144337866d0cba0f0c2d58489005a02b40dc801695e71cc4030497f8ce219744bf4ae78d5e246c4a48a65009e255447a892d0d622654573896715e313045614aef8ae616ca573c18915cd2bb619e8aeb817e0b0a4cdc99b056d2ba606282c295cf19bc32e84cb0ade1014240404f8d5e013c47a415982b2046a572c0d3012d08be12d822e92e707a4175404f809e0cf4338865d0d5e246c428897295c7173c34a4ae1897e1ca256fc1c905812b7620785aa95b7177456c40db81b60bba56cc4bf0d291e3e3c783e895af03642534ad58776176c2cd41558122055250ac3bb14292b4606c82ec8ed717842d247298bbe1a72027c6af009e22a2367c5d70d35013e357804f12be1b3c281c6af1292214448d86b30ce219bc33282f5118a23d406c8a2305de0bb40f4836f00da061402480f90992140a367c699097e)) (q (ReplayFast.packedGroup 6 0xba2000c87f103621f440c835706e20d94232888b10ea01bc350828d062a2c0c3fd880b0eea202454982fb0de62c6c2f38257028e134403087310ff21cfc3aa81070002085a095c0f3025604c413f834e81bb1a4c06e82ec8aa319c438144d989b21354381437994821c0c0f2867105d50d3e360845b169214740d5834f0746156c2a982a908b60de428c84bf096612a647c89230d26157c06c83d50951146634a8ab50bbe0f8c49388f914f50d3e154845b0d8206ac1bc8b49069e11921bcc00d007a001401d80c901e10d3e1b285a706e21b0422d81ab1692263c28e804914aa201c3be876d04620a341a78695095a12fc2598129825203e21a7c5df0cad08c60aa88ca82fb055449641318462138c079812b10b60c840528519026220a447086c108b62d2428e8279050227043fe89d9008e05f2118c4e301e604ac42d8321014a1464098882911c21b0422d8b490a3a08c44e0818703ca1ff417889d901ce070c102423189c603cc095885b0642029428c813110522384360845b1692263c15483790ffa0a7414f89d9069e070c023820503ca0b8411880f1004e091a1bcc0f3026201240bec37902f91466346869311ea23ac35084430966143657a86c686f312b425980f901b223aa098c13104be0d5c095885b014a0c8441488df11c2209c360845b1692263c28e80f3013e0a041c0806d11ea0de40ad86a1118e295414687fb100e202c3be877510121db417c82fb0de62c7c080862b0bce18a40c988f1042e1a440f4875705de1fcc4ec871d137504c609888c70d4e0a34360812b05520d3c1ab885b014a0c8441488df104e116c5a480f3013e138c286838111ea2c0c3fd880710161df43ba88090eda0be417d86f3163e083c0c985e704ae04040d1821714621d5c00c899e8a1b012459e8ab511de071453e820c82630d5c095885b064220a4360845b169203cc271829d06f60ddc1bc88f500da1a8436387fb10162024379882911c2012431488f10d2207a410282ef036a070c396412b81e61464095827f026113f606c84a2826f233c5934131867e060c1cd833f0306138c1ab83a50aba156c21d828d0d4e0c5458187fb10161dd417d82f901fa083c09b804d026203ec07a803b01b2119449a891f09662b0a09bc6a7026e093412380990bee068c54c443b86ca233c4128a9708c904ae07984fd0256146447388e113a220a407984e306ae097c4c1828107021f8c47a88c70d4210ec52f8b0282571464079812b09fb2cf40bec82911ce23842368ab5150904ae0be88e711c2274441484e306ae04ac19981350266231c3538b030ff6202c404843b11ea0e041c187070ab203ea21dc82911ce238437986230c5223c434881e90b0617241e984c9159504ae1ab817d11ce23844e8882909fa1434271843b118e0a34353831516061fec405877505f2083c09588f50d1a0e044c2804d0e0e09342ae85510bd21bfa095c4e309fa2384473882913a210ec4638b030ff6202c40486a706ae05f409586f30c1a17a42f5862911de23c455a869103d217242568acb07a510ee0be829d0d7a088c3f189d3087504ae35088e711c2274441484e30256231c146831516061fec405877510120bec17c86f301fa083c311824d049204c402881b513b2005c06880970ce619bc2fa4a33947623ba28cc51904fe146419f80f308b61b040d58a328a331b0422d8519166603cc41488ed097a11b4478869103d22d0413c828100da05b406a82ef13b202d402380f0968307a455a88ef038a0b223f1c333053a1f8a597c21f002d2a1647888ef14f71a4459747e3951a19943fe8377150903ce04f80f310f612fc3f147798bba1a6a2d3c321062a21622c7c117060d03ce07984619166055625f8ac281e71b0422d8b4103562d5c27182f505162c7425684bf123e23e43bc88cb0d4e0c545818b4d0ff6201c28684fd067e2744405877d0fde1db434b89ad0562172c04c8461034619642b8858f124e18342d383c900a2009409b815501e51de625f84b312460a2c17a86c108b606ac271877910be2ca434f86a114f624b23bcc327097e23e4417891f16b609ec1418a2f0ef12d6e25f891f11f2274441782f50256183451d89268257274411186bd049a0ccc0954b578e8a2d5c5acc2f516592d5e3a286988e5f1cbc03043d78a920f5c24a4745897e12f4492416980c205a4397c72f0fee1d125aac68f13b529ee387836b14f52d4e032806307152d46317870096530c840528b28969f108c20f856c969b2c0c403877d0eda2ab405289ac8947128c33484a894ab138c5818a5511ba0c845a5c6a10d8d2d261f583f30a412bfe06580f48fc72c74439477980da0424181821f04762bfc09b47358ef20182184c7e30e690c0e184867106052d1625e84b312ad14661f583f30a31295646489d110b1166608e8520825701440958a550615118e32984630b312d0e06984a4952f01343834a59838a15f42d3476f813203d232bc8f9105e172c10589f3041a26040d1876f124d0aae32b82ab08d11dbe0e582b7002e02643b747fd85da0bac06a8a588edf034407847398d422a5a157c36506a506ae0bd81890a39027e157831f09c6180c36587fb0ffa202c3ff88090fce027c1f18695096606aa1f1c5d30bbe24a20d5c603097e12f4496882d123a0f8c494409f863e180c36588070efa) (q (ReplayFast.packedGroup 6 0x23fc00b43f787ee005a1d8c3b1002d0ece1d9801687db0fb400b43af875e005a1dac3b5002d1c963bd87248eb71dec3ad473d8ef61cf21f4c7bd07d101863de806080071ef400147878f7a1eea3a8c7f30ea11e163f9878688971fe4225477d8ff21e320e8c7f903a11dde3fc87e08e9b1fdc3a647758fee1e123afc77d0ebd19663ff865888071f24201476d8f921ec23b3c7ed0fd51cde3f687dc8e671fb43c544d39016134a32cc7f10cb115ee3e5857a89a71ed4269444b8f3a112a201c79708050fa63c983e880c31cdc03047238e660182001c72300051c963928002824f0c5c09343d7896a0f5a3abc00b15991d5614e8a8c80d701ac529474b896e1a523a0c5e114b11cfe2278b068e6b173c54e4731853a2a1a396c28f151d076e2ee8980806f00dc0ed41dd806e0772225c3ab089515ee1d6857a87830e9c1e0452d883614b21dfc3a7077d0f4601c83d08873105c21c40cd806a033238fc425153d1c6e33e8ab08c770a6452546398d0a27821e4c3af079110f620f843c81bf00f406f4637884a18da0f7c03f03dd17ae5a289788a83108c2a04459876611621e5c3af0795169e21286388b17109431d45438846150a29fc4230a7d0f4e1d883d287ab0ec41ea44a984ce2c92155c423083e162a04fc9750002027c2f582ab0e3612fc2d3872d10be13d425984bf095a1d1438e892d0d421b1c3fd880b101212a447c871f124512a61ab8b1b0a4a159c20f84a88e5b0bd445943838c5215cc2da42ab8e361cb427a80a50706169c5ac817d0d421b1c40388010efa1fd43b687a305560adc0d186950b961cc21c1c6950b962d641c18b03100e1df43b68b1f03461cc610381e907c50e0e2e588c9119e0e0c2ec820d038a235a396c71b05ea215c55a8869038a1a5423685cb10d607a4103471f89921a4c06c80f901ea2b24176471d86e21c3c1d1471b8d3212b425e84b3155a13d45a688cf11aa234c38d88dd0d421c64144828b11561a4c06c82ed01f20124232471b8e1e14cc2b445eb813e25d419385eb05ea0e6c1b2836706d20dac45b885700da231419084f5014a012435086c7100e20043be87f50eda1e8c09686950556172c4e282b68bd725d419385eb06ca0e6a2f5c09f0bd61a6425f88b30d420a2c38c8aac86130c24030471989ea2ca22f5c975064e1a6425f839b06d624b21b1c73506c5164e333865b0b5510ee0f3826e83a31c6c00140fd808a081204fc975067e08cc00081d105ea0e6c1ab809f0846107c41988fd116e10ec07e893907f3159c0c9c4ad02372b0c48f409f867e0e6c360809f02360bd4230412d897e22ca07ec3150d4e0a3427584bd16061fec403880110161df43fa87750eda1e8c17d82f901fa064c04c813a813f0cfc1cd82f506ca28bc458804d163204b404f80a9016a0fe20e8c00103a2108c20f8699095a12f42c5c567127110fe53b893883a325d419f80010d8210fc1cd836502370db41b78465009a2c6409e80a9016a046c1f783fb07ee26ac00b861903a2091c0cf855f809229e221fc975067e10fc1cd45538442092221fc975000210fa22ec77d0eed10fe2c98a5d0aa60d5c19f83a50e321c7421f8099027603f40ab838b04ca09240d181c50e3e0a34353831505f6157c158443f867e154c2c98a5d074a1c6438e86c10bd6014c22e806d02be055c0ad813b087e2cec07c445d84ca09240d181c50e3e0a3435389ad15321a643b18767097e202c3fa87ef10021a5c581845d0cb2162c493471f9476235a38ec6c10bd6014c122871d00da057c0ab815b027610fc10680f90b961a76256869c887f03bc21f85668e3b09a453782068bd704f40a085eb02ae02341c5811b04ca0fbc1fd83f7048e074430c47198d821c4a32bc5450e2517ae09e824d02ae09941c545938aa60d5c19f806500c6013458c838b027a026407e8a770b261c3c1d24593917a235414586a7062a26b417d855f8ec6157640587748aa70cfc3608a2f009a2c6404f813d015202d44c383f98e0e2c8c0e28409002e0fe430c452380fe289a28ec5810341146632a8596832713ac58f8af908de2cdc0c984470b26007c0d9c00303661c643fb874a869f172c58943018bae1a52157c80b137d06ae47181318bbe1a5a096c333009a2c6412680a9016a2cba095c6bd0609041e11081a081e7041c001871f0e81027e199813d0602091a000c45b0d82027c079812b10ee21e440d887f00021474096813103560d3c2ad828504fa0abc03689d901aa0e6602380f8869f027c079812b10ee000409681310d82116c15481ab073e0d4c14e809f01e604ac43b812d02620abe43b887f10360a1415787fc826321fc40d828508c904b600086c108b6147443f881b055204b42ae85610ab60abc09884650ffa0e6c14e8352855f1a443498889110612cc236413180921c1c07d8413004e0162096c00108b61b0415481ab07460abc1d24001869e04b41cc84e3023a000443f881b10f20a1413e813100da02a405a80d5145504b61a784e3023a000443f881b08b61b040d5839b026604b42ad80f501b2220c2598518825b0d3c271811d00021b0422d81ab073604cc43f881b10f2221425e871308da1a341c1812d0a4603ec06c84cc869f138c08e800108b61b040d583a3073e04cc43c881b10fe1b0422d81ab02630a1413e806d01aa03c402381f713b2) (ReplayFast.packedGroup 6 0x14a43d489dd152a0b4c5384b9b935229125ccc28f06b20b722dac5730b9a16d22a3c8030ece1fec4ee85cd0c522a242a386f0972f0a7c0f582ee84130a7c1d8407b840e01ec1044b9587f617cc1858091022d2c36301806a945b0c8447948fd8d422c3206dc2a101b523762be81cb03720ec42e242e9945a0ba23efc3cf096a14a43ef864d0ca623f239dc14d0e7521be46e831b10dd09a6132826903412b7620a8adc94331a0c0df8a1897270c5c17d4b91802a2e4222bc457011a13825c8c01300160ff415389d288d711ac3298594971f0bd434d4b8d83ae08124f3c66f09110bc6142827d08ca01b406a82f091a7036434984c713cd04de2ec813711aa1a5426088ca826f231c51d82f51156176409b48258bfa2bec522413783122e3455a882511962b6446884b911a603642268819144603e429a8049026d2e3625688cb1717177434a4b7f89d22dfa0f6c69103d92e2606a80f8829f03ec0a780f6940f0eec5034b878afa05fe33d85a282df05fc0b7806c944f0c7c5138683111d289e187831f0646223c42c81c9144d2d5e0bd83a48aa30dc4346839f073a154438f44d989aa13645ab86fe970b21d430288d694030a6414d8a0093eb1bd44fa854a930326043794aff8bfa2bfa5c1c0b909052e060bd80b901e92dfe35286c696fb057406f4551829e054c2a84b7b8bf21a8c3624b798c56189c4f749e993d21b1a5bbc021005a082237dc6fb04da0e1a5bac5fd0bb629925b9c7c707ae119a577c5cd0c522bba1c1c5cd07052dc605f8b0096df0ce448045518aa20bb25b6c8e10c9a16ca229c4a3094e114c33b815f01b92d765ae85a296cf1aa45b34b6b888612525b4c44d09012d9e35589ee96cb02dc1614b638ca616ca5b0c7e50c912d7e2c18678886f13fc242442d886e10b25aec03107912d6e3eb864896b31acc27f86e48faf1f5c2d94b5786e618da3efc5b30fbe1f6c3b6880f092a193c5644b4d82fe2d1614283a48ecb110c23484950f421eaa16dc76505b52d0605980c714012cf619e8ade9677102c2d64b33838e06dc5004b1f858a2c0414d8299163d2cbe2be85c49653177c4654b278cee1212592c1c9057d2c7e1e383ae960f098c5834b19854a042c1834b07833e08b257fc90d0b29296e14e8a5a954f121401783ca83db119417582ed03da2a9a57cc29f05420eba57ac68b099614cc4e64ae58676216256ac6f113c61912566ca9b13cb27943234acb9332200c3624ac98a521bc2558c6c513ca191254cc33915312abe42a833f10e12a760e98792818321ac0608a9c953f217c060878c953b21ac05787b095330e7c1d2828314b92a5e06080af0fb9271e353831b138d15d62ba8594951f107420c85710afa16cc49f4a8d8d2216140f585c0944f0b0415f829b0532289a4bfc683039e25fa543c31511212a161ac86f29503189c3794a7b86e22a02429c33b0672214a534c29b0f91243e1d583a708cd211649d890f108a27ba52cc67f155d29562c085aa94a71a0c4b54a4b8a4a1bd23f6c9310fd9290619e88c694570d841af8af2944f030450049ff867a0d2442d49e1852a0b0a4ecc9d90e1a1c444b349d993fe23d24eac417083a19224e9c3b3076a19e24e8c9470e1a2392092c12508d1184e1ab88e0828b184c33d86e88287050c0a286f4938b107420d86f093830eac1d682ae937f1ab41ad862b0de526ee31185c0839b073415f49a186ae0e6a4c3c525130b18a43784983922220324c0c9e30c8d25e6358860b0dd11fb600587ec9163239c458491b8c22182c464c89b119124662f48636922b22dc00a800b00261f22488c7cf0b2d243650f864692131ab453849058d5a2382480c295058123fe2df85c504d6169a47ec6f113aa125247cc2610c6d238631486f291930054009800b0f7522c600a801300161ef244ac5ff15a9222e14c81bb058121e614d80af058510b621689ee8bcf179c001c0030eb2085a3f6c0150fd921763dc852c90a308444d0484f8b52169420683c8908f197433784849087075c57f82da907f18bc2c185f49077197c534483586ca0c9c419c27f073504ae10f812b0029206e40d89389057247c260893890470a2c16c82b30ecb1d943b8481f8d7e138240dc4b71269206625184a50d1e0f5240bc6810afe19e2405c2a505460fda404c0ad15c91ffe208840d09111fbe35f87ef060d1fe614e837b0d760c12042c04501091fd6193827b05061fd23fbc6810b551fd6517806d02120c0a3f9c2a306151fc632e866f090d171e331867709110b6614582d88b87170c33385c68fdf044c1fb47ed80261f723f5c3af09111f8e01580548fc3239c111800b11ce087c11180130f791d5619987548e531304394406b8d4e2a62033c06700d5005e42180168f97213c3e547c990461f223dec8290f791eee40f87ba8fbb20ec48247b5907e1ed23d8c84b0f611e8e40b87a28f3b211c3ce479790a21e5a3c9c81b0f251e36417878c8e7f1acc39f43fd906e0ff23bdc8350ef50ec602083b087a710841e943d588420f523c5c8370f150f4620c83a907a10ff641583fc802b00541fe400b80160ff2009c01307f9005e48680168f97246400b47c99162005a3dec8e1002d1eee44a80168f6b242400b47b1922a005a3d1c85d002d1e7648880168f2f246c00b479390f2005a3c6c8f9002d1e2e48080168ef7)))) (q (q (ReplayFast.packedGroup 6 0x12f449c43f58b960fd429e443f8bb22cda156c43f126a302c34c8125087e24d42218c0b0002239c27e89390c7e13ac0a48a3d055a11a227ec41f084606242b5443f887e0bd445b869309fa036460b84c90cee20ac177443f91ce10fc144828d0516233c45b83650d260bac0f48c32887f049400086a10e32218c09288e7083e108c0bd856b087d04964988c2f126a16d449e8b9f1136049445b82f518121a3c619ca09128130265cf889b116e0bd429e8696824b30bc49a85b5127a1a4c603853d02492e7e41b81c910ff131c5a645b5985e24d422686a111ce108421185d91812226c43f87fb134a277434a8697095a12843478693128222dc3148b9f0b6930266178935186222dc6038c09156930c62ec8a7e985f302c08d4c2d85ea2af2615c5df123d302e2468c0b11cd30a625c846c87eb072447386c107ea0fac3358be712fe187a29ec421084a172c2e9853d12811436221850c984f0f3c24a4c258c0213dc3654c238c061b124dec6851379305e2108423182d049660486948247048c09244fd8842108c27e4c1b816e278240dc81b0d16306a610c4510765307e05d82be95230eec2fe846715221b0a60ec0b709152ba63428ae8983724e42108423095a206c25e89cd12612b463498ad098330cc41614c078842108c2628c06982f03642554b238386009c128487f8d0a21fc60b863914362c8a43fc30f0672291443f4c178d0a18e415f8a1b038e1e2a60ac1c1057d304e2568b4e85af0a3c16b4c118842108c3478c0f898e27325d5c0c50d0a2eaa604c421084612b46044c0d816e2eaa605c4ad169e206a604c4fd10352d3e0c48b4e980f1a4c4e64b4d817e2c7a415c82b169a2c744a081e9116d2fde2e7869697af2fdc3b44b4d923e20ac1804b23818e1e2a53ac931097e247a536c67f143524362e98a7e8fe706e40da861c8f2317fc5ec85cd121904ae1948b4d145e2f5a026c7f30666003c10f804d14da2c8c29181b50f22093c084812a94db0ccc10f804d14da0c0a3f9c333009a087c007800914ea005453687f2980b1da44c6899910022b02601c69103d60baa600ca7f117104ae208813c80a729fc448404d801e002453a833300a6013409549bb83c626ea1bec21f001e002453a833306fa04ac181805314db04243c8c00f16460a04536437d809a0ccc0078b230502148c12f8c0306f91d560de86150f210e263508a7086fb087c007800914ea0ccc09e87f30a260052122c60d1801013610f800f001229d419982a300a6013400a8a2f06fa161c3f986bd02ae1d541c4826904da09142fa4c0382ae01b2600c61500292ffe47088a497fb17f42cd413f8dc610443724057827604fc03b805685af0d6416b49ed87e227b253ac333021e1afc4058a7497f71ad44bc86e90c2224525fcc36706052fde4cc873488d70eec25f846a97eb0a345e342c7837e0b1a534c29914d12d261b3822906091fce35e87f2968711545a142ab96920aaa590cbcb05d606841328386952b14cc264856893770a8c2c281b516411e160eb89ba8c43043c09f44d9809203c21ebc65b0cd62d9212cc6b909b1044e0068112829313ac35086c70ff6277456484af0f52110c2948495100228f423388050f8e0f5c5388259152a052420e80350a96152403887230f0a18a41e8461b8c360fc43104bcd874e2f325cec4af173913661fd84d896f310745bc442d882e10b25cac6bd17292e9e3428ba6963f1a0458f412b854604aa512cbbd144923762f088dc961f0c6c5874a278632289a2a9c60d0aa5044e35f811281fb0a0407e4a898cd62a2256bc69315ad2abe2598a9490131154404406780c6019a06dc69301b5214e4298aae92f319ec4bc4a97818a2a5a41fc6b7107d280614b8a008fc7103c3f143d580820f522a9c1bd0aa52fce32d8667109d2fc605d8bef838e0b125f6c14f01bd2fae111830a97d3183c3714431886217541ef4ba593621b2a5b1c0630092037c07c47ef880a1f42089c113054a004400383fb0fde2e9418544998baa0f3c3d489a516c612625f3c6670cb616925f2c1e90d222cba5f1c365053a0baa07ec1c301f90e461c886e097c32ad44514bdf8bfe09cc3234bdd97ae2d342324b2f8bc22cba544c67705c212aa50fc5ff17b2287c54443d380820f4a06ec46501ba01b21bbc29d03ca0ddc1754bdb8cee12825ecc1ad0bfe1cd25ebc39d073e09f40b747df8baa18a43ef4bd5848217a430f4021801200845bb802f041a16a412e857d03dd2f4e52f890497a316140f185c097372e6c4064bcf87961222219c4330a9916de2e885730b6d2f361dc83bd13252f2e177815b05d50f2601783c88de31a843784bc9804a08124cdc5ff035a266c39a4bc7863e06b415b47d78fae19125e2c451178619dc1624bc3836e071c1d94bc1890e12141db84e30b2a1f4c3654bbf890e121420583ca977b00f401f82ee92231f9c326891080f7081c03d8286959717f45658ba09777081c011820a808b0a0402281c304192b3e14f8ace977319cc2444bb783d20bba5dac60315351f160e5820c8c7f12bc27585290d4220043e2880f0d86152431f8ac894370a6450d4bb386b224225d8c5fd15992ebe27a850c975b1ad414b8331060d2eae19d89e097530d644824ba7890a120405983ae974b09941164ba386ca0e725d0c5fd0e692e7e16888e0973b) (q (ReplayFast.packedGroup 6 0x71c62f820507aa16f41064c639842310a62dc00d18b531860a9854097bb0b140e48bdc98ab02fc07d80f50076011c61080d318a92a9e5538b6898bf03ec0a7807f03192bf657e88e8983f286c50887dd185e307a62eca1b14220aac3de4b658cfe2d9237bc41d08361bda62cc1cb18b1316e22a80d3103131660dc87c898af1ca4471437d86fa0ccc33b866f089e11441d98305087e088c0054157860a055c1854c5585320eba629c58518a30a8c61f4b6796f22d9c37946ab8dee1bd43558b7882af055c08b41cd817607325f5c0d70945269e15289a694af0a940858beb002506ee0dd8a56989f06fc0e987b097b719ac5ed494189fe2502626c0a5132d00ae01583ca980b0a5c6024c4b977e00c42434c41852a30846208c42989312f42364c21808e00ec05f8685058a06dc0e48c21177d310e05f868501ee0b145f8803d036e2f0c1d78486988302ac06880f6982330444764c138bb22582608cc131052310434881e9188623ac25b8c10988323c462088eb188f12dc2364b098cfa2c22620cc13188129360f486910bc223745264c4383d21a4406c8c4301b62e7c51b8a2f07612c2605c8b088a9b1944326854c988b1f7c4a54c4381b2114a502c0d1140904ae27f812a89cb049427289ee98831a4c06c83d508a518fe33f8331058101e634980d901ee03d403c863e987f1ad433e8678987b19dc1048ad6987719ec2d44c39836a081413c828100d930de0db81c7002d30d60e8874f006d30ce0db81c70f7930be0db81c70fb930ae0db81c70f69304e60988f1183312b423647eb87661faa575c04902f203c2525c4410c9e292c25544958246152a1d5c68515d50ea6214854880730ea41d589070a52125201ac0350072126a5f7c65f0b0a2fbc1da4c17815602ec3de4c1383d21a442568c131823304434a4c1383d21a4425680d901b62e5c3de800514fa2972608c8e307a6177459788ee8867059c2194c0b8a522daa604c67d09fe14442388b5f0cf20ff4005801500260ed2054c0b90151301e2a084aa972f1a445cb4c058cfe30625b9c6b50dc502d6221880d10261e843b68b72815302a405a87dc97bb1a1416281c7177d2d7e3588b5e83d716140f54a3987aa234a49ec6630cea07a451c893c977b00bc2d4455186e200fc2a84aa18d022a825ddc1e914ba2cbc10482ee973f07a41744aa1878e2a825c8c1e905e12d4635b8b50970707a4178820a95f72bec3624b77830a05cc0364b4f804a2efa5a6c0d914b52a6606980f694a319ec0e28a509523131c5394a8781ea03ec06b804900d929d6280891e93cb14545c141eb83d617121c0cbbd07021c4a3bfc77f095e12ec491477f929612d44904043808603ea3bac9e50d890f461e887750efd297602381e905d20bbc4ce8b770a4603c251cc5e10ead28be023839901ee148c01682048b930f4c2e44a2d855228b22a8c70d0d5e1542516c8f3150e231a512c8c70626216a40dc3431035288630585aa933b19d40f485c5177608224a4c6b7102d25162f0857d155624f433c49418a2224c2179c37b053a0bca49ec1e904122cba49cc4550cf108261508208926b002c00980150f69064e283844d098a19e40c98b689263004c0058015002d247e1e383c307fa004c00a83ae91cf160433c45ad878618542d6443f8a2610fa467cc05056122de00a878c808300f402084a68aa3154451a403f807a00fc174489b929a143c43248638afa07142d4412b8a2222c208dc11b0255013608d804c906f046c5104245823609121bec11b06f91cee08d873a85e3046c178482b82362e4206ec11b01b9206e08d8bdc88a7046c229416f823605ba3fec11b153107b608d81ec8017046c00540138236004a3fac11b14711e2e08d87f4802b046c00a446582361192291c11b0a450e0608d83808e73046c52e471382361ff231fc11b144916d608d8a2e80db046c036454d933a0ac229ec57d0b4913f6479831f10ed10fe0618425878a120a211ca2d10b5108646e82c8883f12040178484880315f44bc88fe855b1ce41584193890a00bc57c41258a9610042a6411b9856046c4988ad9123d046e09289450236064c38888e68237108408d893511a6304445b89410ba61a5c47382f5055a226a08dc939096e046a0c9c125128a107c2118507032615921fcc29516790fd618e899687d705ec41942ad824a251419e867f14da28443c582ab838e307a092c2ad024a252423686951282176434482ab12790ab6092894911ce12b440d870f169d0aae210842507d5049647386c1083e108c37681250e260624155889b055a24c400083f8855b0aac44d86ed0d820494389891f0bbe1a5434b84b905ea24d460388b685570ab437686c1024a1c4c41b81c9055624c42658b4c8557239c15681c9183a0fd437686c1024a1c4c0c4854508b62c4c15543eb8afa17842df42ad855a226c49e86ed0d82049438988e7083e108c0c483eb126200042b384ad15690fce13f809e87d71bb436081250e260ab444d893d0bb21a5c17a8ab5116e301c49a84b9123d0ab649e883707d62ad425682ad14ea1a1405f80fb008e0f2c5df8b0108a206dc1d942ad91ce1bb4360812503121c4a092c6a111ce0494156889b07e624f421f8939169e304c27e84c909c624d448f844315210fce473845b0d820fcc1f581c9183a0fd4290869509fa) (ReplayFast.packedGroup 6 0x27ca0f5c5f70e6a23c41e981ea847b00b418e867d00d6281c0da80b906a901ae035823d0d0228ca035c23d0cfa23cc34088ef08fe11ec32e865b0cc6281c448802d0132068c17a88ad015a02e43de81b5033228dc43b80e10c0a184c020871500d615a460588c68c2718143fc806b118d095e1ad82f904ae1bca1c3c02d063908f6016823d036a0c7211ec02d047a06e418ec0ad0f7908f643b80b9047a281c448802d034607540cb8199033a066c47785ff0132176453f88ad063a23c40cf8691172e2f2c06c85c904da184c46386fb070e01ac37e8b1511e611d437246138ff22e542d3431d8bb229fc45687350f9a1f5450189dd139e200415b8651051a1b1446388f30ff21ad447a8613060908f65038891047a21dc18e80b910b508f65038891005a06d43de808d011e02c42118a250d6a0c2c11e86e909fe14443f04c8387de0fec30e4c818d6a1b92503c0b318651e963d28a06933b07844ce4027800e009c06f84d898ff18145604bed97da03da5c2c1d3037e0eca3e9c6c70d961a9c5c244b58fa6166a21ac19703360baa215c42b086a12d2310c5010c4129d62438a7509090ea630683a89363071407349ad960626c44d64c7d8372081a63dc4dd0a8531e64b7867f11492fee4b486831149294e5fd8a53114d31de145828d115531d61bd82ea98e70a540e082c0949f293c3088b868be717cc133863693a70ff400989d2907b24cc41e4c71839e0922483c683109d20f6483883d13dd31be4e286a112850a4e1498213152531b60ef81a098d71af46354b5d96ba1692601c67f0692307a5b2c5dd15a51e1633f8a1114361e145b280b718051e1642c87850a2d314e14a8ad0933f1a8428140f381e6267c277878e987f314c61f4c6b8bde0c2a52bc66f0d621acc52b4c3f987e31a615283b0902f1af440b4c67818e1a141624c6580ea04e2631c1ad1049318635f891e889714b422587b698bf01f43e84c5598aa121262dc0c30281315e2288bbe974f107c5d34c558902107c05883ae95d30a5c1978ae8952f0afc1608299152d310e1e380bd090530ee01883ae935f02944d74755889e247c24180bd07661d5400a4a57923e1202021c0bd0085144e289850114ad30e60238bbe982b02ec0e982c49823175c2e7892692e7071c4b94c0b82ae137c1854bbd81b225725dbc691176d274e005801513a52e465de884e90eb2e4443a4c0396660afa5b2c337052e2d925fdc67b0cfe228a5f7c0bb1401278e14786ad13c60b5a528c5e114a12e462e585d30bb2236452888d697071a445c141938d26064a539c68514e52516340894494bb1a4452e4b678d222e42257c4af18150e063468380969b1a4c5a647558d021d5237bc40708121b9a25ac6f716cd02d625a80b496430a7c5904bdd8d0a2f720c9c67d03252eee33a8bee945f001451749458d22251252ec00514b92e462f08bba943f19ec5fd4021839600822e6c5cd143d114e3498452933b003c61c44d58d222e42214c66b13390cd619a8428865b15f426a41bb865a06ea52bc33314ad24f6335893c90c717844314bc5853e300a26cc18509b11d562c087549283141c4a040e78cf6039a179c68d05e52d463448b5083d71a440f54a6d867a29b25b6c33918290f5e19d83d68057103c0154a69852a29a2528c57d14a12b1e024820489cb19ec2724a158d262b1a30ac6150c1a23224d7c4b1132e26bc50a48b78026002c45b49e385f206560ca81dc875b0e9c1d6859493ab27144f189d494af295c35e801295fb046404b4acd81ae03e2510c04901f527a60e4851692e706dc3e549098c5217345d8458f960e0fec35e858e8f2718a45664785838e1e8a31fc443096611a20cfc69112e5045e0e081b7038e1e4a01fc63f007e0a5416082bf0cb6197405b80bb05da0bac183830501aa067c1fb81168c7f0a540688a110cb60bb22f2c9a313ba0b5c3c286f28a2f0a5c31f44e58a2e18443744433888e0aba214c60f044609221d4c57f0b49010602088f482cb02ec0e982be8083010447641638cea0b12097c629134a27745b6411f853602ac16240fd9422005a073c57f144101066088afd115a20a409780bf0d0a011462e830f01ce23cc02088eb01fa121427185290d4202fc25b8b4b13d21fec0b189dd01f60e240238c2106b2280207ec68518ba0c3c05f84ad11c603f41c48359118e0a5c16281c911de17743a540fd901a0c044d488f115361d2c2fb85cb0bba03f447740e795fa04bc3428c5d061e02fc4148045182222b44ff8c05068e231c43b8359051e047c0738437090a23ac27185111162179429486ad104e237c4728909096e205440989f508ba1f1c0b2816717262a4c2a48105042227bc21488e2823f1ab441388df11ca12b426388eb11c614a44848815102611743e38b93152610cc07f81050422085427289ef023e0ea2097cc11115a04bc44849b5936a26c4522453d85ea298a21bc67d089e10da26ac5e118750636456812f85ea315a07ec1c90a7901163428bc480831a1405f84c7089a121c2428c5508160104097851f09aa316c631866b052e0a645ed84a506a20ec406b818d07aa03f42de804480831a142268487057e0b0c31c8a1b038e19ac02083ae94e702fc6108c4308a22f72073c0bf0cfa11345398487090a13fc62a8c6118b6318c335829917b6129402083af01ce))) (q (ReplayFast.packedGroup 6 0x20be597803e8e83237401f469191fe00fa347cb87007d07b60f6803e887710ec01f46898e8200fa31bcaa3007d0b26164803e83cf079c01f45bd8b7a00fa0f1c1e3007d16ee2dd803e8c6b18d401f462f8c5e00fa318c631007d16162c2803e83d307a401f45e38d1200fa2f0c68f007d17162f0803e8b871a4401f45c18b5e18da0f7c5af03dd16fe2e1803e8b17170401f45838b8a00fa2bec5bf007d0f8e2d7858a87ab160c01f422d8afa00fa025c5af0bc500f62d783d480770a2c17a89b3035a2f5a007c67f1321003633f89ea800b2d1c0078005001a00ec00b84c1105d00ee0078005001a1ef4256803b007a27ea01fca07007e229417a88c1045a254451c804b12b508b61f1822c909307dc1744835865621441cf82850b69109605e842483b71a9c0ed4805863e2ed23e2ca7d04151efe35680888e630d0435a88350e622dda3dcc47708fa03ea3d8c365053a0c123d2c34117d10d2e1a584028ebf2ddc0748a228c7f0e941cf82830b69144e14683150561090e289813a83ab090c01481d48a430cac5d1448b808e1f1221ac1e118f910be22684c70909100e33e89d6807f00fc47842598d5a27c20edc319184500fe01f804b809612e4494403f92b600fc4b8868b03b60cf419d840312c61c3c299804b095a062454a856d04b20f542038af50a41012e1f18694807f076c19c8889067a25bc19288d9007e230419d886b061e012c201c92907c60bb62608694809724fc4898849003f0d6430186a7051e2a6c53089cb0ff6201c40280ff020204142ae89dd0ebe14b4549829304ae1edc3dc87bf042a1c943be8309009613dc13a842f0806007c11b425b857e0b0433a8b9084731e9444a41eb852e2b7a0edc1db0c721a1450d87b1038e031c15f41db83d625a456f829b03b507ae0f58950845b2b6449441eb956a12fc49441db989e286451240798472096c116403f852a23c403c88d906ca0c9401f865d0cca2adc4f082ed086a00b404587b0807f23c403c88d9064a0d9414a884b157e0c140ed81e503c207ac32d82ed01a22a1401f41eb864a2adc4f08c73038e02344be41db91e201e446c832506ca0a545f182e90cb60344541803e81830e941cf836f106d01e603c88f112de0cf414a82a918f22a3203cc07912b6030425684b318822542060c0c1100228f434a85d900f2256c4788295055225a45fd8adf03d60cec04c886b03b602fc4a841db89ea18fa060c6a7018207040e4888912d20c6452140c18d4e0304245886b138e254434281da8917307447841db91e2286c5b781da81830a54060848b138e254434280b30589122e14a80c10f62271c633895083b70c3c6118888818323c443580c1091501e614a81db12a2131c05f807883b70a5434980d905de0aa4494890117f6076c56c4901920213244b184ad11e2260c4b88b4d11b2212c14a8ad108ca0d5c34980d9181a21ac525896f067a2a365088a830581292e27583d5161e1fec40089dd147a292c234809909b12406478898312e22d3446c86ad10960a545688465030a1a4c06c82ef00f20e6404c80b701561ec443583d51252065c56b84bf0cc21104480830f067a2ebc4b74a85838e1ec2541cbf1036e1ec2519c0d105422bac1c04a25857e02ec3d849cb85f6272c362416f80a2316a09ec33302de04f2503c3e30d2d274e4bc83c70e36002a2edc5fd0bb616521e0c299036e26f200ec01d07811dae2be876a82b3137c0ac49b5851a1ab4157499988aa034c253498386e2314a4c0c4f1070d058e34283c703a6058c3fb4851874a0e740c285b48bcf1ab417d8a9301fe0404428447b97360e220c8cbbf090e001c23d408984ae006c1ac872d05ae2a4c37980890322179a467c29b01662f7241fc65b161520a641480448ff3065c2e443fd87fa00540058013075e0ecc24047e18cfa10dc24287998cd2274a2a6c8cf0a9a195457d47698cee110458b82ee8e2b1ab454246fd84ca17d237dc6a7055d194618f89b4865f0cbc42d46138d7a318223dc02517d90e1e30183230d950dee3c1879886ab2cc434b430d8d1a31d20a3c35d05f6051c37a42fd86562dca179c2230f1609320b7c33302de086c5fc423d97721fda0f5c295150506762ec8bfc832720fc5a8819905fa0994115406b847a01ac50381a3070e06e40cb81b5033206740cd81eb061a172c44888ef10ee00441878099105202e42658355069a141c35a82f311ea0dec15a82b7115a194432a819311d611ec478849197b211fe3e689dd134a2bbc4c284910d2911ee2e58691178a17241ab86230bfe260c379437b8b961da44cc85ff0b360edc5b488e316ca23aa179c6b50a0e172c38582f30dc222b42fb82b5171e1da44cc859b076e2da447184b911d50c365038387033606740cc81b5032e004411e806b061a23b20f5ca07070e066c0ce8199036a065c008823d00d607ac2a2830d861a02e42a28355069a010434c84b711d611343458c50861b224417a88ad017201041a686bb05e70bcc346837b061907ae5038891070e06e40ce81b5047a01ac1878099034620a447681eb0faa273c15a82b7115a0a3446380b906aa1ad40c988eb037223bc18ecb6511c507ae476889111de21dc41480b906aa0d3428386b514660bd4456819303d61b844ec85d90bfe2f642cb88f10c9a2a345cb8bc50c460d5c4c080e304e2) (q (ReplayFast.packedGroup 6 0x23b2076c4ad184203a63a2894c81bb259406e88a1067a29b4074896501ba228433f80bb01f903a606e88a112ca0cf433f82c3057e0a6c61b40dd92ca293c33e88ed01ba221407483ef07f61acc27f844f149a0bd445e82e512c206b42ec85ff01da18741db86e90b360c3c19588d5051a1f544e782b70d2a0264256843685cb0b9446043c5924a175c07741198d6a0cac2908365157e0e7c13e873a81d3259452780dd11da03a408c8931123e0f14207840512c20f2c61888bc879724942ee898308ea13540f681850e0d046607483b711da221433e86b108e20f5454288bd09aa07a42e18be311aa0a34188847912c22cc40d685ff0b361f544e782b701320f2c08c88ff0542260c239c9e117910f2e33b8473079628840f644798b8607a44608451084111c6238890d11790b961728475936a03ba238c9b5091d03be4bd869481d323b407480ee85cb175c49240e981d22a1c23a84790ebe0b94238883701aa212407842e5924a11e4256846509b20b9416f83011279120614985e688eb10944a0867d090e02b405e80170b0e0a7c33c847506da119417289bb08ff012407c447594520354070883708e30e6c36d83a2884b19dc334847108ea0f2c07d804907d7119438943cb8cd219dc4dd818506da1c4a077c8ed01de2a1445e867d01da11344bd833595862492076c481091203b405680bd0172039421e8059002e28a44fd846481df23b4442867d01de19cc3348451089a0cd41f68425124a0d2e2ef8b12866b255c1f8833512c217641a588bd03c22b3c5f1837106da23544b385a70d5a12442e4434b92f62e3a03ac1e1159e0bc41b6846513e626ec03a807d0e0d05164dd80f881df19f41548481091212b407280ad01de02f41f683351662051450e8b8f106e22f41b78a28866b18440dc8a54828b172c025890115d503a633e866f0cca1ac44a089310902122425680e5015a02f41f68a37163a22f206ec8ed12ca293c33e834104fe03744a081450cda19c433786b30d6a24c430b80e90912120459180ad01de0fb453c89f3036a078c2d5804a81d309fc207824d04a226ac0da89e100d209944e480ad07360fac0748afc828b23b406e8941068219f437286e9028a276430b8931089e0cd40e181b5002e02b45e74335868205144b085d9066a29fc45e4335889e19f41a086e90c2e17dc0a2827f0e622354356834b0e3602b405e8335002d0d2e4b083b7069607a4102804707950d2e2ec89b50ae6255c23f8594866b0784103804b043b161408cc5c3053e19e206ec8ed04fe0d0433e86b10f4a276406e8223066a1ec40e28a831179037630786b10696219c33e83410dd20fec13f88d5051a0c4c57a82f5117a037410e883308ca0dbc0248119133a1ee44d88a05041a081402581e8940b068c0e182b7002e02641508a04843b09fc4dd8185043a092412681c3162126d601e88d281bb2bd417a88bd0ec6277406e893f1512123e4bd846c81bb1d8c4ee89a515ea0bd445e896116621a5406e8a890ae62bbc4ab848f1369037630783410cfa170c06e81c3036a005c22882a111fd03760f484ad04fe0924102821d12f601240238c3d01b92bd65048697127e304a576c33708052bae5c788bc9547032c24c43078b6a0c1a54ac32b10a1297623283a2949f29745274393872620dc546c0d505d12a265a680d911aa00f43568905130a0d5c2928ad115120ba252ec94d0e8a11b2527c94d149e2974543c8bd150b0bd45264a8385ea28ec4b04a5d91ba29465988b2a949f23b452682f5117a07b42e181e900920bbc44a80d90b8a255c4b08b651249293634b85df1249292e06a806c9487079c0364a3d817e10ba51cc32111f901fe03f806c944b18fc42881730fe9281e151822518d927ee142870682af004410f804d02ad186e119861a93e319f457640c1889a178433c4005800a030240dc005103520d600288348e630014398475f800a1d7a31fc0050c7d04f6002813c85e7001417949eb800a2e124f0c00518752146002885087e700141f949db800a31523aac0050ea9275e0028ba686fb00141be4045800a01123f5c0050fd524a6002892889ab001426a49bb800a2dda4d9c005150d2256002889491130014444411b800a046a43fc00510fd20de00288368e77001439d42f1800a0bc24c8c0051785037600280dc9307001457c47fd800a1ff20f6c00503d925f60028b1e9017001440547f5800a1fd21d7c005075d0ed600283b487ef00141fb4527800a149a1d9c00507651e2e002878a87db00141f64819800a206204fc005013d119600284648a4700142914739800a1ce2389c0050e251c7e002871e8b6b00142da406d800a01b2367c4b90d9d179e18b85e692e330f406c839891f3078c2df47f98d262b5c06c84c9180d16be2d788f88be716bc2f9403f8ff200fa3b5c76b007d064e0c9803e923316bc48c496f949e00fa4b4cc3f007d258e5aa803e8bcb179401f495b97a200fa4a8cbb7007d067e0cf803e928b2f9401f493f94a200fa196c32d007d24f6604803e92532eec01f4913949a00fa480cb97007d23fe5af803e89ab135401f48f193b600fa46ec93d007d10a6214803e91b32e7c01f48c1928a00fa431c863007d229652e803e912b2e0c01f488996ce00fa2e4c5c9007d1086210803e8803100401f486b8b5e2ffa425c9bb007d) (ReplayFast.packedGroup 6 0x14262b0801689f313e400b41898312005a262c4c5002d132626480168a0f155c00b45058ab2005a265c563002d12ee2aa8016892314d400b448f8a6e005a22fc531002d114e29980168873141400b44358a16005a1ebc509002d06060c08016878b143c00b437d8a9e005a1bdc55b002d0de6265801686cb141c00b43358e16005a189c70f002d060e0c18016861b1c4400b42e588222cea140c277123909e600a801300161dea13bc8e50bbe2bc400b80370d2e1a5417a84ad097222d4499818903d225c450a42358d0207143b541f98836107420b86a115a904662b985d104f102863298278806f282401b894705ea22d4472868d06e202841bc891d055a005c0c48537106e1c72050c8e5006e251c17a88b50ba61c3c00b874b126626d448e892f097611b201bc1f90af2193405089c510221cdc50482f511ca00dc4a18711002e0ab448e40a1941207e42bc864d05ea02844a18c6f10221cdc01bc05f00b6106c20e8419082e174c56a89d50b72180c01b82770e9a1d82050c8e505ea22d40fc85730af2193432a88fb07ce0f8402f88310836107420c84170d82206c08c8861119a0c4c2e98ad5138a275440a8811139e1cdc2dc80370e9e1ddc3048235056e028404d8c3483f307e449d85cf04f21f643e78bd910fa1f6c407841b083a106420b8a090fae0bd42fe88b511ca250c3988341119a15444a386ad130907e647285d304f21f6c407841b050224741568017031207e44a38c6f130a1c4441a86ad11990ab6260846c83f30ab40c4868d0e3a07e4178428185020ab648688b48503174c13c87db101e107420c8417050209c45ad428191f60f8402e805b1062106c21a848b0ef603441508a2314f626ec4a38c6f130a1aac3568357119a0cac1cd4279883210742d9424f809a0df44ed424386b217920b1c327144903a6140827900d9005e00b8334803f26ec0f287a71445005e00b88a1003e23b45b680bf01d1005e5268745129a0bd445e8017136a25ea00bc4ad12f607a42e180d901b628dc1748a2f002d04d613f8339073903de085824281130a3418a86a7160626b415687fb134615744ee808881df1a0c3b540ed8446183412740dd8b862f8a020c299036e0b12019c3ff077e0dec21c401f81de228400f80bf129a0554492401f910a037401989610c0a007a019c0ef11420374360868303920b141728047124a123c34181c9058a19dc15f83c702c6122401987ff0c3e04d44f6401f81de228400f80dd01ee01042718ab5095a03b407d8a6710ce13d44a680fd8d0a011424240f781de228447685d901fa22f434a880114061fec06e84ad01da03dc07d814f137620dc18685730e6a16540d183b7057e2c04192894d11aa117c14786fa861b079c0768205186e034c4bd40ed81da011c1724143830a2882020c6cb01b9007e00f80ef1142221406e830f06320c8c46a886711da1aec1b58c1d163230da00fc0ef1142010400f88670676307461b8639129a02dc5928a50803f03bc45080fd01ba259c4428323061a007c4ab8143124a25ec5b289610392047c162867505ca011c5f684cd155611b42e2414392ae03743508452803f0c3407788a112ce03f445e848d0286007c1b28bf1124a0f144a68ad90bba25840e4822d109d0f162638a7286cb221406e832301de228449b890b10820a5c1b2401f81ba03bc4508967110a0c8c24680fd117a24dc48588410b961a542568745003e253446a829714e5050e06e80ef1142259c350888506460c340a186c71002280c24680fd117a010449b890b10820f144b086050e6a068c55b8364878b221406e832301de228407e88bd0082259c49b890b1082072455c8365803e2352186c0ef11421a144a6849101de22843418c128287037427184f5147a253207ec8ed01de228414a80dd01fa034406a83c502861a7c35386a111aa259c1b28325061a163c3d8414381de228407e80d1052a050c1eb8c3705890f5e44280dd078a219c19180fd01b2255c07788a1013202fc4a685eb09ea110c57b414381de228407e80d90d0a050a1e2c0ef114203f406c833b18362eac0a1c6830bd62ad44b040fd81de228444280dd01fa0c6419188d510ce0f5c52d40fd81de228414a8a7b12ce0f143418c0d01fa219c286835706ca119446a806f09b2037407788a10d42221449b890b1082026405580bf002e25340c7890109ea271c3fd880713ba1cac379862d024e050c397816a8a1b03bc45080dd052a29ec4b383c50d06303443386a118a6255c2868453813202fc4a685eb08a5143607784d911410f164b080ef11420f1428684d9852a288c26c89bb08ca2c14078450d81de22842e780bf129a12463a28694878b03bc450829512a103be44280dd063e2a1445e80ef12ce010424883c512c2291429088070b8623644e78a5b08ca235426c809917e90f1654280ef0789114e27a850c878b22f42488889124a22f4248803d0bae0f145898452892303641e284908a430c7c2e7857318c5124606c8957124a0f4c5b2894512c103be54288bd01de1244290896107a62512290c49112f62ad2248c0d911b20dc447640ef950a22f4492803d0bae03bc469848f82aa253223ac29d061908ee1168678827b1e2c3fa823b021204f2238c32109ea1b2a1e5c31513150b9614c829b002d057e0af839e81fb0a5460a40dd81ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c0ad4441887213e448a436d885e27245f64317888612c4234427985ea0db44564083810609e2006c00d062d107600685e681e70034079441b801a264a1b1c00d06c505a60068168883300344c44417801a2f32207c00d14550fae00689ee87d300341f443e5801a1c821efc00d0ef90c260068794856f003418442b5801a2bca030c00d00c1056e006878e82a700343914127801a049a041c3eb07be020c0a9815b048722740aa889682b70d0c0ad81a302a6265435a869f0cca19b415b83e51242217c45988cb014a0bd415a8a7f121a1d8c2e5824287cb177c56c8c00856f056c0e581b9056e0fb21b6c94503d2036c1e942b7932a0c3c0ad81a302a61abc35886b50d3e199433882b7051a08c611888d0856f277c1ab846506da169c15b83e183d223c215bc46d11c212b440a89cf056e02640a143df82a61acc35887ed00260054005827782aa1e32041c3eb02b6072c0dc83ed07be020c0a989950cda0f9444e827702fe103c20289210982177c5c783e084ef17140fa82771242036c62243e587be020c25e83e508032b0c44b43e587be020c25e866d0d321a5417a85cb02fe103c20285df07c9020e186808287d707240ad43df82b61acc1ef81c912350f9e2ea8ad887bf1b540ad859f0d5e1b4c33286b30d621844009800b002a0ec420087bd0d9a0f9c4868c5882b7054c0ad83df113a1acc33d866d1236225c2d285cb15b10f7e13c86b30d6219b433d83df0026005400583af0b5216ac2e586d50d9a0f9c53f891487cf0c040c2800487bf09e433d866d15ba18442d5840507be0bd41f283e708da1daa1f3c153097e0f861f088b887cb22cc1f0c54506010f7e336867b0c2229bc2d243018cca19c41f54281814a22e213cc15302bd09de44e81f9921a22e20afc97511d1056e33d81530ce20b0419e88e90ce219ec160833d12e9054e0a986b10d66247c35786650cda19ec0af817f0b522aac30886d50da61fcc00983b102b610020afc6b10d66247c336867b0b8a057c2d586110da60054005815a82bf072c0dc85c502b60ab41b2415b8d621acc48f89950cde19ec52b848906f2131c05687df0f69054e35886b3123e19bc33d81530912144445b41538cda1ac4359891f02a61fdc05681b90cda1ac4359891f02a61fdc016878c82a71ac43598611116d02861cf83a506de1fd2040c2850092083202fc48f0e09017634181c9023d003648e800d02aa24ba02dc4c117150036006891d0982020434a400d801a250c1f383e507c2017c02e805b0836107420b80a111ca0c4c4a386a118de0a040408ad5102222642fb86030bfa1cdc342887d108a2a3c4bf81cf05360a642d583c70ef5028604080a0825f062407a40a1814200344a1812f127617f40fc894708a624cc5b2891c825f020448e828111320f9c1f283e100be017402d81c90d2a12e443f883c8233113455340a1814224cc0408ad3123902864728281113213140c480bf0a5e005c07d843918bd02062ef891c806f14bc040850e801b23940508277006e226419e830d001a04640c4841d0832105c1cf83a506ae09c40978b60810710d4373400d81420c3413b803711320cf4041867f128e2b9c006845304f217a44fb40a184ee00dc44c88e50aae054a041c933010612dc0a9408392660284041415388da09da041c277010612b4180891c810709dc01b889911ca0cf41868189073e0e9412f841b0832137400b84e306ca020c497806d0966056c3b787648143028418688e4814323940508277006e226433f833d07be1b9463d815302bd0f7e27d84bb02be150a050c0a1123904662e982768143123c19a86af04ee00dc44c867f07ce0f941f0805f00ba016c05087af0e6e046442288e5067a003430582788143105c13b85d7126612e420c80a10f120f7c1db8277126600dc44c867f083610646138b6b088224bc05f855a8143106c3d489a50142309a2adc71b090e14d41bc4277923a09dc44c85610ab6251c357891d04ee226433f85630aca1b9457883648acb156c4e845638ab627441f3805b00be0f841f2805d123a24bc56d88450ab6251c3578277113219fc371860b15e209e22adc91d04ee22642ad8561867a23922adc91d0ab6158413b88990532158a2b0c91d0ac209dc44c867f058115862ad85611239158e2ee8277113219fc1f383e507c2017c02e805b15b21a545b2892f095a130441e844d06ca275a2b0c5dd034609dc44c841b083a105c0e0887d0bfe2b5448886448ab70f9c1f283e100be017402d8845123a09dc44c867f03921dac2fb82771132106c20e84170bbe2b54356851711990fe619e822d0cfe2b7c59285c514da0fe4335829b0042149c34842798dca04fc27d827889bb0cf452c850d0a5e137435886f704f115661b286e48aaf12b419e867f07ce0f941f0805f00ba016c25b84bd107a24bc05f89f11422113415f848703362782240c1890a190c5e18b84808aab0d644f145518d4e272a12bc6ad04ad051e35681468a9f0c7c6314545830a27ea2a0c365113513362a284cc8a3f151428f451b8a8a146a29fc5450e2d10f62a2843c8a6f15142a045358a8a14fa00bc56d002d14ce2b380168a6315ac00b452f8ad2005a287c565002d14362b78016830f061c00b418b8316005a0b8c171002d05d60ba801682ef05dc00b450b8a5e005a27dc4fb002d) (q (ReplayFast.packedGroup 6 0x12bc1678659016a059c33f80f3001902d622180b507a200720b3c4eb09da24ac4368b65083503ce1fc8b3081471a8435688db086a0c94508401d88d2119c2a4858d07fe0072006c4430a52209c46f8c5d061e052447989ff068e0cc42768877118e1ab41478bb3173a27d440a879f02ce117423480a300190066376801901e61a1433f82158cae00ca079c01914c60bd425b889d0d022f8200cca6305ea12dc00c8400816712dc5614039896e100200cc01900720a6c05982c5039212dc59c829b14c602cc16281c90c720bd429484b709ba0cf40798ab512d503ce1878b1b101a26a447e8a9b10a618144344039802223a42a38c1f0ad20174440830f08f6253a00cc529096e12341c48815101a204c22e89a90eda1f1c01c80350d2a006407988e912a630bc60f8c1d061e23f443240f38b9602fc49480f315562cc2079c0f3057e0b1418782990f961fac2718b4a81e7072408b8973036e1e7435087eb0c0a26e200cc3bf11d2317461980bf061e27fc1a382c5088a21dc14482990d5a0a4c5c982f90f7a041407f8101042a006420e80f307c10efe360833d14da15a405f8b25077e071c3ce85dd0f190e265d98389086a111405f84478ad223a2222cc05118e2ccc1df443591e625cc55b88da883725ac45388f3016e0cec59243e58bbe225a1f0c9f500e301c42a4424d861a09321c7c3e510b90d3e302834e81bb07a406e436992c60f4a111c29b127104461528307022201b2076c223064e1834340857f01da09242d582830fc50d3e0d6854c84bb170c0f488c107c2171423c88dd1796114413080e90e8201ea126c24d02c505f60be892c813b12fc2ee83bb0b2a11ac2cd85750ca615dc00d809d08ce1c9427384f3061105f612e895502fa2b6c4b643018f421f3c233846f088a111c0518463034e106a12ec25d0d0a02fc022817d12da24b42ee8b131895097634280bf023e0b1414c8797125a011c0be896d156a12b426080fb031223d20bec1c902fa255405f897d069e01740e48683017e0b1433a829915561e5a03fc0ab01a2136203bc67d06ca1b8202fc88901a2244a019c8e90066017c4a9833d02c9017e03f805f055a248202fc07f00ee2204019868303922adc46881db08da12b440187670ff6277435386030ba6017c12e89550602109c322862306d200dc39c870486d3114c181c94b09722482180c4ad0901097631489850c8a1494213850e80bf00cc03f85d300ee220434181c9156e23440ed87fb13ba289c301805f12aa1e4c482827106ae0aea02fc07f00ee2204019868303922adc46881db08da12b43fd89a300be0dc439c88b9183e0a3c024812680bf1b04019807f04ba263c02f82bb83120e8a02fc5af00be20da12ec6830676072454b4181830201b203fc9210bbe00cc11686830d2a12b40e485c5109e00be341822d0b8a07242d48025005e122c2b380fb029e097403f416594321a0c50881650fb90ade2da8304856b078c3ee42518632262a109c52f080e005a0b5c4350dc100ce01988d102d623a403cc06706d220dc4284067852e0e741cf883700ce053432e86bd06062adc50d8078839f23440b5c32511d100ce4a785d901de00ca093c357071e0e3407c80fb01960aec5c682dc8067073c187894f0bb201dc44085ff024e23a419e89530d4e076c3fd880113ba280c0b588b9052a067c2b98ba108da16540d181af006609c400f83a280671764532877512120f743118955006628d4037830082d71a9c2ec8ab5095a06241d18271106e299421380170a4a123c12c8954824f073c4a788e906ae0c3c17b807711020cec19e838f10ca254c35381db0ff627740938955120a1bd455a8525095a005c29784070fa20e345a98049028607a415d8204824f076c403872b0ff6157435383570bfe20e448183710e7222e4037828f0aa20be455a80ff020a084c10a8211095a050c15b82b507be02643a484f702d6049a0e7c94f026a23a40b181cf06ea1ce441b818b0749073e0b180771102073c2b4424d88ca062c002423f851e1ab42aa82fb0ea613443c3852c839f2554356835705ee076c55a87fb095a277437a852503120014297801716a629220b1c39d073e05dc41b4135929e1764077c69509822482050c3d30af901de4748339014217dc0e0813504fe01dc1d240a1814223a203bc251049201dc2b240a184fe15b44a9833902c623441ce83a501420c6c0bd886481430d5c11f80ef0ada254c19c816311a21a9c36287fb1002157450181cf00ee1ce42b280a10ad5073e128824d0346073c107894f0a320be22b2c1510ac903be2ec85d3129e0704077456d8cfe15b211fc23f13f2254c2b6c8e90c76151a11fc23f0d0615b22a3c339039a09ee50887dc847f23a419c823f0ffa26ec1b9827b073908fe4a788e902c62344050831b10ca0ce460e817b047e0e92050c9550672058c46886a7133e2ad43fd855d039a028445c828f06b20be410781c1026a09fc5ab8b531461028619c8295014206240c2854703d915be1f783fb0c3115b660f833911d115ae638894e82c7058c474456992a627e419e8c1e8acf08b40e486830b8a1d5c427456584ca01b22b1c3270c7e0e740c585b487c3170c1f0456188ca2b422adc0bf01e9155e05f8685189603ec5a78b0089bb0cec43c44b1810625e42728012877f0cf415f415b877e) (ReplayFast.packedGroup 6 0x67e0a4803f136a06663c68c290f69037614680dc828b00140fa803f028a067c0ea8199000a00fc0f687dc83ab00fc06d8c291295067e0ea8149007e00f44698145000a067c3da81ed8372012a0eac03f000a06660e5804a82cf06241bc80fa828b0014490814902ce1e340e5814482cf00140dc8144829303440568064828b012c01f412994460512032ca23137603c200fc00503e6012423282e8800b001400f803f0252306407c4005800a007c032804903ee2972094c00503ca0194094400580ca007c0028167106e0e34546412981aa0b8c55d806c803f046c00f406580fe05240f281690252019406a80e3106e08342e58ad302920794032807f02d203440f0878d017a01fc0a481e502d2019407180d5106e08342e5819902510196094803f00fe05240f281691376078403280f9073201240fd84650e2607543c680ad12422fcc2598ae3124d0756094819f985200fa094c19f00fe05240f289bb00ca04a40dac0490ac2248a0cfc03f00fe05240f281691376078403285d7036a03e41cc80490ac21ed4056819e836b00fc2eb807f029207940b481e101a203643da80bd033f2b644a541699376050c52580f4829301fc032803f0726081c50a801f040a172c02380490702119438982e90736199c32d866901a2035407182c500da05243608169033e248c44f87b5140e068410c822711060d4c290895914ea05544a5419f807e019450a8393040e172c102804700920e0423287130cce0ba4068801f0736038c32d82c501aa01b403f814902d21b043348ad30f1a225c50381a10432089c1a9887b0a42249c53a8199948e24820b4c95f15a624b20a4c5cb01ca2ef449182ed06190396569892b188e0c32070c68102921faa032c06501c20814106801f05c2172c58980f881c320dc0b9806500fe2e2206ec311133501fe256846d007d0196335806503ee0bc2032c01f05420a7c023878d007e175461487b512e20bb4264403f83d2135401f82050592011c02481ed08ca0a8414f88d90f3a149c3c683f707da03645b28934807f135401f8049040210a40f6403f83d2170c0708065007e0a540cf807f036e071c50a837102d100fe070818500c6019444a85cb00be068c26a80dd03d2170c072819f142a0bbc1ab837101a2075400481b50b0a00fc31185a707e20fec2f485f10a86085411b8199095a03ec04c80b900b21c1c2138239047a2ef425c892a847b17f432287e50fce27743e789a90b2e2b0432686f310dd08e6451896b11ae2c344434237833e170c33e88ff084a0e44374421588b2087434386950efe085436e824c842b12b43bf830d0a5d07560f480e5142a067c1b885c305de0344070806502d200b40ea4209814a08e20eac18501f612b40ccca7d112905d60aa892682d3149c1da85a70b910396070818500c619dc150829f01ca036446c80f106e200b410483f70ff1039614f82a10cea03840c2806503d2170c2e480e506e20b7c2d380f1005a149a072c5c30cea07a42e482a1053e2784070818500ca017c26a88d915760e6c0ea870701ca03ec016852707da169c21e831281cb039426584cd087a101c2e340e1912a172c0f684650cc619dc150829f11b2278406c80e10d2a12b407d802d0f1a12e43da40e181b222542e5818901c21d7c243877f0d29059e102801f0092297203ec4830fde01f407d41498d02072c1e3823c824b061c0ba806c824719a412e81e1079e1da2090c4510765031e119834c816b19f42ac40b387ae0de405c89c90a5e056409d40718d6a150433e86e480730de41b289c8806b055442f401d83120de434280bf008a03ec02088cf008e1e8a00cc53d001b0064006836106b214a425b86ed016600d401c844314c60b341698aaf0f561ea43e08695016a1e8435084eb0cb201c42a58747003902d647988db018e21b201cc035007202cc00c800d06b21bb409080b510b2219414b83aa816b232c5748214806b00e425b8699003200341ac8357096e1bb401a812511e6236c192865700cd00d600682d3059a00641af836106b200d447988db12a60c9409140358a5212dc35084f1006a1f043e189dd13521bc4361863d0d2900d627886a10a5212dc038854902921ea44ee89c1006a125c37884490169052635087fb0d2a1904361412589e21a84294844302922e743cf87c10929048e31c868514360eac14b8b3316820afa090c121064a0cba090cae5118d046e13e89ba818f195c08d40a3845a171455588f907ed023606389d2803312dc34a84b70d3202340d1800d06b2059c33f8019057e2fbc160408d988e00341ac83570a52298c17a82d3024a1d743cf87c102ce006409080a30d6a0a5c5d68517180a0c140cc808d005a0efc3de4121803212dc221878509da152c2a484690246190c3208099024208dc602887482cf0bd41f241258b9614a425b87a913ba2abc24b849b0146193c1e68ac90c4616fc1f286b500320a5c5d68517180a0c140e081b7038e02342938b0680e301c42a540f3845a169205ac62716f210b4092854909de05a2051c88f11a2006405f8639088900661988a40801b311c53182f50072298c17a80b50d420034479892b01462d94529400d891a0f4c00c8a63096e1bb433f800d07f22cd205ac48d07a600642218a6305ea14a425b86ed14e22e7440688130f3e1f043b68695155e))) (q (ReplayFast.packedGroup 6 0x8c45641e98d522a020b2c1f501b103e60b28a11143207a41e383ae811703e404580fa83eb0f5c12741ed806622720f4c681017e2c044f5848683cb0a6416341e1934615744ee87be83ab142c29740858cfa02120e5c63b01b1071e1b286e8838b13240c4844d0aad070e256852e837f0f4c2df41bd837a03620dac0150016004c1d8419f8c060c7c5d28abc833716141da4199838a03620c9c9f303dd061e301864683030364193888e82a70a3c1ac8a92825f094c10b412b864e0362086c1d1081d0426394892281cb12a411582630b1503861a080d880cb0d6403240d585ea001442b40b3898a2732035c023115d014e30385fb0f4217741dd890f060100fe0b881808013014c00486db007e0d1c44881c5025615fc471836509821a042d285cb171d0026471805301061a042ef845b0dc2002453f83471121014e34086df0c161844458844f00d602cc47180bf0bbe014a059c60b0c2222c4227868109120f1c33e8a1711c60de42ef80b3158a2242059c67d01c20b12035c06b0b42122201fc8e3010619f403b86e1098204ac2bf803f0b5605fc2e580b2807f020c33e86e1025615fc4718077098200fc06a819311ea00642ef88eb171e030415c889081ab238c2eb80b3971e0724448403f810619f4370847d08ee04ac2bf88e300ee169401f897d112100fe2e58ac48013002401f88ef01662244471814501660d34456829d0da203942268693136a0352072c8e30bbe2b4c47540b38db21b6c05f80b281c30a6414d87ea816719f40e4805d058a0a64070405786f225f201fc6db0cfa00fc44880570bb220a45898484811b016c4714057807e02fc448403f94760bd4456831d00450026004803f0686238a01fc03f0cfa145400488e30166020c046897909ca225c05c818713a6247c02b844f086e043425687eb163a22cc236821c8167249c33e851501ca02cc44b40e59476031617a80b1800a22ca03ac023117501c62ec812e807f2484004c009026223a40028c0311720bd444e400980120d0c5788070803f2234006c00d113d002633e800911220d2443c8c33152d0026098800906962792004c009016219f4548803911d60bd40728279115a1f7c51988f48013036400487bd15220f4c47580b90552145406282f5115a260c0728083078616040dc8945007e299c1bc8075003e1f8419b8aed021231aa01fc1b90fbe00fc47a407586f201d458486691641039654888eb16ca23ba062c1e10f0100261db83c711de17fc06287cd140626943f4800903ae2a4447585b703d21e02004c3c711de177401280c3001209c433e851502a62c241b680e501f619a429182ea82a7192c1bc4009801211ca062c5dd0bfe04ba046c083080614544bc84e50cfa0314046818700ae247c2d0810d137a0a643f540b382a602ca0cbc1e70409061e28a89d312f219f438d8489096200541d9412f835a166a059c0c50912171c2288991137901c633e811d061a060c03880b2822f18e408b89b68237046c41a40d981b204bc44041698d2e28242e580f281b3036443d4153818a1a141e082bf09ba27820a8c75102a505262c082a30cf1036606c8ac281cb198c59340d98972220c26084ad0bbe1134072887302921a5c17a887110ee233c0c480d88293039443980bf14fe21c206cc0e510e60bd4438855701b225f20a2c2f50261036e32380db0c8904be0aa887a82531a0c12d4123852210ca075c08301a90396002887681b701cc20c40b5861a02d203ac67d00720de41b28335016a0d3405c8b0900ea299c33b815901f631941c040d9837e2a7206ac67b0475034635186250ee9021627f8aa480ff0de4097407594ce0de41eb852e80cb2f4c0ed405f80622f2201fc023070201242608475040a1a3402f85810a3a1a041e7822f0d6e25242f781230b561ebc1db8733086100a6024818701f1008e011869301b228dc00280290f7a01d42568065000a008c01f8075800a008c34980d9146e00a43de88e3008e03e403a8a2f02a207940f4806d055a061a03ac0d915a2236433b803d15ad00a6002802301b607a422a88e3007a00a456b406594fa229201fc8e300530ab42644023800a23aa00fc0fb003e0124036401f83c20a7c1bb82250cce196c33481a1037230e2002c03f000a008c0dc8c110052007c06c80e3000a008c0cd81b9040201d433480eb0cb6312c0328a4715b206d2032c92112962d944a74023800a00a400f80d901a2008c0cc803e8053001401f807f03aa00a406c8693142a036c01e806502520ba451b8677095600b4264837107ee14da014c029010a01fc0ea88370416172c59b408580fe075441b820b000a00fc0f68005010a062407d802d0252034403f81d5106e082c2e58029148e1ed2042c4ad00fe075441b87c480ff00fc60c800503ca01fc01f80d903c203440b4802d033101fe0f289bb00fd00a60a287431376065c07280290fba034403fc07f01f100a60a280e50e8626ec002802d005201940b480d501b220dc036820b010a0b8c55d84cd099503960cb87431376001401f89b5029227840cf81c7039600b401481c300ca059c06a883700da082c04282e305ce109c55d80e5087a0fbc1f884070a6a1704384865d13cd0396072889f12be25642e6888281cb30a444b887b124e24b429085cf01c9065e002819713e620dc0eac36f1519) (q (ReplayFast.packedGroup 6 0xcec00e40af815e007205bc0b70039043e087801c8217042c00e434f8dda14fa1a6c6ed07150d2e376853686931bb41f143478dda169a0bec6ff02f90d16381817c86831c040be433f8e0a05f219cc48f02f90c4e189817c866f18bc0be43158a7605f2172c63302f90b5e1bf817c85a70dd40be42c786e605f215cc53902f90ade31a817c85630dac0be428b86e205f2143c6f902f9096e386817c84a7178c0be424f8d7205f211fc6b702f908f6345817c84571aec0be4003835a000a068c5f901a100c615c8030804f001401341bd88a20b1a026c083009903560de80d482b70e9c0ad40f98d0603e2038c5ff00e1087635086f2842b0c7c1a741eb8cf625ba0f0c451119d073635f89a6806b1a0c01a41bf8d0608720abc2a302ad019e1928066822313ec08841bb864a07aa0d9c685147900e633e8038834b091c0e6419584aa06520bac89105ea07d20b4c65b0cd60b12011c023128a12341e9414188be05f2088c30d0d66296207bc24f003903b60658099104502a6229817c814f029c05440b996622cda054c0a913fa08f40ba894e8153001445f83351145029e5788926813f113c1bc84f90909026e32e815704fe15bc0dd408982820072043cb490221015e05f805680ef140400e404d80ee1844305813c8037225c19c86a1018a12b4145804d063e20143fd8807134615744ee89cf132e026400d89210e3212f4259801d0312026c49180f511960ca4115401b818a0a2c18f8805100e273c15881a50346265c00d80990ff6268c32889270672172c256868101120b940b4845b01321b0447b882d095a0a2450483fb0afe17a4555809f0f1a021c0538725023a1ecc28f84c30312123442181be813f078c1b488f881131a0441d8483188627243f5842f142e169448f83d30bd2282447c404d912e0ce4256809f01122484026898d100202a40c4817b017102a6256833901122484026898d10021d8c4ee855d13461b0406280a91472006400e892304a608ac5c040a984fe0a2c04d88cb02560ba412d829c81370d6439682d7028e095c38a8259092616c411f4089897a0624113404d818a0a2c15881a3132e02642e588f7105a0134465808909c620ec04d81e10ff5026e54d82b70bee284c493404d818a0a2c1588997003623dc41680a9031e013400e809b01da16240d940ed866e0b7a054c12b018a0a2c15881a301da265c04c878d015205ec07b40a9818a0a2c15881a301da1e3415281210256265c04c85cb01520a1c19b8215010216d2143c6810542121445b84f909b60064404892281db172c598868115420f1c50640a981da2cc204fc897061e0c8418a801d119605ec026809f0152248407b878d087e0144310800b05a60a1c5984339818a1a5a19bcc110d2d0cd65988a7e86671a0421c8ab282cb0be417d8217020a059211bc50b046d0cc60f181a080a712fc3d087cf00a50cbe4ad88f90bc20f4a193c125099226ca18ec4c90cc2196c2488aa885ab1fb425f88b6827b0d941bc867d07f9027e000813d013d06a613e839a82df03ec078849d16f9027625987ad0fb625dc2dc82d50d35014e029809c82cb0fa43ac40e194ce0072045c04901162d8a061c27f01c20e92018ca2d0062108a05cca39003900fe05c801c80630f5c026824f02ca276c09080c300a205bc241803f006206a2188c2530039075627d81d482fb0c440be88a905ea1a5c2ef892c8623231400288f486030f5c00e41e58d0607920c1c18300390bce18d8a3e85b30c6c4c5401d803a2ab212dc35706d616d41ca82d90cae032c12d42b78a260f2c2c8869684b70de423f4249861a01da06ac12b0d02295410f82a30c260adc12d8248806b0a64473401d803a2bc442f401d806a219442d80d5003a2152146c0bb008e03ea10ac27f053a06144dd8215032e011c14642f18dda195a132c20f0491097e1368124838f19f40e3420b875e16a20c9c193041508ce4108005104d08062c382210be906a6132825f040103660d480d881cb08cc07242ef8c2a0362175c23319050ba62b180d881db03b406c413d827a03620e6c1cd01b1055e0ab80d881d303a406c40f781ee036211ac23501b10b9e43180d885c71a2406c42e19116036216fc84b01b105be0b780d885a70bcc06c42cf84661f4a083c10701b10b361d480d8858f1d5406c42c1927e036215cc23309f90a862d680d8809b013406c4245848a036214fc55301b1044e119811280f708cc03d429d9066036204fc09f01b10a562af80d8852329e406c428d9462036210cc21901b1016611980588443088406c42898466187a120c24101b10a1e30680d8850708cc30e405180a2036210fc21f01b109fe13f80d884f308cc143424b84960362124c24901b1098e119835084bb08cc1a941c18382036212dc28301b1094e19f80d8849f0ccc06c424d868a0362123c33901b101e61928078837706ec06c423d86f202fc11c823b808a155a11cc1c912f908de264852e81432f54050422f84da1702083c587020d08ae06580d705b220dc4d0422787e6036210ec1c9052e0b1210dc017149214ba0efc0d301e905ce2c381df044e0682034c06902e626ca0d8c4c70361085610d80d8836311345b489c9083e0eba08dc11b152906a60558b6c800706a40d880028403091c06c41fb896e130417a8023116507de1d7848683eb) (ReplayFast.packedGroup 6 0x2dc1e08ae3097a0e94490411d802608f426381b3181e0ae41bb840b04b9003e00b8127001e04ca027caf1112d005e0538013023a016c44b400f824e004c12d804f0cfe003c52c833d14da104415580170c72149c141413f800a0614045413382f6096c1a1839f06be0daa093c013011b0234053411d95c607ec5fb40df9516064a06ec67d0e36171c3cc848880a705e40b6806c807728ec0fd8694802f04fc37182eb0dc9004e00b804f00260c4c002818900760de412483650a1a102429780a901161f4201dc013002e001406f833d014e0c4c08d834307c60624061830f009e014c1d1883706720d14129803b023a07b201dc5ff00760a0406e405380260c4c05380171662014c0f680df067a047656d8896804f00140c4808b0a0a0df40134053858e0dd4189811b01be0cf41a183e30312030c002804f023a0c9411e80a909920c9c1ca825f0426026436e8053105504760c4800501160e742568b8f1172082445940df86260f441ba80de81db2b8444b40df809e0c4c1cf8177067e0d0425d8a6a81a30c4c0ca83bf0741014e06e8336802f004c00280a70026005c029831303122aec1d18837067224ac10d83790239014e0538013002e230c18982b106ea236c1e8828f01a203b4099823d0152091c0c588c3122e2134053804909922d0c093852f01be24ac3b884e300a6254a099c37507e6047449540278316151429880270826016208ecadb12a503b60538013002e0344189837507a20c3c163835711860dbc453811d0053132419380ed00510476461895d07e624ac4d7895281a30c4c1ba83d105a620dc2ec818b058e230c1bf88a7171e12b404580a90239019e11e83ba802f005c0098313014e04cc03380d10312029c2ec801700260c4c1d1839f04e220dc09c8339067e188c0c387e71352070c16740d184fe0aea033c1330626060c15d832304560c4c03385fd0bb209c41428837045e0ce419f83450c46094c0c38775058a03443c887e70d4a227c3e789a916ca2e841c38c25035e13d40ad418384fe0ba2099c5fd0bb20c4c0c1813304e209fc41b8339067e06543118187073e1f9c187833b0f9e26a41288c7f035a223a099c1830745005e09981b50646029c30283fd00260dd40c5828b0626176400b83ef014d0f8e09b888e836b0ff4009837503160a2c18980a70bb217f41f183d1061e005e264823d006e084c00b84e3084e1b2c40187670c8a188c0da817c87c7062c1e8824707c904ce1fe801306ea0b4c163828b0626029c1f183d1023b1324193813302390ff600983750516029c05483ee87f320dc3838027082a01621f7c18b07dd0fce0c583f287cb0f941f9c37901150fbe55a83e7895a022a1f2cb3107ca227c569889687cb089c60043e387a20c4441b837f0316022c1bc83e3112e05540f643e38bb208541ebc2f5018a055445c439d831601d444f808b05ea248c25687788423093c27c844f043e115c08a84e082ef0e7c1ce81770e3d0656189822b06520d1433583d682a30be417d8211032a03fc0a843a183060ca41d042cb84a608fc19b834081bf06241bc855b00c6071406f42c58eea193457f426d958e01b2009c2cb115a0b5c1bc80a711c6177413684b9171e22440f0801284db029c47185dd05ae0de4475823d01522d0c136801385ae30cc009426d82ea1a5a104c1ad041108be054823d04560e541368344823f13d41c340138d0a0de405f811f188205a402282c5187212143388bed01f6004c05483270a1208ba1f0c89106aa0b2c3c0424d838209341e042d791d20da447140138872004a12fc9d9009e02a41ca852f04be0d12136c26d05ae01b2048c09102b214ca1d3c30106f200fc1d340f7854603da192c4fb031208da053c0a711dd0b3e1878247064a0b3a1ebc22b067e0c141a285f304a50f460c58b4486bf0a141ba42eb85d60d7a0e1c69509c6070a1e6c4c5107e02ca1e5c46d078f12e444b41fd862606240248375074620dc13e820303fa0ce419f89190b822f9c11f8344878b132419c8bea878302dc15f43bf867220da1ddc0a906890ed615282a30f7503ce116825301e60a2419b823f0afa0e541e943b18d2e0ea62ef892a874f0e9c0ab43a58d0a12b41d2899118950e9e0158088874b001c62b439988fa0f2200dc01b116506d6337824f047e06d4054823d099212821cac0a9047a05f21c9c0a9047a02ca00ac18906f2155a009c4f906f202fc342800b002a004c1d981f687230dbc10e838b94be2d2a1c4c04906e90dc61b889148703225c1f381ec86ff060c19d83a486ef02fc342804518962dc21bac2d3058e01b211dc0bf04750dce27c844106e30bd4464436f91860bd4453436d8cfa2d621b5c17b07490b2e47182cb03ea12e4561436995b623ba1a5c379007e0c042424107840216ec083430b807e10ba10fc4f9142d055e01f8301090503de07b821f02ae043c18542e5886e0d2a0aec4a702ba0d2a117c2e502f905c60be822f06890476297803702e201b2063c11d018d098e08e826286bf047428d425d823a147a09cc11d04b9032608e80c880b3047402c4055823a015208ac11d0229007609c801c827704ec00e424d849a00720b8c17100390d4e1e2801c82db05b400e405180a20072099c133003905e60bc801c82f705ec00e43518a2a0072194c32900390d0e1a1801c8677)))) (q (q (ReplayFast.packedGroup 6 0x1b410c843a8007029c00786a10642140c3fd89dd0aba095c4008a03156a12e42fe855100b62a4c08081050aee000c20b819c808700140c48379002a003c095829d06ae0d9c2da88e1064e010c16f80ad0f91024600a818900f200141b7869680f30c340614071802a0c4407083a680c31a8418d8359051e016e2ae89dd055e051c17d86f502020414225402b82ba128200ec1e3052100565988695003a00ac0888015095a1304019c685000a29cc0e280bf0cee0642015cb310d2a003c598805b003a00cc00a8111095a12fc25c894b031200ac1918111003a12b400a84bf0972252c00780a71662016c019818900560a3408e88390d42140c3fd89dd00c2178403881cf11a2307c330831d106e0e6c1ab83670b6a1bd44d980490a4a0af410682050b7a1282038c0a7001e016c35085030ff6157400e81530122083c339867708aa264419883b280c3200450187fb134a016c00780a70ae62bbc1ec85da805702dc00b80f501a630ba00ecb310d2a005426084ad00f2044402d801d0646005426081110312001425c84ad00f2016c360861b001e1a8459880a70a06201c40089cf1406018405586230056223445d854f00e215c432a83b707ba2f1c5ba809904e20c9c24187f107361bf4220402b80c20444002809716621a5c00a8079095a130400e818909720bd440e889f089a0244447802b02860c9c2da81a8805704440028097002a12e4598869705ea227c2f08079089a2074260818900c202ac31184ad003a064c0c781e312b600ac1ab839b106e080c5664091814e003c02d86a10a06200c3b381af0bfe2cc44008a03075a1fec4ee855d134600545308359051e14942a881471032041421580cb16ea09d40a840618222001404b80a7001e016c35085031002280c40389cf16621a5c00a8079095a130400e84b90d8204e4030888d1176153c0388655076e2f1c04c8143064e120c2da812308720dca030c05b0d82044400a8079095a130400e8139000a025c053800f0d42140c3fd89dd16621a5c25c82f5103a227c2268091028601fc0b3832702ee16d4069804704fa197c3dd818f140e08940d1843b00c21e6a048c079002a12e4598805b0d2e0bd444f844d103a1b0408884ad0982007409c8005012e02b405e819303360ed40c781e3005601840d18a0703420bfc0d380c080c3003c1b080a70bfe2cc402d86a10a06200450183ad0ff620940ca819d0ca60ef41ee8b75156209d4377840f16f20744274810309a500ae053800f00b61a8428188030ece06bc2ff8b311002280c1d687fb13ba268c08884ad002a07a437a85251032032c06b80e3106e08140d18825032a067432a83dd05ba2dd40ee82750e9e1d4c1ef852b00c100760c48301007e055c1d3814300fe00ac3f783290122007204bc0a7001e016c35085030ff627744d28b310d2e1484435838305a2223203cc0150222016c59880a70d2a12fc0584015822204f404b80bf008a0054002800f00b602fc45986c105e201e4465801900ca04d2055c0a7001e016c35085030ff627745988bb10dd6087204bc111001e2cc402d813d00660624002892101560c3c191831907820aac05b88cb140206dc16180790f1a1974330810b0276025c183837b01a6022a055c005031222cc47b882d001e016c35080a70a062ad408687fb095a12cc2ae892301560a640db81e30b0a0684107815311962adc50381a7863a20dc13640ab92460a3405581df0f1900ce3608b3705e200ca09ec11100b62cc40538897018a0852058c89d01620472088c8e3027a023402d86c102221a141bc80bf008a29cc625834b052e098c15f413d86d223a2088c05b1662029c448821516ca05d2058c2f50429016e07e81a701622cc402d818902222b644a983790475044607e805b016219fc19e8a110222069c53682ab07da149c09e81ad183d049e19e867f024e307a07ec1a701622cc4479805b01f906be0078b31035e029a07ecad911d20d941bc80bf01f9016e02d81a682330cf4536867f142204620d3c1a7125506be3158bde834f02c433f88e3067a2844536811985561e32058c0b1034e229c448805b035a227433e8365061a029c0c483790a1a04645b2889e835b2cc456c41a7866a069c002805b066a029c56d81a7023a0de40c488c3061a0d9433e850d02322d9403a411996d2101408c41a7814e2d940fa405b80b6029a058c897066a02c4471403b814e2cc401d412384fa079c114863104dd043600786a1014e140c3fd89dd0ae62b2c48488e10246069c0d782750219065e1338346832b13dc1dc84b50d91056e05f8045187104d6022868502ee248a093c33d14da0aac31c80bf024206541d782bf0032121c2638c2a815702ec055878c80ef01dc26f813a802708f412782b90689003e0538ab5001e056c0938247022e004c25e8134832b047453483aa832702b405e87ba83170dd41cf418584a60f5419b858a83070c4413f836a801f049c007815b00262cc43a58b3701de1a1405f804502ee05e6578892282ef131c6258c3900d203ec41b819713750546147815105b9056e009815b02db2cc4176889682b72cc4053803b0025047600288b8801f004c578800e802f0cec1e0400f8026029c09380050b9e003c00b803d02b6312434a8921095a1a1405f8045023a078461c8bec82b7049c00980a70676) (q (ReplayFast.packedGroup 6 0xbd416d8c2c80a3018c047825305620034030815b02fe024c4c084f1100e273c57888b3018a067c1fa8a63034602640288923019e027c21780a704b9024e0bf815b02f60ca403c839b07a6053c2be81f1022d018e047809300c5027e030844f039a052408883f680c70de4129806102b605fc06c8199032a068409e809f089e093c0a084f904221384031814d0fa214ca049c00d011e024c0c6419580c2056c0bf80d90332065416f813d039a0eba0dec14109f214ba0b0cc690181024e129806102b605fc06c819904fe04f41068207089e093c02481e703c619e41ba806d13760fdc04a8093062a0582047c023011d06ae3728009801222b2091c17f04a6056c08b857c811f003404781078f0206aa04fc37902b6018401f834b0602027c33b866f0242048c09e819d020d023e04781b9801a0aa40bbc36f0761045e0bf815b00c2057406785e9014e0a22047c00d037a0bd445985df15e20de40c48695097222ec0478117015a077a047c379089a06d40c4815b02fe0364030815d03720a242f485ed065e05dc06087c903ce023c4d941bd801a0aa434b85df0377006c34c41b982b601840bf827f027a081c27c81e3036104f603080cf027a0432087c13905ee0d8a03bc44f0652043c03b881e82931afc0a4400d80460032001c1fd000506de483800280af015c00141b58666000a026c04d0005035606a8002835f06ec0014035806a000a0d6c239000506660cc800283530b0400141a785c6000a0d0c2a1000506761228002833706fc001419585ce000a011c023000505260a4800281d703ac00140098012000a017c02f0005020e04180028147028c001405d80ba000a0c8c56700050616245800282ff1714001417792c6000a0b6c8f1000505763b5800282b708b400141598d1e000a094c1290005055e31b800282a307ac001414f905e000a0a3c32d0005050e0bf8002801f003c529413d859a000a09dcb5d000504de6218002826b27a40014123837a000a08bcc590005039e073800282232a84001410d923e000a085c87f0005041650f800282070a7c00140fd9432000a010c021000503e6513800281ef2c9400140f5967a000a079c979000503a648d800281c7164c00140e195be000a06ccaab000503463058002819f16a400140c38b3a000a05ec59f000502e60dc80028163270c00140ab8c22000a053c3c30005026e2d08002812f168c00140918afe000a046c1c900050226341800280ff19ec00140618d02000a020c4e305e60c02006c00d002a229a006c015001900ee00180bf0d02116c50880f903ca0afc26381d30f69005600180bf045a1a042e28aab03920174020820a801b22440068015009e000c1898379045a1a042e28aab007606e40c98121043e059c19988c903e6061200ac00d111a000c00786a1045a116c2e28897009e0de403e832300be177c3fd855d13ba1a5425c889f089a17841998015111e0a3c1ac8b930526051c12c806103d2041429687870af501f6001822d0b8a2aac340834b00f219a409083d303c620ba03cc0030bc2131c01f817b00d203d44d9883701a6079c210400d801a013c0c48313000617140cc827f041a0e241d1400d801a223200ec00303120de4340803f06220c0409d89c9003a056403e8532801b000c11686810b8a2aac0cc823504fe0b9c17782c9041a079c0f18049137601b40c983af019e03d404f84c7001900ee001822d0d0200ea02fc60306462a6a01dc5a9078603ca019c2b101a100560018681155606ec1da88170cf21afc464400f8b12000e019800311d204740018335006623a400a889d048e0694007867f039609ea007c033001d000e02f803b0005017e02f808d000501c6263807080bf005402f816d000501c60c98a990f75017e1238116801f07b400782f100050146263892280870bc40f640338172000e001804311d200cc00a8355049a017a021c0510085016e03c836e80a300cc00a824c80670144019800306aa016c02fc89d05ea047202dc0510006016c0198015001e091c0e0818901b200141558c1f053a1f7432f866304d22cd402f834d063a0c0a02fc663002a091c04d405b806600540254051801e010c0198b31014e014435084f5148e17f434a86c3097e1fec4ee8015034a091c0c4800f1246036400281c1053a1e341ab82991436238432f831d05be09a41a64051802a012c0d6892a8097062403c4043806606240218b3100962b6444b404b802a089a021c033002a01140028335008501160c48079114d010e0c48079118500ce00182d6803b211c07b8089090604ec028810b075d000e00a80a706f22cc400180fd0bfa0f8434280bf022e0ddc0ad8045061e03ec0a78bbf17820494074805f0ae6079a001c00f000a0de4019807103122cc422d8015014e02442fe8003111a225c00e888f05b20c6c1ac828f0ff62ad453085510aba277425c810501fe054c0f489bf00c214b42bb87b7141e085a00ec01504fe04ac14e85b50092050c0c982df009627ca001c355014e2cc40388379006602442fe800f0d42001400a827f08b60c8417a80c50a062ad445788210ff6200c25c855d13ba1d9c03a804318ee04dc0a3825701b6188c314862700060d5c00e816700fe0c9c02380d3087608643e4401d889a001413f8379015a02f43e481e3003a0a5407188190922) (ReplayFast.packedGroup 6 0x13c5788007018a2822018c07f0276102c0a1402f8c060c7c558402d805a032200fc08300fe1b9400f86e28057174c00340259752001a011c46d000d004e504800680170a6c05782c2800f008c0034009802624aa003c0070016002401d815e802b020c03f80ab02d5002e005800902bd002e0058007061a0024041807f02b605fc0a8813b0062002400a82f5048500560688189061a002400a80ed14fe1a642ef84ad09660b540ea892280430c3403f832b05fa320400fc4fb01d10066186808300fe0d4c1a186e480270ea456c40078026002c00c8009005605fc04480070322017462e81e3182e1ef40cd80390309001e0158021011202340ad817f019e1034004801f048e0a240aa83fb010216640db80b10fa2001c0128185031205bc1cb853080430224046815b02fe033c154800911d207b400f8397032201740c282b48033004c0158089011a056c0bf80cf081a002c00480b703220f040b481e7036e0c9c0508184802700640098021001200bc17a803188c222e2017c02f001222e40968698805f0c8400a8c4d005e0c84626898d1002047a017c98d100213d405283210e4e11c41db85f7034d00861b780090041005600481311241004e00981071121004e0058013006a002418980330306090c006895306de0052006cc7701f200340178155018900be04b82b301320c9c5708a0b124500864a9801595c224aa009c013001223a44568b3f1121004e004801902ee00340aa80c50375003645c81451241002e0188021001a04d400a8009035205fc046802b006a01ec02e8147015603440f183af001600bc0c28129099a09e436c8385002500c60068021002a094c01a808902fe056c04680cf005600240c8805d03c60ebc0178047030a13340188bf102520a5c01cc263048100c6044815b019e103405b8053057e03c45ea849f0af90086006817f0061007e04480e101ee03f414d8021075d003603c801f001900d612982b7014d005601c80350076005200fc2f5003d00ee19e807f02fe03d453680f7011a0a6c01083af028d00d601a803995e2238a01ac009002a0aa40218b370b9600c6044800902b6064402e808d03ce078c06789bb075e0a3405d8185008e133441b80d701e100ae044808d02b9007e004889d112e177c59b4019912e00240aa889c802b002400683d7009d00360048a770e522482004c023002a0064004800d003e0f4c129808300c2056c0bf80d9029e15f40f18337024203ac018810d02b202ac015882a80630024129800d02b605fc06c801f07a6053c0f1812101d615f400c808300c213fc1fb80950e7e0a1c0d5401f8012094c006808300c2056c263844d0222007c05f8223006a07da00fc00d0072056c0048253003e131c226811100c2020c0608019006200ac063803b0a2220ac06883370bea056c0bf815701c900ee0308b6901e6043201cc06106a20c2a015c2a3054a1ef200fc44d098e018427f82b9013e0c2c4e4801f0e7d002600c800d001200ec1e9836506f204dc01c806102b605fc028802b02ba055c4f0814280a305fc1fd83f70146078c05c80688077003401c837906ca00c4041806102b6178422680c103660c2c0d882a3018e071c015850b09c2007e25280d70229002600c800d010601841a7801f00560024371402b81560344458401f80120db200cc00d0032096c00f8379031206f4026401f8032007c006825b04a600c4041806102b600540bf80d9023604cc1e981510b0601642be843d04d6151419b837500da20ac18a8344803f0064263844d02220034246801f04b6094c018808300c205fc08d813302a210f402c854506ea004c165882a8033003400c836506f20c340c4804d0a1a08dc042808b0fdd007e19e803a803300ac006801f00c60344028807905ea0064084405182fe0054041806102b617840608051054e02e403b406382fe01840ad815d02ae050c4f0805100c601e657888b280c700640bc4051815a131c2f08050803f05fc00a8061003e131c2f0806301a203a427f80850362026c03bc95b03c601a61a38261040d018e2f084c702fe0054030815b02ba055c0a189e1032601465a1806905c900ae0068083065602d4015803102b605fc06c811b07a6014405580d10dae10f403180590a8a16d403b8105003224d203bc15b02fe0364018800d0106044c40580a3032e0c12031c083007e05ec06e8077021901460ad817f01b20cac041806102ae1ba40a184ff08ee0ebc086813f054a021a015c15b098e1784226809f022200aa018c1a9001900ae0ad84c70bc225a4015400d804601f4479808f00a201f403c800d00c60de4030803118ee1e0404b88ad04a630b404981a3024a045c053c1e702d9025e4c6880103b62ca434b409382b605fc06c837904a6018461682b30346026408b8123019e256c1e981df075d01f6047805100f2003403182a903120c4c03e813907a2062a03cc063011e01e2028c051031a003203cc22b04a601840ad817f01b201e408b83370172048433c880b054a04341f68289012d01e60ad857d00c203644ad816107a501460dc8063011e094c028800d02fe01e44c084f1100e273c57888b3018a067c1fa869914c6068c04c84ad1246045c0408069148605b203cc17f18ee056c01f817b00f20f4c0a7857d03ae045c0d181f301f603c425680cb165a))) (q (ReplayFast.packedGroup 5 0x20c44b800303122aec03383a30fa2227c41b827d078e0ce419f8345043614c431189190cce0de42718031113a07fc22180e3076e0f2423380f115461e7a00dc007002a020c01e8393015208f426489b3006e05c44cc802d0732039a006c033000200bc00385d3007a00d401c82b106ea0b1c00d800c8073001c2e9818906262aec1d1883706722c4c10d4035800e0624189803d044e09fc1d1837514fe006c08e402f800e22343608313000600bc01a803905620dd409c83d08073001c44b85d703120c4c01e8abb074609c441b8339078a0cfc10d889f0c460de41e78187113a02743f44035848600fc0b3402f800e0624189803d04fe0e8c1ba838100370e4c1f940018002001400d80230972001c48688b280370f2c0034001800e00cc01a8001121a01d2000c01b0002004c06282f5003b055408e4001800e1324000803d11a605dc18683250099000600381890ba618a436086a10c060c7c017880500721dd434b80730ff60004138827305ea277408e8233043a261418083570296043c1cd401b8312012c00d800500b60ec200dc1890076001c13f8199000a007419086a1009613240c485d300c211340da81110046004c17a806b0466006c1ab829d025622ac1ad835d0086261440689a916fe2dec54d8c2500820fac2fb81b100de1f4402a85330496142c11089148087001c119806b0992113408881b503320014314803d0a4a128c5ed80b301a619943e4804310061d9c06d85f70bf218041c784cf122a08040b9834880872dfc5bd8c25071d006e00382f50036018419086a10ba618a44708391102a203440884e309d213dc22e89a90e6e1d9c0d88b7b1536063c1f485f70eb203544558c7705f2059409782550c920f6c2dc401d800e012c2e9801d008624ac56c8952808700740c4803b800e001411381f88073001c31486a10c060c7c0178a9b084e1fec29989dd130d00d60038033112e227c01a8039000a223401d830d064a01341c0403b800e18a42eb88a700461a8402f860306461fec34b8ab1134a27741ed88e105a216e201cc007006600d444f88970096066413f88a70d420624002888d007221ac504846d102a203425f845d1352227401d8043111e0a3c18d82d905f217dc1324043800e062413f839b0992113408881b5000a066401e85b5009201c410680d50206067406183730a160f3201dc007112e1a8423684bf113a0184435880d1352205422e8773113e224c187812b16962dec6128b7f111e138c1848153051e0bec0d8873d0eb6040407f818f019a085c0ec8b9880730014446835706b2060414e4035913e225c01184bf113a0184180830a8067) (q (ReplayFast.packedGroup 4 0x8c260800391c60006002800d000e00241898001011a015c01e801700160cf40c4800300720dd41f38022801b2bc40038001011a174c34a84b7097a248c08580ee80170c4c0b183d106e900260058001011a003402b84470012055408c400d800e00040068c49024d003600382ad1255002e000800b011a015c006801d116500360038001035e00340328230801b000402e8089048e06941708277183d002e57888b3001600040d788cb063613c41c580248017000419d808901ee286c0058a9e800702a411e84c90a5e084c26b8598800300140038033000200340c483130006003c00f82b105a60dd4163883701be00641b7805b026601fc0418015003604fc01386e101a20fe448c80bd06e2141c0084019800e0c4c00f837507a20c3c16383570ba6062400c8021118622cc00d86cf11750086014869d027d006600c8a7f1185007e003800303120c4c01e8abb074620dc13e8339078a0cfc10d86230b5e2464256837901220fc411f87d1068a14c432d84e3027607fc07183c901e2032c34c836f0266031417a88bb023a1264052879f062d003e0198001001a229c0078045005a001c00c80830626007c010800303120b4c1ba82c7071a006c06f80270dc203a448c80bd028200460be82050cd207bc2708011022900b60038313002a) (ReplayFast.packedGroup 1 0x561a5400184bf000a00044744005800e02fc00283790359001e00380010006004c6148174800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480304 : (runProg 6 (evenMask 217) (s2480304,get4 s2480304 0) p2480304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h32 h56 h58 h59 h60 h64 h76 h84 h92 h100 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480304 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1012 84),(R u37 Z1907 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z369 71),Z4008,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1220 84),Z2164,(R u121 Z2980 121)⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,Z1487,Z2362,Z3259⟩,⟨Z799,Z1597,(R u121 Z2523 121),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R Z2805 u120 120)⟩,⟨⟨Z457,Z4027,Z457,Z457⟩,(R u121 Z1277 121),Z2217,(R u57 Z3106 57)⟩,⟨⟨Z663,(R Z4105 u100 100),Z663,Z663⟩,Z1519,Z2380,Z3324⟩,⟨Z859,Z1656,Z2586,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1117,Z2064,(R u56 Z2871 56)⟩,⟨⟨Z483,Z4045,Z483,Z483⟩,(R Z1336 u92 92),(R u60 Z2240 60),Z3158⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,Z1541,Z2432,Z3445⟩,⟨(R u84 Z901 84),Z1735,Z2642,Z3758⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),Z2121,(R u121 Z2933 121)⟩,⟨⟨(R u76 Z573 76),(R Z4066 u32 32),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1381,Z2325,Z3205⟩,⟨⟨Z754,Z4147,Z754,Z754⟩,Z1572,Z2477,Z3545⟩,⟨(R u84 Z945 84),(R u37 Z1873 37),(R u84 Z2677 84),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),Z2778⟩,⟨⟨(R u1 Z389 1),Z4012,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,Z2168,(R u121 Z3036 121)⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,Z1497,Z2368,Z3263⟩,⟨(R u76 Z803 76),Z1604,Z2541,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3910 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,Z2022,(R u56 Z2811 56)⟩,⟨⟨(R u76 Z467 76),Z4033,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1288,Z2221,(R u57 Z3116 57)⟩,⟨⟨Z678,(R Z4109 u100 100),Z678,Z678⟩,Z1529,Z2388,Z3337⟩,⟨Z873,(R u37 (R u1 Z1672 1) 37),Z2591,Z3716⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3929,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1124,(R u57 Z2076 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,(R Z1340 u92 92),(R u76 Z2256 76),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z722 7),Z4131,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1545,(R Z2456 u64 64),Z3472⟩,⟨(R u84 Z905 84),(R Z1760 u100 100),Z2646,Z3763⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),(R Z2140 u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z579 76),(R Z4070 u32 32),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1388 u92 92),Z2339,Z3209⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4153,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1582,Z2484,Z3568⟩,⟨(R u84 Z952 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u101 Z1939 101),Z2796⟩,⟨⟨(R u65 Z424 65),(R Z4019 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),Z2175,(R u121 Z3040 121)⟩,⟨⟨Z637,Z4092,Z637,Z637⟩,Z1505,Z2372,Z3306⟩,⟨(R u1 Z814 1),Z1636,Z2554,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R u56 Z2028 56),Z2845⟩,⟨⟨Z473,Z4037,Z473,Z473⟩,(R Z1310 u58 58),Z2225,(R u121 Z3136 121)⟩,⟨⟨Z696,Z4115,Z696,Z696⟩,Z1533,Z2411,Z3384⟩,⟨Z884,(R u101 (R u65 Z1698 65) 101),Z2601,Z3722⟩⟩,⟨⟨⟨Z290,Z3938,Z290,Z290⟩,Z1128,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z522 76),Z4056,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1346,(R u37 Z2291 37),Z3188⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1550,Z2463,Z3501⟩,⟨Z909,Z1788,Z2650,Z3778⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3999,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,Z2144,(R u121 Z2941 121)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4074 u32 32),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R Z1392 u92 92),Z2345,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1586,Z2488,Z3574⟩,⟨(R u84 Z997 84),(R u101 Z1892 101),(R u101 Z2740 101),Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z1050,(R u37 (R u7 Z1971 7) 37),(R Z2800 u120 120)⟩,⟨⟨Z440,Z4023,Z440,Z440⟩,(R u121 Z1270 121),(R Z2194 u59 59),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R Z649 u69 69),Z4100,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1509,Z2376,Z3317⟩,⟨(R u65 Z843 65),Z1652,(R Z2565 u58 58),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1103,Z2033,(R Z2856 u120 120)⟩,⟨⟨(R u76 Z479 76),Z4041,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1319,(R u60 Z2231 60),(R u121 Z3143 121)⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,Z1537,Z2420,Z3390⟩,⟨(R u84 Z894 84),Z1724,(R Z2619 u59 59),Z3754⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1149 7),Z2112,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z529 76),Z4060,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1364 u59 59),(R u101 Z2310 101),Z3199⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,Z2472,Z3524⟩,⟨Z935,Z1820,(R u60 (R u56 Z2658 56) 60),Z3786⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4004,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1209 84),Z2156,(R u121 Z2945 121)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4080 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1469,Z2356,Z3245⟩,⟨(R u76 Z795 76),Z1591,(R u57 Z2503 57),Z3610⟩,⟨(R u84 Z1003 84),(R u101 Z1899 101),(R u56 Z2755 56),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1015 84),Z1931,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z370 71),Z4009,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2165,(R u121 Z2981 121)⟩,⟨⟨Z606,Z4085,Z606,Z606⟩,Z1494,Z2365,Z3260⟩,⟨Z800,Z1598,(R u121 Z2525 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z458,Z4028,Z458,Z458⟩,(R u121 Z1279 121),Z2218,(R u57 Z3110 57)⟩,⟨⟨Z664,(R Z4106 u100 100),Z664,Z664⟩,Z1520,Z2381,Z3325⟩,⟨Z864,(R Z1657 u92 92),Z2588,Z3710⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3926,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1119,(R u57 Z2067 57),(R u56 Z2878 56)⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R Z1337 u92 92),(R Z2245 u12 12),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1542,Z2434,Z3458⟩,⟨(R u84 Z902 84),Z1755,Z2643,Z3759⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2126,(R u121 Z2934 121)⟩,⟨⟨(R u76 Z574 76),(R (R Z4067 u32 32) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1384,Z2329,Z3206⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,(R Z1574 u32 32),Z2478,Z3563⟩,⟨(R u84 Z947 84),(R u37 Z1875 37),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),Z2784⟩,⟨⟨(R u65 Z415 65),Z4016,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1239 57),Z2169,(R u121 Z3037 121)⟩,⟨⟨Z631,Z4089,Z631,Z631⟩,Z1498,Z2369,Z3293⟩,⟨Z804,Z1605,Z2542,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1070 u69 69),(R u56 Z2023 56),(R u56 Z2815 56)⟩,⟨⟨(R u76 Z469 76),Z4034,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1291,Z2222,(R u57 Z3117 57)⟩,⟨⟨Z687,(R Z4112 u100 100),Z687,Z687⟩,Z1530,Z2398,Z3339⟩,⟨Z881,(R u37 (R u1 Z1677 1) 37),Z2592,Z3718⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,Z1125,Z2086,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z493,(R Z4053 u100 100),Z493,Z493⟩,Z1341,(R u76 Z2262 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4132,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1546,(R Z2458 u64 64),Z3488⟩,⟨(R u84 Z906 84),(R Z1761 u100 100),Z2647,Z3773⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),(R Z2141 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z581 76),(R Z4071 u32 32),(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1389 u92 92),Z2341,Z3210⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4156,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z1583,Z2485,Z3569⟩,⟨Z958,(R u101 Z1889 101),(R u101 Z2732 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u101 Z1940 101),Z2797⟩,⟨⟨(R u65 Z427 65),Z4020,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1253 57),Z2177,(R u121 Z3041 121)⟩,⟨⟨Z644,Z4093,Z644,Z644⟩,Z1506,Z2373,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u1 Z817 1),Z1641,Z2557,Z3668⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z1076,Z2029,Z2847⟩,⟨⟨Z476,(R Z4038 u100 100),Z476,Z476⟩,(R Z1311 u58 58),(R u60 Z2226 60),(R u121 Z3137 121)⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,Z1534,Z2414,Z3385⟩,⟨(R Z887 u20 20),(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3732⟩⟩,⟨⟨⟨Z293,Z3961,Z293,Z293⟩,(R u7 Z1132 7),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z523 76),Z4057,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1347,Z2299,Z3192⟩,⟨⟨(R u71 Z740 71),Z4138,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1551,Z2464,Z3505⟩,⟨Z910,(R Z1813 u100 100),(R u60 (R u56 Z2652 56) 60),Z3780⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4000,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1186 56),Z2145,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z594 76),(R Z4077 u32 32),(R u76 Z594 76),(R u76 Z594 76)⟩,Z1393,Z2347,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u76 Z790 76),Z1588,(R u57 Z2490 57),Z3579⟩,⟨(R u84 Z999 84),(R u101 Z1895 101),(R u101 Z2742 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R Z2801 u120 120)⟩,⟨⟨Z446,Z4024,Z446,Z446⟩,(R u121 Z1271 121),(R Z2195 u59 59),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩,⟨⟨(R Z651 u69 69),Z4102,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1510,Z2377,Z3319⟩,⟨(R u65 Z845 65),(R Z1653 u92 92),(R Z2567 u58 58),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z2052,(R Z2857 u120 120)⟩,⟨⟨(R u76 Z480 76),Z4042,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1331,Z2234,(R u121 Z3144 121)⟩,⟨⟨Z701,Z4120,Z701,Z701⟩,Z1538,Z2424,Z3412⟩,⟨Z895,Z1726,Z2627,Z3755⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3965 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z535,Z4063,Z535,Z535⟩,(R Z1365 u59 59),(R u101 Z2311 101),Z3200⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1568,Z2473,Z3525⟩,⟨(R Z938 u20 20),Z1823,(R u56 Z2659 56),Z3787⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4005 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,Z2159,(R u121 Z2977 121)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4081,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1470,Z2358,Z3246⟩,⟨(R u76 Z796 76),Z1592,Z2511,Z3613⟩,⟨(R u84 Z1006 84),(R u101 Z1901 101),Z2760,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),Z2771⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,(R u84 Z1225 84),Z2166,(R u121 Z2982 121)⟩,⟨⟨Z609,Z4086,Z609,Z609⟩,Z1495,Z2366,Z3261⟩,⟨(R u76 Z801 76),Z1600,(R u121 Z2529 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),(R u56 Z2807 56)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u121 Z1280 121),Z2219,(R u57 Z3111 57)⟩,⟨⟨Z668,(R Z4107 u100 100),Z668,Z668⟩,Z1527,Z2382,Z3327⟩,⟨Z869,(R Z1658 u92 92),Z2589,Z3712⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3927,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1121,(R u57 Z2070 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z485,Z4049,Z485,Z485⟩,(R Z1338 u92 92),Z2250,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4129,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1543,Z2435,Z3469⟩,⟨(R u84 Z903 84),Z1756,Z2644,Z3760⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2132,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z576 76),(R Z4068 u32 32),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1386,Z2333,Z3207⟩,⟨⟨Z762,Z4151,Z762,Z762⟩,Z1580,Z2482,Z3564⟩,⟨(R u84 Z948 84),(R u37 Z1879 37),Z2700,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),Z2786⟩,⟨⟨(R u65 Z418 65),Z4017,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1242 57),Z2170,(R u121 Z3038 121)⟩,⟨⟨Z632,Z4090,Z632,Z632⟩,Z1499,Z2370,Z3294⟩,⟨Z808,Z1634,Z2544,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3915 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R u56 Z2025 56),Z2824⟩,⟨⟨(R u76 Z470 76),(R Z4035 u32 32),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1300,Z2223,(R u57 Z3118 57)⟩,⟨⟨Z688,(R Z4113 u100 100),Z688,Z688⟩,Z1531,Z2404,Z3341⟩,⟨Z882,(R u37 (R u1 Z1678 1) 37),Z2593,Z3719⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,Z1126,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨(R Z515 u12 12),Z4054,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1342,(R (R Z2270 u100 100) u124 124),Z3186⟩,⟨⟨(R u71 Z733 71),Z4133,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1547,(R Z2460 u64 64),Z3498⟩,⟨Z907,Z1765,(R u56 Z2648 56),Z3775⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z585 76),(R Z4072 u32 32),(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1390 u92 92),Z2342,Z3211⟩,⟨⟨(R u76 Z785 76),Z4157,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1584,Z2486,Z3570⟩,⟨Z961,(R u101 Z1890 101),(R u101 Z2734 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u101 Z1941 101),Z2798⟩,⟨⟨(R u65 Z430 65),Z4021,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1265 121),(R Z2191 u59 59),(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R Z646 u69 69),Z4094,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1507,Z2374,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u1 Z823 1),Z1642,(R Z2562 u58 58),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1089,(R u56 Z2030 56),Z2850⟩,⟨⟨(R u76 Z477 76),Z4039,(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1312 u58 58),Z2228,(R u121 Z3138 121)⟩,⟨⟨Z698,Z4117,Z698,Z698⟩,Z1535,Z2415,Z3386⟩,⟨(R u84 Z891 84),(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3733⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3962,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1141 7),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z525 76),Z4058,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1349,(R u101 Z2304 101),Z3193⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1552,Z2465,Z3519⟩,⟨Z915,(R Z1814 u100 100),(R u56 Z2653 56),Z3783⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1198 56),Z2150,(R u121 Z2943 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4078 u32 32),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u60 Z1398 60),Z2348,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z791 76),Z1589,(R u57 Z2493 57),Z3589⟩,⟨(R u84 Z1000 84),(R u101 Z1896 101),Z2748,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,(R u37 (R u7 Z1974 7) 37),(R Z2802 u120 120)⟩,⟨⟨Z447,Z4025,Z447,Z447⟩,(R u121 Z1274 121),Z2203,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z652,(R Z4103 u100 100),Z652,Z652⟩,Z1517,Z2378,Z3321⟩,⟨(R u65 Z847 65),(R Z1654 u92 92),Z2579,Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R (R Z2058 u100 100) u120 120),(R u56 Z2860 56)⟩,⟨⟨(R u76 Z481 76),Z4043,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1334,(R u60 Z2235 60),(R u121 Z3149 121)⟩,⟨⟨Z702,Z4121,Z702,Z702⟩,Z1539,Z2427,Z3430⟩,⟨Z897,Z1728,Z2630,Z3756⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3967,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),Z2118,(R u121 Z2931 121)⟩,⟨⟨Z538,Z4064,Z538,Z538⟩,(R Z1367 u59 59),(R u101 Z2316 101),Z3203⟩,⟨⟨(R u71 Z749 71),Z4145,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1569,Z2475,Z3527⟩,⟨(R Z940 u20 20),Z1829,(R u60 Z2661 60),Z3789⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4006,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1213 84),Z2161,(R u121 Z2978 121)⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,Z1475,Z2359,Z3252⟩,⟨(R u76 Z797 76),Z1594,(R u121 Z2516 121),Z3620⟩,⟨(R u84 Z1008 84),(R u101 (R Z1904 u69 69) 101),(R u56 Z2764 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),Z2772⟩,⟨⟨Z387,Z4011,Z387,Z387⟩,(R Z1232 u120 120),Z2167,(R Z2998 u124 124)⟩,⟨⟨(R Z621 u5 5),Z4087,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1496,Z2367,Z3262⟩,⟨(R u76 Z802 76),Z1603,(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3909 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1062,Z2011,(R u56 Z2808 56)⟩,⟨⟨(R Z462 u12 12),Z4032,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1282,Z2220,(R u57 Z3112 57)⟩,⟨⟨Z675,(R Z4108 u100 100),Z675,Z675⟩,Z1528,Z2383,Z3333⟩,⟨Z871,(R u37 (R u1 Z1666 1) 37),Z2590,Z3713⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3928,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1123,(R u57 Z2074 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z486,(R Z4050 u32 32),Z486,Z486⟩,Z1339,(R u76 Z2253 76),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1544,Z2440,Z3470⟩,⟨(R u84 Z904 84),Z1758,Z2645,Z3762⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3973,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),(R Z2138 u58 58),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z577 76),(R Z4069 u32 32),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1387,Z2336,Z3208⟩,⟨⟨Z773,Z4152,Z773,Z773⟩,Z1581,Z2483,Z3566⟩,⟨(R u84 Z950 84),(R u37 Z1880 37),(R u37 Z2716 37),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u101 Z1938 101),Z2788⟩,⟨⟨(R u65 Z421 65),Z4018,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1248 57),Z2172,(R u121 Z3039 121)⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1500,Z2371,Z3300⟩,⟨Z811,Z1635,Z2545,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3916 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1073 u69 69),(R u56 Z2027 56),Z2843⟩,⟨⟨Z472,Z4036,Z472,Z472⟩,Z1302,Z2224,(R u121 Z3132 121)⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1532,Z2409,Z3382⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),Z2594,Z3721⟩⟩,⟨⟨⟨Z288,Z3936,Z288,Z288⟩,Z1127,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z520 76),Z4055,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1344,Z2276,Z3187⟩,⟨⟨(R u71 Z736 71),Z4134,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1549,Z2462,Z3500⟩,⟨Z908,Z1773,(R u60 Z2649 60),Z3776⟩⟩,⟨⟨⟨Z334,Z3979,Z334,Z334⟩,Z1177,(R Z2143 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z587 76),(R Z4073 u32 32),(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1391 u92 92),Z2344,Z3231⟩,⟨⟨Z787,Z4160,Z787,Z787⟩,Z1585,Z2487,Z3572⟩,⟨Z969,(R u101 Z1891 101),(R u101 Z2736 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z436,(R Z4022 u100 100),Z436,Z436⟩,(R u121 Z1268 121),(R Z2193 u59 59),(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R Z647 u69 69),Z4099,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2375,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u65 Z840 65),Z1647,(R Z2563 u58 58),Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1102,(R u56 Z2031 56),(R Z2855 u120 120)⟩,⟨⟨(R u76 Z478 76),Z4040,(R u76 Z478 76),(R u76 Z478 76)⟩,(R Z1313 u58 58),(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨⟨Z699,Z4118,Z699,Z699⟩,Z1536,Z2418,Z3388⟩,⟨(R u84 Z892 84),Z1712,(R Z2618 u59 59),Z3752⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z526 76),Z4059,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1363 u59 59),(R u101 Z2307 101),Z3198⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,Z2466,Z3521⟩,⟨Z917,Z1819,(R u60 Z2655 60),Z3784⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4002 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1203 u20 20) u32 32),Z2154,(R u121 Z2944 121)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4079 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,Z1447,Z2349,(R (R Z3236 u59 59) u64 64)⟩,⟨Z794,Z1590,(R u57 Z2497 57),Z3596⟩,⟨(R u84 Z1002 84),(R u101 Z1898 101),Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3904,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R Z2803 u120 120)⟩,⟨⟨Z450,Z4026,Z450,Z450⟩,(R u121 Z1276 121),Z2205,Z3105⟩,⟨⟨Z656,(R Z4104 u100 100),Z656,Z656⟩,Z1518,Z2379,Z3322⟩,⟨(R u65 Z849 65),(R Z1655 u92 92),Z2580,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1115,(R (R Z2060 u100 100) u120 120),(R u56 Z2862 56)⟩,⟨⟨(R u76 Z482 76),Z4044,(R u76 Z482 76),(R u76 Z482 76)⟩,(R Z1335 u92 92),(R u60 Z2237 60),(R u121 Z3150 121)⟩,⟨⟨Z703,Z4122,Z703,Z703⟩,Z1540,Z2430,Z3443⟩,⟨Z899,Z1734,Z2641,Z3757⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3968 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),Z2119,(R u121 Z2932 121)⟩,⟨⟨Z545,(R Z4065 u32 32),Z545,Z545⟩,Z1379,(R u101 Z2317 101),Z3204⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1571,Z2476,Z3534⟩,⟨(R u84 Z944 84),Z1839,(R u60 (R u56 Z2664 56) 60),Z3791⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4007,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1219 84),Z2162,(R u121 Z2979 121)⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,Z1482,Z2361,Z3258⟩,⟨Z798,Z1595,(R u121 Z2519 121),Z3632⟩,⟨(R u84 Z1009 84),(R u37 Z1906 37),(R u56 Z2766 56),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480304 ok2480304)
